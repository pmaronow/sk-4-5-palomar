module
public import PathBudget

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def sidePair (D : Trial) (q : Level) (w : ℝ) (j : ℕ) (ω : Point D) :=
  ∫ σ, ∫ τ, |(overlap D.N σ τ - expectedSelfOverlap D q)/w|^j
    ∂draw D q ω ∂draw D q ω

variable {D : Trial} {a : Level}

lemma sidePair_meas (D : Trial) (w : ℝ) (j : ℕ) :
    Measurable (fun z : Level × Point D => sidePair D z.1 w j z.2) := by
  have hc : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let F := fun q σ (z : Branch D) => |(overlap D.N σ z.2 - expectedSelfOverlap D q)/w|^j
  let G := fun q (z : Branch D) => read D q (F q z.2) z.1
  refine read_joint (t := id) measurable_id (F := G) (fun σ => ?_)
  refine read_joint (t := id) measurable_id (F := fun q => F q σ) (fun τ => ?_)
  have h : Measurable (fun z : Level × Point D => expectedSelfOverlap D z.1) :=
    hc.measurable.comp measurable_fst
  exact (((measurable_const (a := overlap D.N σ τ)).sub h).div_const w).abs.pow_const j

lemma sidePair_nonneg (D : Trial) (a : Level) (w : ℝ) (j : ℕ) (ω : Point D) :
    0 ≤ sidePair D a w j ω :=
  integral_nonneg fun _ => integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

lemma sidePair_bound (D : Trial) (a : Level) (w : ℝ) (j : ℕ) (ω : Point D) :
    sidePair D a w j ω ≤ (2/|w|)^j := by
  let H := fun σ => ∫ τ, |(overlap D.N σ τ - expectedSelfOverlap D a)/w|^j ∂draw D a ω
  have hh (σ) : H σ ≤ (2/|w|)^j := oneLeaf_bound D a w j (ω.1,σ)
  exact (integral_mono (μ := draw D a ω) Integrable.of_finite (integrable_const _) hh).trans_eq
    (by simp)

lemma sidePair_cond (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a : Level) (w : ℝ) (j : ℕ) :
    sidePair D a w j =ᵐ[law D] (law D)[oneLeaf D a w j|past D a] := by
  let F := fun σ (z : Branch D) => |(overlap D.N σ z.2 - expectedSelfOverlap D a)/w|^j
  let G := fun z : Branch D => read D a (F z.2) z.1
  have hm (σ) : StronglyMeasurable[past D a] (fun ω => G (ω,σ)) := by
    refine read_known hN ht (le_rfl (a := a)) (F := F σ) ?_
    intro τ
    change Measurable[past D a] (fun _ : Point D => |(overlap D.N σ τ - expectedSelfOverlap D a)/w|^j)
    exact measurable_const
  apply redraw hN ht (F := G) hm
  intro σ
  refine MomentBound.boundedKernel (P := law D) (K := draw D a) (F := F σ) ?_
  exact finiteObservable measurable_snd (fun τ => |(overlap D.N σ τ - expectedSelfOverlap D a)/w|^j)

variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {t : T → Level} {b : Budget}

lemma sidePair_joint (D : Trial) (hm : Measurable t) (w : ℝ) (j : ℕ) :
    MemLp (Function.uncurry fun z => sidePair D (t z) w j) ⊤ (χ.prod (law D)) :=
  joint_bound (F := fun a => sidePair D a w j) hm (sidePair_meas D w j)
    (fun a ω => (abs_of_nonneg (sidePair_nonneg D a w j ω)).trans_le
      (sidePair_bound D a w j ω))

theorem Budget.Valid.sidePair_ceiling (d : b.Valid D χ t) :
    Ceiling (law D) (2*b.m+2) (collect χ t fun q => sidePair D q b.w (b.j+1)) b.R
      (b.error + 2 * b.delay) := by
  have h := d.localEstimates
  have hf := oneLeaf_joint (χ := χ) D h.hm b.w (b.j+1)
  have hg := sidePair_joint (χ := χ) D h.hm b.w (b.j+1)
  have hb := h.hb
  have he := h.he
  have hp : 0 < b.delay := h.penalty_pos d.dual
  refine d.oneLeaf_ceiling.perturb ?_ (by omega)
  refine ⟨(Delay.average_bounded hf).sub (Delay.average_bounded hg),by positivity,?_⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2*b.m+2 ≠ 0)) (pow_nonneg hp.le _))
  refine h.marginal.average (P := law D) (n := 2*b.m) h.hh d.dual (by positivity) (by positivity)
    (history_mono D) (fun s => pastLe h.hN h.ht _) hf hg ?_
  filter_upwards [h.clock,h.leaf_near] with z hc hn
  have h1 : level ((t z:ℝ)-b.h) ≤ t z :=
    (level_mono (sub_le_self _ h.hh)).trans_eq (level_self _)
  have h2 := hn (past D (t z))
  exact ⟨past D (t z),pastMono D h1,pastMono D hc.1.le,
    h2.bounded,sidePair_cond h.hN h.ht _ _ _,h2.known⟩

end
end SKSharp.Path
