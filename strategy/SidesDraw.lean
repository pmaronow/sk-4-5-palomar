module
public import SidesForm

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

lemma weight_project (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a ≤ b) (σ : Configuration D.N) :
    (law D)[weight D b σ | past D a] =ᵐ[law D] weight D a σ := by
  let X := ({σ} : Set (Configuration D.N)).indicator (1 : Configuration D.N → ℝ)
  have hh (q) : weight D q σ =ᵐ[law D] (law D)[fun ω => X ω.2 | past D q] := by
    have h := draw_cond hN ht q X
    simp only [X,integral_indicator_one (measurableSet_singleton _)] at h
    exact h
  exact ((condExp_congr_ae (hh b)).trans
    (condExp_condExp_of_le (pastMono D hab) (pastLe hN ht b))).trans (hh a).symm

def arm (D : Trial) (t : Level) (σ : Configuration D.N) (ω : Point D) :=
  unitSpin D σ - x D t ω

def centered (D : Trial) (t : Level) (k : ℕ) (σ τ : Configuration D.N) (ω : Point D) :=
  |⟪arm D t σ ω, arm D t τ ω⟫_ℝ|^k

def drawPair (D : Trial) (q : Level) (K : Configuration D.N → Configuration D.N → Point D → ℝ)
    (ω : Point D) :=
  ∫ σ, ∫ τ, K σ τ ω ∂draw D q ω ∂draw D q ω

lemma drawPair_eq (D : Trial) (q : Level)
    (K : Configuration D.N → Configuration D.N → Point D → ℝ) (H : Point D → ℝ) :
    (fun ω => H ω * drawPair D q K ω) =
      pairForm (fun i j ω => H ω*K i j ω) (weight D q) := by
  funext ω
  simp only [drawPair,integral_fintype Integrable.of_finite,smul_eq_mul,
    pairForm,weight,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma centered_known (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (t : Level) (k : ℕ) (σ τ : Configuration D.N) :
    StronglyMeasurable[past D t] (centered D t k σ τ) := by
  let _ : MeasurableSpace (Point D) := past D t
  have ha (i) : Measurable (arm D t i) := measurable_const.sub (Thermal.xAdapted hN ht _)
  exact (((ha σ).inner (𝕜 := ℝ) (ha τ)).abs.pow_const k).stronglyMeasurable

lemma centered_bound (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (t : Level) (k : ℕ) (σ τ : Configuration D.N) :
    MemLp (centered D t k σ τ) ⊤ (law D) := by
  have hm := (centered_known hN ht t k σ τ).mono (pastLe hN ht t)
  refine MemLp.of_bound hm.aestronglyMeasurable ((2*2:ℝ)^k) ?_
  filter_upwards with ω
  have ha (i) : ‖arm D t i ω‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [unitSpin_norm]; linarith only [meanNorm D t ω])
  rw [Real.norm_eq_abs,centered,abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (ha _) (ha _) (norm_nonneg _) (by norm_num))) k

theorem centered_growth (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a ≤ b)
    (hk : 0 < k) (he : Even k) (hm : Measurable[past D a] H)
    (hb : MemLp H ⊤ (law D)) (hn : ∀ ω, 0 ≤ H ω) :
    (∫ ω, H ω * drawPair D a (centered D a k) ω ∂law D) ≤
      (∫ ω, H ω * drawPair D b (centered D a k) ω ∂law D) := by
  rw [drawPair_eq,drawPair_eq]
  refine pair_growth (pastLe hN ht a) (weight_bound D a) (weight_bound D b)
    (fun i j => hb.fun_mul (centered_bound hN ht _ _ i j))
    (fun i j => hm.stronglyMeasurable.mul (centered_known hN ht _ _ i j))
    (weight_project hN ht hab) (weight_known hN ht a) ?_
  intro ω
  simp only [centered,he.pow_abs]
  exact (gramPower (fun i => arm D a i ω) hk).smul (hn ω)

end
end SKSharp.Sides
