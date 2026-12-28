module
public import LowerWindowDecompose
public import LowerTinyLag
public import LowerAverageMoment
public import LowerTruncateAverage

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1000000

theorem average_earlierMeanSquare (D : Trial)
    (π : ProbabilityMeasure Level) {d h u A : ℝ} (hu : u ∈ Icc 0 d)
    (hπ : ∀ᵐ (q : Level) ∂(π : Measure Level), (q:ℝ) ∈ Icc d (d+h))
    (j : ℕ) (hA : ∀ t ∈ Icc (0:ℝ) (d+h),
      (∫ ω, (‖realPath D t ω‖^2)^j ∂law D) ≤ A) :
    (∫ ω, (∫ q : Level, ‖realPath D ((q:ℝ)-u) ω‖^2 ∂(π : Measure Level))^j ∂law D) ≤ A := by
  have hPhys : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  have hm : Measurable (fun z : Level × Point D => ((z.1:ℝ)-u,z.2)) :=
    ((measurable_subtype_coe.comp measurable_fst).sub_const u).prodMk measurable_snd
  have hF : Measurable (fun z : Level × Point D => ‖realPath D ((z.1:ℝ)-u) z.2‖^2) :=
    ((realPath_measurable D).comp hm).norm.pow_const 2
  refine LowerTruncation.moment_average_le (π : Measure Level) (law D)
    (fun (q : Level) (ω : Point D) => ‖realPath D ((q:ℝ)-u) ω‖^2) hF (C := 1)
    (fun q ω => ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (realPath_norm D _ _)⟩) j (B:=A) ?_
  filter_upwards [hπ] with q hq
  exact hA _ ⟨by linarith only [hu.2,hq.1],by linarith only [hu.1,hq.2]⟩

theorem average_lagSquare_large (D : Trial)
    (π : ProbabilityMeasure Level) {d h u A : ℝ} (hu : 0 ≤ u) (hud : 2*u ≤ d)
    (hπ : ∀ᵐ (q : Level) ∂(π : Measure Level), (q:ℝ) ∈ Icc d (d+h))
    (j : ℕ) (hA : ∀ t ∈ Icc (0:ℝ) (d+h),
      (∫ ω, (‖realPath D t ω‖^2)^j ∂law D) ≤ A) :
    (∫ ω, (∫ q : Level, lagSquare D u q ω ∂(π : Measure Level))^j ∂law D) ≤
      4^j*(2*A) := by
  have hPhys : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let F (q : Level) (ω : Point D) : ℝ := lagSquare D u (q:ℝ) ω
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun z : Level × Point D => ‖lagStep D u (z.1:ℝ) z.2‖^2)
    exact (lagStep_joint D u).norm.pow_const 2
  have hFb (q : Level) (ω : Point D) : F q ω ∈ Icc 0 (4:ℝ) :=
    lagSquare_bounds D u q ω
  change (∫ ω, (∫ q, F q ω ∂(π : Measure Level))^j ∂law D) ≤ _
  refine LowerTruncation.moment_average_le (π : Measure Level) (law D)
    F hF hFb j (B:=4^j*(2*A)) ?_
  filter_upwards [hπ] with q hq
  let P : Measure (Point D) := law D
  let A₁ (ω : Point D) : ℝ := ‖realPath D ((q:ℝ)-u) ω‖^2
  let A₂ (ω : Point D) : ℝ := ‖realPath D ((q:ℝ)-2*u) ω‖^2
  have hI (t : ℝ) : Integrable (fun ω : Point D => (‖realPath D t ω‖^2)^j) P := by
    have hc : Measurable (fun ω : Point D => (t,ω)) :=
      measurable_const.prodMk measurable_id
    have hg := ((realPath_measurable D).comp hc).norm.pow_const 2
    have hg' : Measurable (fun ω : Point D => (‖realPath D t ω‖^2)^j) := hg.pow_const j
    refine Integrable.of_bound hg'.aestronglyMeasurable 1 (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) _)]
    exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (realPath_norm D t ω))
  have hL (ω : Point D) : lagSquare D u q ω ≤ 2*(A₁ ω+A₂ ω) := by
    change ‖realPath D ((q:ℝ)-u) ω-realPath D ((q:ℝ)-2*u) ω‖^2 ≤ 2*(A₁ ω+A₂ ω)
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    dsimp [A₁,A₂]
    nlinarith only [sq_nonneg (‖realPath D ((q:ℝ)-u) ω‖-‖realPath D ((q:ℝ)-2*u) ω‖)]
  have hr (ω : Point D) : lagSquare D u q ω^j ≤ 4^j*(A₁ ω^j+A₂ ω^j) := by
    refine (pow_le_pow_left₀ (lagSquare_bounds D u q ω).1 (hL ω) j).trans ?_
    rw [mul_pow]
    have hA₁ : 0 ≤ A₁ ω := sq_nonneg _
    have hA₂ : 0 ≤ A₂ ω := sq_nonneg _
    refine (mul_le_mul_of_nonneg_left (LowerTruncation.add_pow_le j hA₁ hA₂)
      (by positivity : 0 ≤ (2:ℝ)^j)).trans_eq ?_
    rw [← mul_assoc,← mul_pow]
    norm_num
  have hI₁ : Integrable (fun ω : Point D => A₁ ω^j) P := hI ((q:ℝ)-u)
  have hI₂ : Integrable (fun ω : Point D => A₂ ω^j) P := hI ((q:ℝ)-2*u)
  have hg : Integrable (fun ω : Point D => 4^j*(A₁ ω^j+A₂ ω^j)) P :=
    (hI₁.add hI₂).const_mul (4^j)
  calc
    _ ≤ ∫ ω, 4^j*(A₁ ω^j+A₂ ω^j) ∂P :=
      integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (lagSquare_bounds D u q ω).1 j)
        hg (.of_forall hr)
    _ = 4^j*((∫ ω, A₁ ω^j ∂P)+(∫ ω, A₂ ω^j ∂P)) := by
      rw [integral_const_mul,integral_add hI₁ hI₂]
    _ ≤ _ := by
      have h₁ := hA ((q:ℝ)-u) ⟨by linarith only [hu,hud,hq.1],by linarith only [hu,hq.2]⟩
      have h₂ := hA ((q:ℝ)-2*u) ⟨by linarith only [hud,hq.1],by linarith only [hu,hq.2]⟩
      exact mul_le_mul_of_nonneg_left ((add_le_add h₁ h₂).trans_eq (by ring)) (by positivity)

theorem average_terminalLagSquare (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) {d h u : ℝ} (hu : 0 ≤ u) (hud : 2*u ≤ d)
    (hπ : ∀ᵐ (q : Level) ∂(π : Measure Level), (q:ℝ) ∈ Icc d (d+h)) (j : ℕ) :
    (∫ ω, (∫ q : Level, ‖x D q ω-realPath D ((q:ℝ)-2*u) ω‖^2 ∂(π : Measure Level))^(j+1)
      ∂law D) ≤ 4^j*(clockMass D.N D.β D.ρ*(2*u)) := by
  have hPhys : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let F (q : Level) (ω : Point D) : ℝ := ‖x D q ω-realPath D ((q:ℝ)-2*u) ω‖^2
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun z : Level × Point D => ‖x D z.1 z.2-realPath D ((z.1:ℝ)-2*u) z.2‖^2)
    exact ((x_joint D).sub (realPath_shift_joint D (2*u))).norm.pow_const 2
  have hFb (q : Level) (ω : Point D) : F q ω ∈ Icc 0 (4:ℝ) := by
    have h₁ : ‖x D q ω-realPath D ((q:ℝ)-2*u) ω‖ ≤ (2:ℝ) :=
      (norm_sub_le _ _).trans ((add_le_add (meanNorm D q ω) (realPath_norm D _ _)).trans_eq (by norm_num))
    exact ⟨sq_nonneg _,(pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans_eq (by norm_num)⟩
  change (∫ ω, (∫ q, F q ω ∂(π : Measure Level))^(j+1) ∂law D) ≤ _
  refine LowerTruncation.moment_average_le (π : Measure Level) (law D)
    F hF hFb (j+1) (B:=4^j*(clockMass D.N D.β D.ρ*(2*u))) ?_
  filter_upwards [hπ] with q hq
  have ha : (q:ℝ)-2*u ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hq.1,hud],by linarith only [q.prop.2,hu]⟩
  let a : Level := ⟨(q:ℝ)-2*u,ha⟩
  have hab : a ≤ q := sub_le_self _ (mul_nonneg (by norm_num) hu)
  have he (ω : Point D) : realPath D ((q:ℝ)-2*u) ω = x D a ω := by
    unfold realPath
    rw [projIcc_of_mem zero_le_one ha]
  change (∫ ω, (‖x D q ω-realPath D ((q:ℝ)-2*u) ω‖^2)^(j+1) ∂law D) ≤ _
  simp_rw [he]
  have hm := displacementMoment_traceRate D hN hρ hab j
  have heq : (q:ℝ)-(a:ℝ) = 2*u := by dsimp [a]; ring
  rw [heq] at hm
  exact hm

end
end SKSharp.Path
