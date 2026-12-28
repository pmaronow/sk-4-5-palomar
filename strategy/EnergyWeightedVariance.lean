module
public import EnergyResolvedArm
public import EnergyConditionalPrediction
public import Mathlib.Probability.CondVar

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

theorem directionResidual_condExp (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p u : Level} (hpu : p ≤ u)
    {V : Path.Point D → Field D.N} (hV : Measurable[Path.past D u] V)
    (hv : ∀ ω, ‖V ω‖ ≤ 1) :
    (Path.law D)[directionResidual D V p|Path.past D u] =ᵐ[Path.law D]
      fun ω => directionResidual D V p ω - directionResidual D V u ω := by
  let P := Path.law D
  let m := Path.past D u
  let F := directionResidual D V p
  let R := Path.residual D p
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have hm := Path.pastLe hN hρ u
  have hxp := (x_past D hN hρ p).mono (Path.pastMono D hpu) le_rfl
  have hY : Integrable (Path.spin D) P := Integrable.of_bound (spin_measurable D).aestronglyMeasurable 1
    (.of_forall fun ω => (Path.spinNorm D ω).le)
  have hX : Integrable (Path.x D p) P := Integrable.of_bound (hxp.mono hm le_rfl).aestronglyMeasurable 1
    (.of_forall (Path.meanNorm D p))
  have hR : Integrable R P := hY.sub hX
  have hF : Integrable F P :=
    (directionResidual_memLp_top D hN hρ (hV.mono hm le_rfl) hv p).integrable le_top
  have hLin := condExp_bilin_of_stronglyMeasurable_left (μ := P) (m := m) (innerSL ℝ)
    hV.stronglyMeasurable hF hR
  have he := condExp_sub hY hX m
  filter_upwards [hLin,he,spin_condExp D hN hρ u] with ω hl hs hy
  change P[F|m] ω = _
  change P[F|m] ω = ⟪V ω,P[R|m] ω⟫_ℝ at hl
  change P[R|m] ω = P[Path.spin D|m] ω-P[Path.x D p|m] ω at hs
  rw [hl,hs,hy,condExp_of_stronglyMeasurable hm hxp.stronglyMeasurable hX]
  simp only [directionResidual, Path.residual, inner_sub_right]
  ring

theorem directionResidual_sq_condLe (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p u : Level} (hpu : p ≤ u)
    {V : Path.Point D → Field D.N} (hV : Measurable[Path.past D u] V)
    (hv : ∀ ω, ‖V ω‖ ≤ 1) :
    (Path.law D)[(fun ω => (directionResidual D V u ω)^2)|Path.past D u] ≤ᵐ[Path.law D]
      (Path.law D)[(fun ω => (directionResidual D V p ω)^2)|Path.past D u] := by
  let P := Path.law D
  let m := Path.past D u
  let F := directionResidual D V p
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have hF := (directionResidual_memLp_top D hN hρ (hV.mono (Path.pastLe hN hρ u) le_rfl) hv p).mono_exponent
    (show (2:ℝ≥0∞) ≤ ⊤ from le_top)
  have hv' : condVar m F P =ᵐ[P] P[(fun ω => (directionResidual D V u ω)^2)|m] := by
    unfold condVar
    apply condExp_congr_ae
    filter_upwards [directionResidual_condExp D hN hρ hpu hV hv] with ω hw
    change (F ω - P[F|m] ω)^2 = _
    rw [hw]
    simp only [F, sub_sub_cancel]
  exact hv'.symm.le.trans (condVar_ae_le_condExp_sq (Path.pastLe hN hρ u) hF)

theorem weightedDirectionVariance_mono (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p u : Level} (hpu : p ≤ u)
    {V : Path.Point D → Field D.N} (hV : Measurable[Path.past D u] V)
    (hv : ∀ ω, ‖V ω‖ ≤ 1)
    {H : Path.Point D → ℝ} (hH : StronglyMeasurable[Path.past D u] H)
    (hB : MemLp H ⊤ (Path.law D)) (hH₀ : 0 ≤ᵐ[Path.law D] H) :
    (∫ ω, H ω*(directionResidual D V u ω)^2 ∂Path.law D) ≤
      ∫ ω, H ω*(directionResidual D V p ω)^2 ∂Path.law D := by
  let P := Path.law D
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have hm := Path.pastLe hN hρ u
  have hVm : Measurable V := hV.mono hm le_rfl
  let Y := fun q ω => (directionResidual D V q ω)^2
  have hi (q : Level) : MemLp (Y q) ⊤ P :=
    Power.boundedPow (directionResidual_memLp_top D hN hρ hVm hv q) 2
  have hEq (q : Level) := integrated_weighted_condExp hm ((hi q).integrable le_top) hH
    ((hB.fun_mul (hi q)).integrable le_top)
  change (∫ ω, H ω*Y u ω ∂P) ≤ ∫ ω, H ω*Y p ω ∂P
  rw [← hEq u,← hEq p]
  refine integral_mono_ae ((hB.fun_mul ((hi u).condExp le_top)).integrable le_top)
    ((hB.fun_mul ((hi p).condExp le_top)).integrable le_top) ?_
  filter_upwards [hH₀,directionResidual_sq_condLe D hN hρ hpu hV hv] with ω h₀ hω
  exact mul_le_mul_of_nonneg_left hω h₀

theorem resolvedFutureCovariance_weighted_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z s p u : Level} (hzs : z ≤ s) (hsu : s < u) (hpu : p ≤ u)
    {H : Path.Point D → ℝ} (hm : StronglyMeasurable[Path.past D p] H) (hH : MemLp H ⊤ (Path.law D))
    (hH₀ : 0 ≤ᵐ[Path.law D] H)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hH₂ : (∫ ω, (H ω)^2 ∂Path.law D) ≤ B^2)
    (hG₂ : (∫ ω, ‖Path.x D z ω‖^4 ∂Path.law D) ≤ G^2) :
    (∫ ω, |H ω*⟪Path.x D p ω,covarianceOperator D u ω (Path.x D z ω)⟫_ℝ| ∂Path.law D) ≤
      Real.sqrt (∫ ω, H ω*Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D) *
        Real.sqrt (B*(2160/elapsedClock D s u)*G) := by
  have hV := x_past D hN hρ p
  have hu := Path.pastMono D hpu
  have hVu := hV.mono hu le_rfl
  have hmu := hm.mono hu
  have hv := Path.meanNorm D p
  have hp : ∀ᵐ ω ∂Path.law D, (covarianceMatrix D u ω).PosSemidef ∧
      (covarianceMatrix D u ω-covarianceMatrix D u ω).PosSemidef := by
    filter_upwards [covarianceMatrix_ae_posSemidef D hN hρ] with ω hω
    exact ⟨hω u, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩
  have h := resolvedArm_direction_weighted_le D hN hρ hzs hsu hVu hv
    (fun ω => covarianceMatrix D u ω) hp hmu hH hH₀ hB hG hH₂ hG₂
  obtain ⟨_,_,he⟩ := weightedCovariance_quadratic D hN hρ p hV hv hm hH
  obtain ⟨_,_,he'⟩ := weightedCovariance_quadratic D hN hρ u hVu hv hmu hH
  have hVar := weightedDirectionVariance_mono D hN hρ hpu hVu hv hmu hH hH₀
  rw [← he,← he'] at hVar
  exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hVar) (Real.sqrt_nonneg _))

end
end SKSharp.Energy
