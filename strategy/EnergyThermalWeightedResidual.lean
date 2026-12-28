module
public import EnergySecularNear
public import MovingNorm

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def weightedLongitudinal (D : Trial) (p : Level) (H : Path.Point D → ℝ) :=
  ∫ ω, H ω*(Thermal.longitudinalResidual D p ω)^2 ∂Path.law D

theorem weightedLongitudinal_eq_form (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : Level) {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D))
    (hHm : StronglyMeasurable[Path.past D p] H) :
    weightedLongitudinal D p H = ∫ ω, H ω*Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D := by
  obtain ⟨_,_,h⟩ := weightedCovariance_quadratic D hN hρ p (x_past D hN hρ p) (Path.meanNorm D p) hHm hH
  exact h.symm

theorem weighted_real_mul_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H F G : Ω → ℝ} (hH : MemLp H ⊤ P) (hH₀ : 0 ≤ᵐ[P] H) (hF : MemLp F ⊤ P) (hG : MemLp G ⊤ P) :
    |∫ ω, H ω*F ω*G ω ∂P| ≤ Real.sqrt (∫ ω, H ω*(F ω)^2 ∂P)*Real.sqrt (∫ ω, H ω*(G ω)^2 ∂P) := by
  have hIF : Integrable (fun ω => H ω*(F ω)^2) P := (hH.fun_mul (Power.boundedPow hF 2)).integrable le_top
  have hIG : Integrable (fun ω => H ω*(G ω)^2) P := (hH.fun_mul (Power.boundedPow hG 2)).integrable le_top
  have hh : ∀ᵐ ω ∂P, |H ω*F ω*G ω| ≤ Real.sqrt (H ω*(F ω)^2)*Real.sqrt (H ω*(G ω)^2) := by
    filter_upwards [hH₀] with ω hω
    rw [abs_mul,abs_mul,abs_of_nonneg hω,Real.sqrt_mul hω,Real.sqrt_mul hω,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]
    have he (x y z : ℝ) : x^2*y*z = (x*y)*(x*z) := by ring
    rw [← he,Real.sq_sqrt hω]
  exact abs_integral_le_integral_abs.trans (integral_abs_le_sqrt_mul hIF hIG
    (hH₀.mono fun _ h => mul_nonneg h (sq_nonneg _)) (hH₀.mono fun _ h => mul_nonneg h (sq_nonneg _)) hh)

theorem weighted_matrixPair_longitudinal_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p q u : Level} (hpu : p ≤ u) (hqu : q ≤ u) (A : Path.Point D → RealMatrix D.N)
    (hA : ∀ᵐ ω ∂Path.law D, (A ω).PosSemidef ∧ (covarianceMatrix D u ω-A ω).PosSemidef)
    {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hH₀ : 0 ≤ᵐ[Path.law D] H)
    (hHm : StronglyMeasurable[Path.past D u] H) :
    |∫ ω, H ω*⟪Path.x D p ω,matrixOp (A ω) (Path.x D q ω)⟫_ℝ ∂Path.law D| ≤
      Real.sqrt (weightedLongitudinal D p H)*Real.sqrt (weightedLongitudinal D q H) := by
  have hBound {z : Level} (hzu : z ≤ u) :
      (∫ ω, H ω*Path.covarianceForm D u (Path.x D z ω) ω ∂Path.law D) ≤ weightedLongitudinal D z H := by
    have hV := (x_past D hN hρ z).mono (Path.pastMono D hzu) le_rfl
    obtain ⟨_,_,he⟩ := weightedCovariance_quadratic D hN hρ u hV (Path.meanNorm D z) hHm hH
    rw [he]
    exact weightedDirectionVariance_mono D hN hρ hzu hV (Path.meanNorm D z) hHm hH hH₀
  exact (weighted_matrixPair_abs_le D hN hρ hpu hqu A hA hH hHm hH₀).trans
    (mul_le_mul (Real.sqrt_le_sqrt (hBound hpu)) (Real.sqrt_le_sqrt (hBound hqu))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem weighted_longitudinal_mul_abs_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p q : Level) {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hH₀ : 0 ≤ᵐ[Path.law D] H) :
    |∫ ω, H ω*Thermal.longitudinalResidual D p ω*Thermal.longitudinalResidual D q ω ∂Path.law D| ≤
      Real.sqrt (weightedLongitudinal D p H)*Real.sqrt (weightedLongitudinal D q H) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  exact weighted_real_mul_abs_le hH hH₀ (Thermal.directionMemLp hN hρ p p ⊤) (Thermal.directionMemLp hN hρ q q ⊤)

theorem weighted_longitudinal_projected_mul_abs_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p q u : Level) {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hH₀ : 0 ≤ᵐ[Path.law D] H)
    (hHm : StronglyMeasurable[Path.past D u] H) :
    |∫ ω, H ω*Thermal.longitudinalResidual D p ω*
      (Path.law D)[Thermal.longitudinalResidual D q|Path.past D u] ω ∂Path.law D| ≤
      Real.sqrt (weightedLongitudinal D p H)*Real.sqrt (weightedLongitudinal D q H) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have hq := Thermal.directionMemLp hN hρ q q ⊤
  have h := weighted_real_mul_abs_le hH hH₀ (Thermal.directionMemLp hN hρ p p ⊤)
    (show MemLp ((Path.law D)[Thermal.longitudinalResidual D q|Path.past D u]) ⊤ (Path.law D) from hq.condExp le_top)
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (Moving.cond_square (Path.pastLe hN hρ u) hH hH₀ hHm hq)) (Real.sqrt_nonneg _))

end
end SKSharp.Energy
