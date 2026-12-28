module
public import SX.EarlyLong.Statements.Mixed
public import EnergyArmIntegral
public import ShortThermalPath
public import ShortThermalTrace
public import Release

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory SKUpper

private theorem abs_integral_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R L : Ω → ℝ) (hR : Integrable (fun ω => R ω ^ 2) μ)
    (hL : Integrable (fun ω => L ω ^ 2) μ) :
    |∫ ω, R ω * L ω ∂μ| ≤ Real.sqrt (∫ ω, R ω ^ 2 ∂μ) * Real.sqrt (∫ ω, L ω ^ 2 ∂μ) := by
  have hpt : ∀ᵐ ω ∂μ, |R ω * L ω| ≤ Real.sqrt (R ω ^ 2) * Real.sqrt (L ω ^ 2) := by
    refine .of_forall fun ω => ?_
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul]
  have h := SKSharp.Energy.integral_abs_le_sqrt_mul (μ := μ) (f := fun ω => R ω * L ω) hR hL
    (.of_forall fun ω => sq_nonneg _) (.of_forall fun ω => sq_nonneg _) hpt
  exact abs_integral_le_integral_abs.trans h

public theorem MixedResidual : SKSharp.EL.MixedResidualStatement := by
  intro s w p hint hbd z
  have hN : 2 ≤ s.D.N := by
    have h1 := s.hm
    have h2 := s.size
    omega
  have hρ : 0 < s.D.ρ := s.time.1
  have hL : Integrable (fun ω => (Thermal.longitudinalResidual s.D z ω) ^ 2) (Path.law s.D) :=
    (Thermal.directionMemLp hN hρ z z 2).integrable_sq
  have hlong : (∫ ω, (Thermal.longitudinalResidual s.D z ω) ^ 2 ∂Path.law s.D) =
      SKUpper.longitudinal s.D z :=
    Thermal.longitudinal_eq_native s.D z
  have hnn : 0 ≤ SKUpper.longitudinal s.D z := by
    rw [← hlong]
    exact integral_nonneg fun _ => sq_nonneg _
  have hEq : physicalThermalSquare s.D z =
      meanCovarianceSquare s.D z + 2 * SKUpper.longitudinal s.D z :=
    (SKSharp.native.thermal.1 s.D hN hρ).2 z
  have hmc : 0 ≤ meanCovarianceSquare s.D z := (Thermal.traceChain s.D hN hρ z).2.1
  have hz : (∫ ω, (Thermal.longitudinalResidual s.D z ω) ^ 2 ∂Path.law s.D) ≤
      physicalThermalSquare s.D z := by
    rw [hlong, hEq]
    linarith only [hnn, hmc]
  have hcs := abs_integral_mul_le_sqrt (SKSharp.EL.Cut.residual s w p)
    (Thermal.longitudinalResidual s.D z) hint hL
  unfold SKSharp.EL.thermRoot
  exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hbd) (Real.sqrt_le_sqrt hz)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end SKSharp.EarlyLong.Proofs
