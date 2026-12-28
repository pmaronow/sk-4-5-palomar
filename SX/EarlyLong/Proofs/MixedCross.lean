module
public import SX.EarlyLong.Statements.Mixed
public import EnergyArmIntegral

namespace SKSharp.EarlyLong.Proofs

public theorem MixedCross : SKSharp.EL.MixedCrossStatement := by
  unfold SKSharp.EL.MixedCrossStatement
  intro s w p a d hd _ hR hRbd hP hPbd
  have hpt : ∀ᵐ ω ∂(Path.law s.D),
      |SKSharp.EL.Cut.residual s w p ω * SKSharp.EL.prefixIntegral s a ω| ≤
        Real.sqrt ((SKSharp.EL.Cut.residual s w p ω)^2) *
          Real.sqrt ((SKSharp.EL.prefixIntegral s a ω)^2) :=
    Filter.Eventually.of_forall fun ω => by
      rw [abs_mul, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  have hCS := SKSharp.Energy.integral_abs_le_sqrt_mul hR hP
    (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    (Filter.Eventually.of_forall fun ω => sq_nonneg _) hpt
  have habs := (MeasureTheory.abs_integral_le_integral_abs (μ := Path.law s.D)
    (f := fun ω => SKSharp.EL.Cut.residual s w p ω * SKSharp.EL.prefixIntegral s a ω)).trans hCS
  have hR' : Real.sqrt (∫ ω, (SKSharp.EL.Cut.residual s w p ω)^2 ∂(Path.law s.D)) ≤
      SKSharp.EL.thermRoot s p := by
    unfold SKSharp.EL.thermRoot
    exact Real.sqrt_le_sqrt hRbd
  have hP' : Real.sqrt (∫ ω, (SKSharp.EL.prefixIntegral s a ω)^2 ∂(Path.law s.D)) ≤ d := by
    calc Real.sqrt (∫ ω, (SKSharp.EL.prefixIntegral s a ω)^2 ∂(Path.law s.D))
        ≤ Real.sqrt (d^2) := Real.sqrt_le_sqrt hPbd
      _ = d := Real.sqrt_sq hd
  have hT : 0 ≤ SKSharp.EL.thermRoot s p := by
    unfold SKSharp.EL.thermRoot
    exact Real.sqrt_nonneg _
  have hmul := mul_le_mul hR' hP' (Real.sqrt_nonneg _) hT
  rw [mul_comm d]
  exact habs.trans hmul

end SKSharp.EarlyLong.Proofs
