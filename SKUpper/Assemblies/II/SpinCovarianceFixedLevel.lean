module
public import SKUpper.Native.PhysicalDictionary
public import SKUpper.Native.Interpolation
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper
open scoped BigOperators
namespace SKUpper

theorem spinCovarianceFixedLevel_of_deps :
    VectorKernelNativeStatement → JointSpinVersionStatement → SpinCovarianceFixedLevelStatement := by
  intro native joint D hρ q
  have hweight : ∀ᵐ z ∂physicalLaw D, ∀ σ : Configuration D.N,
      jointSpinWeight D q z σ = (terminalKernel D q z).real {σ} :=
    ae_all_iff.mpr ((joint D hρ).2 q)
  have hmoment : ∀ᵐ z ∂physicalLaw D, ∀ i j : Fin D.N,
      (∫ σ, Paper.spinSign (σ i) * Paper.spinSign (σ j) ∂(terminalKernel D q z)) =
        vectorMeasureSpinCovariance D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q z.1 i j +
        spinMean D q z.1 i * spinMean D q z.1 j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      native.2.2 D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q i j
  filter_upwards [hweight, hmoment] with z hz hw
  funext i j
  have : IsFiniteMeasure (terminalKernel D q z) := by
    unfold terminalKernel
    infer_instance
  have hInt := hw i j
  rw [integral_fintype Integrable.of_finite] at hInt
  change (∑ σ : Configuration D.N, Paper.spinSign (σ i) * Paper.spinSign (σ j) *
    jointSpinWeight D q z σ) - spinMean D q z.1 i * spinMean D q z.1 j = _
  simp only [hz, smul_eq_mul] at *
  rw [show (∑ σ : Configuration D.N, Paper.spinSign (σ i) * Paper.spinSign (σ j) *
      (terminalKernel D q z).real {σ}) =
      (∑ σ : Configuration D.N, (terminalKernel D q z).real {σ} *
        (Paper.spinSign (σ i) * Paper.spinSign (σ j))) by
    exact Finset.sum_congr rfl (fun σ _ => mul_comm _ _)]
  rw [hInt]
  ring

end SKUpper
