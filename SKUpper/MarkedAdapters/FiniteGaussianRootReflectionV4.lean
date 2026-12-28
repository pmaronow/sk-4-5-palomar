module
public import SKUpper.MarkedAdapters.FiniteProfileGaussianMomentV4
public import FourPapersCommon.FiniteStateGaussianLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical

set_option maxHeartbeats 1500000

namespace SKUpper.Marked
open FourPapersCommon FiniteCascadeGenealogy FiniteTerminalGenealogy

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S] [DecidableEq J]

theorem finiteGaussianSpinNumeratorV4_eq_of_rootCovariance
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (B C : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (hcov : ∀ σ τ, finiteStateSpectralCovariance B σ τ = finiteStateSpectralCovariance C σ τ)
    (P : Samples S T.asGenealogy → ℝ) (hP : Measurable P) :
    finiteGaussianSpinNumeratorV4 V a L s T B P = finiteGaussianSpinNumeratorV4 V a L s T C P := by
  let K := finiteCascadeGenealogyKernel V a L T.asGenealogy
  have : IsMarkovKernel K := isMarkovKernel_finiteCascadeGenealogyKernel V a ha L T.asGenealogy
  let F := fun Y => Real.exp (s * finiteStateGaussianTerminalCascade V a L d Y) * ∫ σ, P σ ∂K Y
  have hF : Measurable F :=
    (((finiteStateGaussianTerminalCascade_lipschitz V a ha L d).continuous.measurable.const_mul s).exp).mul
      hP.stronglyMeasurable.integral_kernel.measurable
  change (∫ z, F (B z) ∂stdGaussian (FiniteStateGaussianInput J)) =
    ∫ z, F (C z) ∂stdGaussian (FiniteStateGaussianInput J)
  rw [← integral_map B.continuous.measurable.aemeasurable hF.aestronglyMeasurable,
    ← integral_map C.continuous.measurable.aemeasurable hF.aestronglyMeasurable,
    stdGaussian_map_eq_of_spectral_covariance B C hcov]

theorem finiteGaussianSpinNumeratorV4_even_disjoint_root
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (hL : ∀ t, L (-t) = L t)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (B₀ B₁ : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (hsep : ∀ i : J, B₀ (EuclideanSpace.single i 1) = 0 ∨ B₁ (EuclideanSpace.single i 1) = 0)
    (P : Samples S T.asGenealogy → ℝ) (hP : Measurable P) (t : ℝ) :
    finiteGaussianSpinNumeratorV4 V a (L (-t)) s T (B₀ + (-t) • B₁) P =
      finiteGaussianSpinNumeratorV4 V a (L t) s T (B₀ + t • B₁) P := by
  rw [hL]
  apply finiteGaussianSpinNumeratorV4_eq_of_rootCovariance V a ha (L t) s T _ _ _ P hP
  intro σ τ
  unfold finiteStateSpectralCovariance
  apply Finset.sum_congr rfl
  intro i _
  rcases hsep i with h | h
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, h, zero_add,
      PiLp.smul_apply, smul_eq_mul]
    ring
  · simp [h]

end SKUpper.Marked
