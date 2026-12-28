module
public import SKUpper.Marked.PotentialComparisonGaussian
public import FourPapersCommon.FiniteStateGaussianConvolutionCovariance
public import QuantitativeFollowup.GaussianShiftFiniteMesh
public import QuantitativeFollowup.GaussianShiftMassStability

@[expose] public section
noncomputable section

open scoped BigOperators NNReal

namespace SKUpper.Marked

open FourPapersCommon QuantitativePaper QuantitativeFollowup

private theorem rowGaussianInput_single {m : ℕ} (R : CascadeRow m) (a b : Level)
    (i : Fin m) (σ : Configuration m) :
    rowGaussianInput R a b (EuclideanSpace.single i 1) σ =
      Real.sqrt ((R.clock i b - R.clock i a).toNNReal : ℝ) * Paper.spinSign (σ i) := by
  rw [rowGaussianInput, ContinuousLinearMap.comp_apply, rowGaussianEnergy_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem rowGaussianInput_covariance {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b)
    (σ τ : Configuration m) :
    finiteStateSpectralCovariance (rowGaussianInput R a b) σ τ =
      ∑ i, (R.clock i b - R.clock i a) * Paper.spinSign (σ i) * Paper.spinSign (τ i) := by
  unfold finiteStateSpectralCovariance
  apply Finset.sum_congr rfl
  intro i _
  have hi := sub_nonneg.mpr (hc i hab)
  rw [rowGaussianInput_single, rowGaussianInput_single, Real.coe_toNNReal _ hi]
  calc
    _ = (Real.sqrt (R.clock i b - R.clock i a)) ^ 2 *
          Paper.spinSign (σ i) * Paper.spinSign (τ i) := by ring
    _ = _ := by rw [Real.sq_sqrt hi]

theorem rowGaussianStep_split {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c)
    (mass : ℝ) (F : FiniteStateField (Configuration m) → ℝ) {L : ℝ≥0}
    (hF : LipschitzWith L F) :
    finiteStateGaussianStep mass (rowGaussianInput R a b)
        (finiteStateGaussianStep mass (rowGaussianInput R b c) F) =
      finiteStateGaussianStep mass (rowGaussianInput R a c) F := by
  funext H
  apply finiteStateGaussianStep_convolution_of_covariance _ _ _ _ _ F hF H
  intro σ τ
  rw [rowGaussianInput_covariance R hc (hab.trans hbc),
    rowGaussianInput_covariance R hc hab, rowGaussianInput_covariance R hc hbc,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem norm_rowGaussianDiagonal_le {m : ℕ} (v : Fin m → ℝ≥0) :
    ‖rowGaussianDiagonal v‖ ≤ Real.sqrt (∑ i, (v i : ℝ)) := by
  have hsum : 0 ≤ ∑ i, (v i : ℝ) := Finset.sum_nonneg fun i _ => (v i).coe_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hsum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [rowGaussianDiagonal_apply, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (v i).coe_nonneg]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z i) 2) (v i).coe_nonneg

theorem rowGaussianInput_norm_le {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b) :
    ‖rowGaussianInput R a b‖ ≤ ‖rowGaussianEnergy m‖ *
      Real.sqrt (∑ i, (R.clock i b - R.clock i a)) := by
  unfold rowGaussianInput
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr (hc _ hab))] using
    (norm_rowGaussianDiagonal_le (fun i => (R.clock i b - R.clock i a).toNNReal))

theorem rowGaussianInput_norm_sq_le {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b) :
    ‖rowGaussianInput R a b‖ ^ 2 ≤ ‖rowGaussianEnergy m‖ ^ 2 *
      (∑ i, (R.clock i b - R.clock i a)) := by
  have hsum : 0 ≤ ∑ i, (R.clock i b - R.clock i a) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hc i hab)
  calc
    _ ≤ (‖rowGaussianEnergy m‖ * Real.sqrt (∑ i, (R.clock i b - R.clock i a))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (rowGaussianInput_norm_le R hc hab) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hsum]

theorem rowGaussianStep_mass_abs_sub_le {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b)
    (F : FiniteStateField (Configuration m) → ℝ) (hF : LipschitzWith 1 F) (hF₁ : ContDiff ℝ 1 F)
    (x : FiniteStateField (Configuration m)) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |finiteStateGaussianStep s (rowGaussianInput R a b) F x -
      finiteStateGaussianStep t (rowGaussianInput R a b) F x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * (∑ i, (R.clock i b - R.clock i a)) * |s - t| := by
  have h := gaussianShiftColeHopf_mass_abs_sub_le F 1 hF hF₁ (rowGaussianInput R a b) x s t hs ht
  simp only [gaussianShiftColeHopf_eq_finiteStateGaussianStep, NNReal.coe_one, one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (rowGaussianInput_norm_sq_le R hc hab) (abs_nonneg _))

theorem rowGaussianStep_input_abs_sub_le {m : ℕ} (R : CascadeRow m) (a b : Level)
    (F G : FiniteStateField (Configuration m) → ℝ) (hF : LipschitzWith 1 F) (hG : LipschitzWith 1 G)
    (x : FiniteStateField (Configuration m)) (s : ℝ) (hs : 0 ≤ s)
    (C : ℝ) (hC : ∀ y, |F y - G y| ≤ C) :
    |finiteStateGaussianStep s (rowGaussianInput R a b) F x -
      finiteStateGaussianStep s (rowGaussianInput R a b) G x| ≤ C := by
  simpa only [gaussianShiftColeHopf_eq_finiteStateGaussianStep] using
    (gaussianShiftColeHopf_input_abs_sub_le F G 1 hF hG (rowGaussianInput R a b) s hs C hC x)

end SKUpper.Marked
