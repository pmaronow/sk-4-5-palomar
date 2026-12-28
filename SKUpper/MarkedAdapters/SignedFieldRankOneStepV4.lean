module
public import SKUpper.MarkedAdapters.FiniteSignedGaussianMapsV4
public import FourPapersCommon.FiniteStateGaussianConvolutionCovariance

@[expose] public section
noncomputable section
open Set
open scoped Classical NNReal

namespace SKUpper.Marked
open FourPapersCommon

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def sourceFixedFieldMapV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2) (a b : Level) :=
  (rowGaussianEnergy _).comp (rowGaussianDiagonal (fun i : Fin ((D.N-1)+2) =>
    if i = probeSite D color then 0 else
      ((twoProbeRow D (sourceAxis ζ color 0)).clock i b -
        (twoProbeRow D (sourceAxis ζ color 0)).clock i a).toNNReal))

def sourceProbeFieldDirectionV4 (D : Trial) (color : Fin 2) :=
  (rowGaussianEnergy _).comp (rowGaussianDiagonal (fun i : Fin ((D.N-1)+2) =>
    if i = probeSite D color then 1 else 0))

def sourceSignedProbeFieldAmplitudeV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (a b : Level) (t : ℝ) : ℝ :=
  let i := probeSite D color
  let Δ := fun x => (twoProbeRow D (sourceAxis ζ color x)).clock i b -
    (twoProbeRow D (sourceAxis ζ color x)).clock i a
  Real.sqrt (((1-t^2)*Δ 0+t^2*Δ 1).toNNReal : ℝ)

private theorem nonprobe_clock_endpoints_eqV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {i : Fin ((D.N-1)+2)} (hi : i ≠ probeSite D color) (q : Level) :
    (twoProbeRow D (sourceAxis ζ color 1)).clock i q =
      (twoProbeRow D (sourceAxis ζ color 0)).clock i q := by
  have h₀ := NumeratorCovariance.axis_clock_sub D ζ color (left_mem_Icc.mpr zero_le_one) i q
  have h₁ := NumeratorCovariance.axis_clock_sub D ζ color (right_mem_Icc.mpr zero_le_one) i q
  simp only [ite_eq_right hi] at h₀ h₁
  linarith

theorem sourceSignedFieldMap_decompositionV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (a b : Level) (t : ℝ) :
    sourceSignedFieldMapV4 D ζ color a b t = sourceFixedFieldMapV4 D ζ color a b +
      sourceSignedProbeFieldAmplitudeV4 D ζ color a b t • sourceProbeFieldDirectionV4 D color := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [sourceSignedFieldMapV4,sourceFixedFieldMapV4,sourceProbeFieldDirectionV4,
    ContinuousLinearMap.comp_apply,add_apply,smul_apply,← map_smul,← map_add]
  congr 1
  ext i
  simp only [rowGaussianDiagonal_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases hi : i = probeSite D color
  · subst i
    simp [sourceSignedProbeFieldAmplitudeV4]
  · rw [nonprobe_clock_endpoints_eqV4 D ζ color hi b,nonprobe_clock_endpoints_eqV4 D ζ color hi a]
    ring_nf
    simp [hi,mul_comm]

theorem sourceSignedFieldStep_eq_rankOneSplitV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (a b : Level) (t mass : ℝ)
    (F : FiniteStateField (SourceSpin D) → ℝ) {C : ℝ≥0} (hF : LipschitzWith C F)
    (H : FiniteStateField (SourceSpin D)) :
    finiteStateGaussianStep mass (sourceSignedFieldMapV4 D ζ color a b t) F H =
      finiteStateGaussianStep mass (sourceFixedFieldMapV4 D ζ color a b)
        (finiteStateGaussianStep mass (sourceSignedProbeFieldAmplitudeV4 D ζ color a b t •
          sourceProbeFieldDirectionV4 D color) F) H := by
  rw [sourceSignedFieldMap_decompositionV4]
  symm
  apply finiteStateGaussianStep_convolution_of_covariance _ _ _ _ _ _ hF
  intro σ τ
  unfold finiteStateSpectralCovariance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hF0 : i = probeSite D color →
      sourceFixedFieldMapV4 D ζ color a b (EuclideanSpace.single i 1) = 0 := by
    intro hi
    simp only [sourceFixedFieldMapV4,ContinuousLinearMap.comp_apply]
    have hDiag : rowGaussianDiagonal (fun j : Fin ((D.N-1)+2) => if j = probeSite D color then 0 else
        ((twoProbeRow D (sourceAxis ζ color 0)).clock j b -
          (twoProbeRow D (sourceAxis ζ color 0)).clock j a).toNNReal)
        (EuclideanSpace.single i 1) = 0 := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [rowGaussianDiagonal_apply,hi]
      · have hjp : j ≠ probeSite D color := by simpa only [hi] using hji
        simp [rowGaussianDiagonal_apply,hji,hjp]
    rw [hDiag,map_zero]
  have hP0 : i ≠ probeSite D color →
      sourceProbeFieldDirectionV4 D color (EuclideanSpace.single i 1) = 0 := by
    intro hi
    simp only [sourceProbeFieldDirectionV4,ContinuousLinearMap.comp_apply]
    have hDiag : rowGaussianDiagonal (fun j : Fin ((D.N-1)+2) => if j = probeSite D color then 1 else 0)
        (EuclideanSpace.single i 1) = 0 := by
      ext j
      by_cases hji : j = i <;> simp [rowGaussianDiagonal_apply, hji, hi]
    rw [hDiag,map_zero]
  by_cases hi : i = probeSite D color
  · simp [hF0 hi]
  · simp [hP0 hi]

end SKUpper.Marked
