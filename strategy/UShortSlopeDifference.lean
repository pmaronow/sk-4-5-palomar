module
public import UShortSmoothPlanted

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.Scalar

def trialSlopeRemainder (D : Trial) (k : ℝ) (t x q : Level) :=
  k*movingKernelRemainder (Real.sqrt (scalarSpeed D)) (imageProfile D) (varianceMap D t)
    (varianceMap D x) (varianceMap D q)

def trialSlopeDelta (D : Trial) (k : ℝ) (t x q : Level) :=
  k*(movingKernelSlope (Real.sqrt (scalarSpeed D)) (imageProfile D) (varianceMap D x) (varianceMap D q)-
    movingKernelSlope (Real.sqrt (scalarSpeed D)) (imageProfile D) (varianceMap D t) (varianceMap D q))

theorem trialSlopeRemainder_measurable (D : Trial) (clock : VarianceClockGeometry D)
    (k : ℝ) (t x : Level) : Measurable (trialSlopeRemainder D k t x) := by
  have hβ := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  have hφ := (continuous_subtype_val.comp (varianceMap_continuous clock)).measurable
  exact ((measurable_movingKernelRemainder _ hβ (imageProfile D) _ _).comp hφ).const_mul k

theorem slope_remainder_indicator_measurable (D : Trial) (clock : VarianceClockGeometry D)
    (k : ℝ) (t x : Level) : Measurable ((Ioi t).indicator (trialSlopeRemainder D k t x)) :=
  (trialSlopeRemainder_measurable D clock k t x).indicator measurableSet_Ioi

theorem drop_test_column_weight {T : Type} (D : Trial) (F : T → Sample D → ℝ)
    (w : Level → ℝ) (z : T) (q : Level) :
    cutCovKernel (physicalLaw D) F (fun y p => w y*rawPlanted D y p) (z,q) =
      w q*cutCovKernel (physicalLaw D) F (rawPlanted D) (z,q) := by
  rw [cutCovKernel,cutCovKernel,← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun p => by ring

theorem trialSlope_split_centered {T : Type} [MeasurableSpace T]
    (D : Trial) (clock : VarianceClockGeometry D) (k : ℝ)
    (η : Measure Level) [IsFiniteMeasure η]
    {F : T → Sample D → ℝ} (hF : Measurable (Function.uncurry F))
    {U : ℝ} (hU : 0 ≤ U) (hF' : ∀ z p, |F z p| ≤ U)
    {C : ℝ} {w : Level → ℝ}
    (hRead : ∀ q, C*w q = trialKernelJumpWeight D k q)
    (z : T) {t x : Level} (htx : t ≤ x) :
    let G := cutCovKernel (physicalLaw D) (centeredListTest (physicalLaw D) F) (rawPlanted D)
    (∫ q in Ioi t,trialSlopeDelta D k t x q*G (z,q) ∂η) =
      (∫ q,(Ioi t).indicator (trialSlopeRemainder D k t x) q*G (z,q) ∂η)-
        C*(∫ q in Ioo t x,cutCovKernel (physicalLaw D) (centeredListTest (physicalLaw D) F)
          (fun y p => w y*rawPlanted D y p) (z,q) ∂η) := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := QuantitativePaper.vectorMeasureSpinPathLaw_probability ..
  intro G
  have hFm := centeredListTest_joint P hF
  have hFb := centeredListTest_bound P hF'
  have hGm : Measurable (fun q => G (z,q)) :=
    (cutCovKernel_measurable P hFm (rawPlanted_joint D)).comp
      (measurable_const.prodMk measurable_id)
  have hb (q : Level) : ‖G (z,q)‖ ≤ (2*U)*4*P.real univ := by
    rw [Real.norm_eq_abs]
    exact cutCovKernel_bound P (mul_nonneg (by norm_num) hU) hFb (rawPlanted_bound D) (z,q)
  have hGi := Integrable.of_bound (μ:=η) hGm.aestronglyMeasurable _ (.of_forall hb)
  unfold trialSlopeDelta
  rw [trialKernelSlope_triangle_split D clock k t x htx η (fun q => G (z,q)) hGi]
  have he (q : Level) :
      (Ioi t).indicator (trialSlopeRemainder D k t x) q*G (z,q) =
        (Ioi t).indicator (fun y => trialSlopeRemainder D k t x y*G (z,y)) q := by
    by_cases hq : q∈Ioi t
    · simp only [indicator_of_mem hq]
    · simp only [indicator_of_notMem hq,zero_mul]
  have hTerm : (∫ q, (Ioi t).indicator (trialSlopeRemainder D k t x) q*G (z,q) ∂η) =
      ∫ q in Ioi t,trialSlopeRemainder D k t x q*G (z,q) ∂η := by
    simp_rw [he]
    exact integral_indicator measurableSet_Ioi
  rw [hTerm,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun q => by
    change trialKernelJumpWeight D k q*G (z,q) =
      C*cutCovKernel (physicalLaw D) (centeredListTest (physicalLaw D) F)
        (fun y p => w y*rawPlanted D y p) (z,q)
    rw [drop_test_column_weight,← hRead]
    change (C*w q)*G (z,q) = C*(w q*G (z,q))
    ring

end
end SKSharp.UpperFlank
