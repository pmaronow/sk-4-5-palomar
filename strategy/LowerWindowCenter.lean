module
public import LowerWindowScore
public import LowerMeanSquareMoments
public import ShortThermalPath

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1400000

theorem completedIntegral (D : Trial) {f : Sample D → ℝ} (hf : Measurable f) :
    (∫ ω : Point D, f (show Sample D from ω) ∂law D) = ∫ ω, f ω ∂physicalLaw D := Thermal.integralCompletion (physicalLaw D) hf

theorem windowSelf_center (D : Trial) {a h : ℝ} (hh : 0 < h)
    (hm : 0 < LowerDensity.tentMass (freeMeasure D) a h) :
    let κ := LowerDensity.tentWeight (freeMeasure D) a h
    let π := LowerDensity.windowLaw (freeMeasure D) a h
    let S := fun ω : Sample D => ∫ q, κ q*selfOverlap D q ω ∂freeMeasure D
    ∀ ω : Sample D, windowSelf D π ω = S ω - (∫ v, S v ∂physicalLaw D) := by
  let κ := LowerDensity.tentWeight (freeMeasure D) a h
  let π := LowerDensity.windowLaw (freeMeasure D) a h
  let S := fun ω : Sample D => ∫ q, κ q*selfOverlap D q ω ∂freeMeasure D
  let c := ∫ q, κ q*expectedSelfOverlap D q ∂freeMeasure D
  change ∀ ω, windowSelf D π ω = S ω - (∫ v, S v ∂physicalLaw D)
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hκ : Continuous κ := LowerDensity.tentWeight_cont _ _ _
  have hFree : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hκb (q : Level) : ‖κ q‖ ≤ h/2/LowerDensity.tentMass (freeMeasure D) a h := by
    unfold κ LowerDensity.tentWeight
    rw [Real.norm_of_nonneg (div_nonneg (LowerDensity.tent_nonneg _ _ _) hm.le)]
    exact div_le_div_of_nonneg_right (LowerDensity.tent_le hh.le q) hm.le
  have hκ0 : 0 ≤ h/2/LowerDensity.tentMass (freeMeasure D) a h := by positivity
  have hl (q : Level) (ω : Sample D) : selfOverlap D q ω ∈ Icc (0:ℝ) 1 :=
    vectorSelfOverlap_bounds D.positiveSize _ _ _ _ _ _
  have hg (q : Level) : expectedSelfOverlap D q ∈ Icc (0:ℝ) 1 :=
    vectorMeanOverlap_nonneg_le_one _ _ _ _ _ q
  have hc : Measurable (fun z : Level × Sample D => (z.1,z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hS : Measurable (fun z : Level × Sample D => selfOverlap D z.1 z.2) := by
    have hf := (LowerMeanSquare.measurable_measureScore (n:=D.N) D.profile.val D.β (oldTime D)
      (oldTimeBound D)).comp hc
    simpa only [Function.comp_def,selfOverlap,vectorSelfOverlap,LowerMeanSquare.measureScore] using hf
  have hH : Measurable (fun z : Level × Sample D => κ z.1*selfOverlap D z.1 z.2) :=
    (hκ.measurable.comp measurable_fst).mul hS
  have hI : Integrable (fun z : Level × Sample D => κ z.1*selfOverlap D z.1 z.2)
      ((freeMeasure D).prod (physicalLaw D)) := by
    refine Integrable.of_bound hH.aestronglyMeasurable (h/2/LowerDensity.tentMass (freeMeasure D) a h) (.of_forall fun z => ?_)
    rw [norm_mul,Real.norm_of_nonneg (hl z.1 z.2).1]
    exact (mul_le_mul (hκb _) (hl z.1 z.2).2 (hl z.1 z.2).1 hκ0).trans_eq (mul_one _)
  have he : (∫ v, S v ∂physicalLaw D) = c := by
    change (∫ v, ∫ q, κ q*selfOverlap D q v ∂freeMeasure D ∂physicalLaw D) = c
    rw [← integral_integral_swap hI]
    unfold c
    apply integral_congr_ae
    exact .of_forall fun q => by
      change (∫ v, κ q*selfOverlap D q v ∂physicalLaw D) = κ q*expectedSelfOverlap D q
      rw [integral_const_mul]
      congr 1
      exact integral_vectorSelfOverlap_eq_mean D.positiveSize _ _ _ _ _ _
  intro ω
  rw [he]
  unfold windowSelf π
  rw [LowerDensity.windowLaw_integral]
  change (∫ q, κ q*(selfOverlap D q ω-expectedSelfOverlap D q) ∂freeMeasure D) = _
  simp_rw [mul_sub]
  have hgs : Measurable (expectedSelfOverlap D) := (continuous_vectorMeanOverlap _ _ _ _ _).measurable
  have hgsI : Integrable (fun q => κ q*expectedSelfOverlap D q) (freeMeasure D) := by
    refine Integrable.of_bound (hκ.measurable.mul hgs).aestronglyMeasurable (h/2/LowerDensity.tentMass (freeMeasure D) a h) (.of_forall fun q => ?_)
    rw [norm_mul,Real.norm_of_nonneg (hg q).1]
    exact (mul_le_mul (hκb q) (hg q).2 (hg q).1 hκ0).trans_eq (mul_one _)
  have hSi : Integrable (fun q => κ q*selfOverlap D q ω) (freeMeasure D) := by
    refine Integrable.of_bound (hH.comp (measurable_id.prodMk (measurable_const (a:=ω)))).aestronglyMeasurable (h/2/LowerDensity.tentMass (freeMeasure D) a h)
      (.of_forall fun q => ?_)
    change ‖κ q*selfOverlap D q ω‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (hl q ω).1]
    exact (mul_le_mul (hκb q) (hl q ω).2 (hl q ω).1 hκ0).trans_eq (mul_one _)
  rw [integral_sub hSi hgsI]

end
end SKSharp.Path
