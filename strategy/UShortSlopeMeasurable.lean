module
public import UShortSlopeDifference

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.Scalar

theorem movingKernelSlope_joint (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    Measurable (fun p : ℝ×ℝ => movingKernelSlope β μ p.1 p.2) := by
  unfold movingKernelSlope
  exact (continuous_covarianceKernelStartSlope β hβ μ).measurable.ite
    (measurableSet_le measurable_fst measurable_snd)
    ((continuous_covarianceKernelEndSlope β hβ μ).measurable.comp
      (measurable_snd.prodMk measurable_fst))

theorem trialSlopeRemainder_joint {T : Type} [MeasurableSpace T] (D : Trial)
    (clock : VarianceClockGeometry D) (k : ℝ) {t x : T → Level}
    (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun p : T×Level => (Ioi (t p.1)).indicator (trialSlopeRemainder D k (t p.1) (x p.1)) p.2) := by
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let φ := varianceMap D
  let a (p : T×Level) : ℝ := φ (t p.1)
  let b (p : T×Level) : ℝ := φ (x p.1)
  let q (p : T×Level) : ℝ := φ p.2
  have hβ := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  have hφ := (continuous_subtype_val.comp (varianceMap_continuous clock)).measurable
  have ha : Measurable a := hφ.comp (ht.comp measurable_fst)
  have hb : Measurable b := hφ.comp (hx.comp measurable_fst)
  have hq : Measurable q := hφ.comp measurable_snd
  have hK := movingKernelSlope_joint β hβ μ
  let S := {p : T×Level | a p ≤ q p ∧ q p < b p}
  have hS : MeasurableSet S := (measurableSet_le ha hq).inter (measurableSet_lt hq hb)
  let E (p : T×Level) := k*(movingKernelSlope β μ (b p) (q p)-movingKernelSlope β μ (a p) (q p) +
    S.indicator (fun p => movingKernelStep β μ (q p)) p)
  have hEm : Measurable E := (((hK.comp (hb.prodMk hq)).sub (hK.comp (ha.prodMk hq))).add
    (((continuous_movingKernelStep β hβ μ).measurable.comp hq).indicator hS)).const_mul _
  let H := {p : T×Level | t p.1 < p.2}
  have hH : MeasurableSet H := measurableSet_lt (ht.comp measurable_fst) measurable_snd
  have he : (fun p : T×Level => (Ioi (t p.1)).indicator (trialSlopeRemainder D k (t p.1) (x p.1)) p.2) =
      H.indicator E := by
    funext p
    have hI : q p ∈ Ico (a p) (b p) ↔ p∈S := Iff.rfl
    by_cases hp : p∈H
    · rw [indicator_of_mem hp,indicator_of_mem (show p.2∈Ioi (t p.1) from hp)]
      change k*(movingKernelSlope β μ (b p) (q p)-movingKernelSlope β μ (a p) (q p)+
        (Ico (a p) (b p)).indicator (movingKernelStep β μ) (q p)) = E p
      unfold E
      by_cases he' : p∈S
      · simp only [indicator_of_mem he',indicator_of_mem (hI.mpr he')]
      · simp only [indicator_of_notMem he',indicator_of_notMem (fun hz => he' (hI.mp hz))]
    · rw [indicator_of_notMem hp,indicator_of_notMem (show p.2∉Ioi (t p.1) from hp)]
  rw [he]
  exact hEm.indicator hH

theorem moving_triangle_integral_measurable {T : Type} [MeasurableSpace T]
    (η : Measure Level) [IsFiniteMeasure η] {t x : T → Level} (ht : Measurable t) (hx : Measurable x)
    {G : T×Level → ℝ} (hG : Measurable G) :
    Measurable (fun z => ∫ q in Ioo (t z) (x z),G (z,q) ∂η) := by
  let S := {p : T×Level | t p.1 < p.2 ∧ p.2 < x p.1}
  have ht' : Measurable (fun p : T×Level => (t p.1:ℝ)) :=
    measurable_subtype_coe.comp (ht.comp measurable_fst)
  have hx' : Measurable (fun p : T×Level => (x p.1:ℝ)) :=
    measurable_subtype_coe.comp (hx.comp measurable_fst)
  have hq' : Measurable (fun p : T×Level => (p.2:ℝ)) := measurable_subtype_coe.comp measurable_snd
  have hS : MeasurableSet S := (measurableSet_lt ht' hq').inter (measurableSet_lt hq' hx')
  have hRead (z : T) : (∫ q in Ioo (t z) (x z),G (z,q) ∂η) = ∫ q,S.indicator G (z,q) ∂η := by
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact .of_forall fun q => by
      have he : q∈Ioo (t z) (x z) ↔ (z,q)∈S := Iff.rfl
      by_cases hq : q∈Ioo (t z) (x z)
      · simp only [indicator_of_mem hq,indicator_of_mem (he.mp hq)]
      · simp only [indicator_of_notMem hq,indicator_of_notMem (fun hp => hq (he.mpr hp))]
  simp_rw [hRead]
  exact (hG.indicator hS).stronglyMeasurable.integral_prod_right'.measurable

end
end SKSharp.UpperFlank
