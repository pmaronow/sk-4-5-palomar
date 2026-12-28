module
public import UShortPhysicalTriangle

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem rank_column_integral (D : Trial) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1))
    {η : Measure Level} (hη : η ≤ freeMeasure D) {f : Level → ℝ} (hf : Measurable f)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ y in S,f (freeQuantile D y) ∂η.map (fullFreeRank D)) =
      ∫ q in (fullFreeRank D) ⁻¹' S,f q ∂η := by
  let R := fullFreeRank D
  let Q := freeQuantile D
  have hR : Measurable R := fullFreeRank_measurable D
  have hQ : Measurable Q := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  have hInv := (freeQuantile_fullFreeRank_ae D hzero hcont).filter_mono (ae_mono hη)
  change (∫ y in S,(f∘Q) y ∂η.map R) = ∫ q in R ⁻¹' S,f q ∂η
  rw [setIntegral_map hS (hf.comp hQ).aestronglyMeasurable hR.aemeasurable]
  apply integral_congr_ae
  filter_upwards [hInv.filter_mono (ae_mono Measure.restrict_le_self)] with q hq
  exact congrArg f hq

theorem physical_triangle_section (D : Trial) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1))
    {η : Measure Level} (hη : η ≤ freeMeasure D) {f : Level → ℝ} (hf : Measurable f) (t x : Level) :
    (∫ q in Ioo t x,f q ∂η) =
      ∫ y in Ico (fullFreeRank D t) (fullFreeRank D x),
        f (freeQuantile D y) ∂η.map (fullFreeRank D) := by
  rw [rank_column_integral D hzero hcont hη hf measurableSet_Ico]
  apply setIntegral_congr_set
  filter_upwards [fullFreeRank_avoids D hzero hcont hη (fullFreeRank D t),
    fullFreeRank_avoids D hzero hcont hη (fullFreeRank D x)] with p hT hX
  change (t < p ∧ p < x) = (fullFreeRank D t ≤ fullFreeRank D p ∧ fullFreeRank D p < fullFreeRank D x)
  apply propext
  have hMo := fullFreeRank_mono D
  exact ⟨fun hp => ⟨hMo hp.1.le,(hMo hp.2.le).lt_of_ne hX⟩,
    fun hp => ⟨lt_of_not_ge fun hb => hT ((hMo hb).antisymm hp.1),
      lt_of_not_ge fun hb => (hMo hb).not_gt hp.2⟩⟩

theorem physical_triangle_L1_rank {T : Type*} [MeasurableSpace T] (D : Trial)
    (hzero : cdf D 0 = D.s) (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1))
    (χ : Measure T) (η : Measure Level) (hη : η ≤ freeMeasure D)
    (t x : T → Level) {f : T×Level → ℝ} (hf : Measurable f) :
    (∫ z,|∫ q in Ioo (t z) (x z),f (z,q) ∂η| ∂χ) =
      ∫ z,|∫ y in Ico (fullFreeRank D (t z)) (fullFreeRank D (x z)),
        f (z,freeQuantile D y) ∂η.map (fullFreeRank D)| ∂χ :=
  integral_congr_ae (.of_forall fun z => congrArg abs
    (physical_triangle_section D hzero hcont hη (hf.comp (measurable_const.prodMk measurable_id)) (t z) (x z)))

end
end SKSharp.UpperFlank
