module
public import UShortTriangle
public import QuantitativeFollowup.SupportingPrintedFreeQuantile

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

def fullFreeRank (D : Trial) (q : Level) : ℝ := cdf D q-D.s

theorem fullFreeRank_measurable (D : Trial) : Measurable (fullFreeRank D) :=
  ((Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe).sub_const _

theorem fullFreeRank_mono (D : Trial) : Monotone (fullFreeRank D) :=
  fun _ _ h => sub_le_sub_right (Paper.parisiCDF_monotone D.profile.val h) _

theorem freeCDF_zero (D : Trial) (hAtom : freeMeasure D {(0:Level)} = 0) : cdf D 0 = D.s := by
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hMass := QuantitativeFollowup.parisiFreeMeasure_real_cdf D.profile.val D.s 0 hs D.profile.property
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  change (freeMeasure D).real {q : Level | (q:ℝ) ≤ 0} = cdf D 0-D.s at hMass
  have hSet : {q : Level | (q:ℝ) ≤ 0} = {(0:Level)} := by
    ext q
    exact ⟨fun h => mem_singleton_iff.mpr (Subtype.ext (le_antisymm h q.prop.1)),
      fun h => by
        obtain rfl := mem_singleton_iff.mp h
        change (0:ℝ) ≤ 0
        exact le_rfl⟩
  rw [hSet,measureReal_def,hAtom,ENNReal.toReal_zero] at hMass
  linarith only [hMass]

theorem freeCDF_quantile_inverse (D : Trial) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1)) {w : ℝ} (hw : w ∈ Ioo 0 (1-D.s)) :
    fullFreeRank D (freeQuantile D w) = w := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact D.floorRange.1.le
    · linarith [D.floorRange.2]
  have hlow : D.s + w ≤ SKUpper.cdf D (SKUpper.freeQuantile D w) := by
    simpa [SKUpper.cdf, SKUpper.freeQuantile] using
      QuantitativeFollowup.parisiFreeQuantile_printed_cumulative
        D.profile.val D.s hs hw
  let x : ℝ := SKUpper.freeQuantile D w
  have hx : x ∈ Icc (0 : ℝ) 1 := by
    exact (SKUpper.freeQuantile D w).property
  have hxpos : 0 < x := by
    by_contra h
    have hle : x ≤ 0 := le_of_not_gt h
    have heq : x = 0 := le_antisymm hle hx.1
    have heq' : (SKUpper.freeQuantile D w : ℝ) = 0 := by
      simpa [x] using heq
    have hzero' : D.s + w ≤ SKUpper.cdf D 0 := by
      simpa [heq'] using hlow
    rw [hzero] at hzero'
    linarith [hw.1]
  let S : Set ℝ := {q | q ∈ Icc (0 : ℝ) 1 ∧
    w ≤ (SKUpper.freeMeasure D).real {r : SKUpper.Level | (r : ℝ) ≤ q}}
  have hinf : x = sInf S := by
    dsimp [x, S]
    simpa [SKUpper.freeQuantile, SKUpper.freeMeasure] using
      QuantitativeFollowup.parisiFreeQuantile_printed_inf
        D.profile.val D.s w hs D.profile.property hw
  have hlower : BddBelow S := by
    refine ⟨0, ?_⟩
    intro q hq
    exact hq.1.1
  have hupper : SKUpper.cdf D x ≤ D.s + w := by
    by_contra hbad
    have hstrict : D.s + w < SKUpper.cdf D x := lt_of_not_ge hbad
    have heps : 0 < (SKUpper.cdf D x - (D.s + w)) / 2 := by linarith
    have hcontx : ContinuousWithinAt (SKUpper.cdf D) (Icc (0 : ℝ) 1) x :=
      hcont x hx
    obtain ⟨δ, hδ, hclose⟩ :=
      (Metric.continuousWithinAt_iff.mp hcontx) _ heps
    let t : ℝ := min (δ / 2) (x / 2)
    let q : ℝ := x - t
    have htpos : 0 < t := by
      dsimp [t]
      exact lt_min (half_pos hδ) (half_pos hxpos)
    have htdelta : t < δ := by
      dsimp [t]
      have hδ2 : δ / 2 < δ := by linarith
      exact (min_le_left _ _).trans_lt hδ2
    have hqmem : q ∈ Icc (0 : ℝ) 1 := by
      constructor
      · dsimp [q]
        have := min_le_right (δ / 2) (x / 2)
        linarith
      · dsimp [q]
        linarith [hx.2]
    have hq_lt : q < x := by dsimp [q]; linarith
    have hdist : dist q x < δ := by
      rw [Real.dist_eq]
      dsimp [q]
      rw [abs_of_nonpos (by linarith : x - t - x ≤ 0)]
      linarith
    have hnear := hclose hqmem hdist
    have hcdfq : D.s + w < SKUpper.cdf D q := by
      have hnear' : |SKUpper.cdf D q - SKUpper.cdf D x| <
          (SKUpper.cdf D x - (D.s + w)) / 2 := by
        simpa [Real.dist_eq, abs_sub_comm] using hnear
      linarith [abs_lt.mp hnear']
    have hmass := QuantitativeFollowup.parisiFreeMeasure_real_cdf
      D.profile.val D.s q hs D.profile.property hqmem
    have hqS : q ∈ S := by
      refine ⟨hqmem, ?_⟩
      have hmass' : (SKUpper.freeMeasure D).real
          {r : SKUpper.Level | (r : ℝ) ≤ q} = SKUpper.cdf D q - D.s := by
        simpa [SKUpper.freeMeasure, SKUpper.cdf] using hmass
      rw [hmass']
      linarith
    have hxle : x ≤ q := by
      rw [hinf]
      exact csInf_le hlower hqS
    linarith
  have hfinal : SKUpper.cdf D x - D.s = w := by
    have hlow' : D.s + w ≤ SKUpper.cdf D x := hlow
    linarith
  exact hfinal

theorem freeQuantile_push (D : Trial) : (freeRanks D.s).map (freeQuantile D) = freeMeasure D := by
  rw [freeRanks,restrict_Ioo_eq_restrict_Ioc]
  exact QuantitativeFollowup.parisiFreeQuantile_map _ _

theorem fullFreeRank_push (D : Trial) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1)) :
    (freeMeasure D).map (fullFreeRank D) = freeRanks D.s := by
  have hQ : Measurable (freeQuantile D) := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  rw [← freeQuantile_push D,Measure.map_map (fullFreeRank_measurable D) hQ]
  have he : fullFreeRank D ∘ freeQuantile D =ᵐ[freeRanks D.s] id := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with w hw
    exact freeCDF_quantile_inverse D hzero hcont hw
  rw [Measure.map_congr he,Measure.map_id]

theorem fullFreeRank_submeasure (D : Trial) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1)) {η : Measure Level} (hη : η ≤ freeMeasure D) :
    η.map (fullFreeRank D) ≤ volume := by
  calc
    _ ≤ (freeMeasure D).map (fullFreeRank D) := Measure.map_mono hη (fullFreeRank_measurable D)
    _ = freeRanks D.s := fullFreeRank_push D hzero hcont
    _ ≤ _ := Measure.restrict_le_self

theorem freeQuantile_fullFreeRank_ae (D : Trial) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1)) :
    ∀ᵐ q ∂freeMeasure D, freeQuantile D (fullFreeRank D q) = q := by
  have hF := fullFreeRank_measurable D
  have hQ : Measurable (freeQuantile D) := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  rw [← freeQuantile_push D]
  apply (ae_map_iff hQ.aemeasurable (measurableSet_eq_fun (hQ.comp hF) measurable_id)).mpr
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with w hw
  change freeQuantile D (fullFreeRank D (freeQuantile D w)) = freeQuantile D w
  rw [freeCDF_quantile_inverse D hzero hcont hw]

theorem fullFreeRank_avoids (D : Trial) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1)) {η : Measure Level} (hη : η ≤ freeMeasure D) (z : ℝ) :
    ∀ᵐ q ∂η, fullFreeRank D q ≠ z := by
  have h := fullFreeRank_submeasure D hzero hcont hη {z}
  rw [Measure.map_apply (fullFreeRank_measurable D) (measurableSet_singleton z),measure_singleton] at h
  rw [ae_iff]
  simpa only [not_not,le_zero_iff,preimage,mem_singleton_iff] using h

end
end SKSharp.UpperFlank
