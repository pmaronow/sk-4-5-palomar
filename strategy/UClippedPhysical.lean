module
public import UClippedLayers
public import LowBands
import all SKUpper.W.K_5_4a_dfbadf24f21f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory FourPapersCommon QuantitativeFollowup
  QuantitativePaper SKUpper
open scoped ENNReal BigOperators

namespace SKSharp
noncomputable section

open private rvV rvV_bounds rvFiniteOf rvRankSlice_eq rvQuantile_measurable rvDiam_nonneg
  rvBinsBound rv_min_add_le from SKUpper.W.K_5_4a_dfbadf24f21f.Main

def clippedPhysicalVarianceAt (D : Trial) (T : ℝ) (q : Level) : ℝ :=
  ∫ z, min (centeredSelf D q z^2) T ∂physicalLaw D

theorem actualCenteredSelf_joint (D : Trial) :
    Measurable (fun z : Level × Sample D => centeredSelf D z.1 z.2) := by
  have hcenter : Measurable (fun z : Level × Sample D => selfOverlap D z.1 z.2 - (z.1:ℝ)) :=
    measurable_uncurry_vectorCenteredSelfOverlap (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D)
  have hq : Measurable (fun z : Level × Sample D => (z.1:ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hself : Measurable (fun z : Level × Sample D => selfOverlap D z.1 z.2) := by
    simpa only [sub_add_cancel] using hcenter.fun_add hq
  have hmean : Measurable (expectedSelfOverlap D) :=
    (continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).measurable
  exact hself.sub (hmean.comp measurable_fst)

theorem actualCenteredSelf_abs_le (D : Trial) (q : Level) (z : Sample D) :
    |centeredSelf D q z| ≤ 1 := by
  have hA := vectorSelfOverlap_bounds (n := D.N) D.positiveSize D.profile.val D.β
    (oldTime D) (oldTimeBound D) q z
  have hB := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  unfold centeredSelf selfOverlap expectedSelfOverlap
  rw [abs_le]
  exact ⟨by linarith only [hA.1,hB.2],by linarith only [hA.2,hB.1]⟩

theorem clippedPhysicalVariance_measurable (D : Trial) (T : ℝ) :
    Measurable (clippedPhysicalVarianceAt D T) := by
  unfold clippedPhysicalVarianceAt
  have hm : Measurable (fun p : Level × Sample D => min (centeredSelf D p.1 p.2^2) T) :=
    ((actualCenteredSelf_joint D).pow_const 2).min measurable_const
  exact hm.stronglyMeasurable.integral_prod_right.measurable

private theorem clippedPhysicalVariance_bounds (D : Trial) (T : ℝ) (hT : 0 ≤ T) (q : Level) :
    0 ≤ clippedPhysicalVarianceAt D T q ∧ clippedPhysicalVarianceAt D T q ≤ T ∧
       clippedPhysicalVarianceAt D T q ≤ rvV D q := by
  have hs : Measurable (fun z => centeredSelf D q z^2) :=
    ((actualCenteredSelf_joint D).comp (measurable_const.prodMk measurable_id)).pow_const 2
  have hi : Integrable (fun z => centeredSelf D q z^2) (physicalLaw D) := by
    apply Integrable.of_bound hs.aestronglyMeasurable 1
    exact .of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := actualCenteredSelf_abs_le D q z
      nlinarith only [abs_le.mp h,h,sq_abs (centeredSelf D q z)]
  have hc : Integrable (fun z => min (centeredSelf D q z^2) T) (physicalLaw D) :=
    hi.mono' ((hs.min measurable_const).aestronglyMeasurable) (.of_forall fun z => by
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) hT)]
      exact min_le_left ..)
  refine ⟨integral_nonneg fun z => le_min (sq_nonneg _) hT, ?_, integral_mono hc hi (fun _ => min_le_left ..)⟩
  exact (integral_mono hc (integrable_const T) (fun _ => min_le_right ..)).trans_eq (by simp)

theorem actualRestrictedWindows : RestrictedWindowsStatement := by
  have rank := restrictedRank_of_deps quantileBorelAndPushforward_of_deps rankSliceProbability_of_deps
  have ranks := SKUpper.W.K_II_6_ranks_57104d6a85be.main rank
    SKPortable.W.K_rank_window_law_20897b69327e.main
    SKPortable.W.K_rank_ordered_window_support_e3eb7074bd85.main rank
  have hmean := spinMomentsBracketsMeanEvolution_of_base
  have matrix := native.spin.2.1
  have trace := supportTrace_of_deps native.spin
    (SKUpper.W.K_II_4_slope_206324a1540e.main hmean) (SKUpper.W.K_II_4_trace_8eac066918e0.main matrix)
  have weighted := weightedPlantedVarianceContinuumWeightedEnergy_of_deps native.spin trace
    plantedLimitNative scoreUnits_of_native
  have density := SKUpper.W.K_II_6_density_578e58c936d7.main
  have energy := SKUpper.W.K_II_6_energy_d65aaef2c21e.main weighted density weighted density
  have compare := fixedOrderedWindowComparisons_of_orderedWindowIdentity
    (orderedWindowIdentityCompleteV2_of_spinMomentsBrackets native.spin)
  exact restrictedWindows_of_deps ranks density energy compare

set_option maxHeartbeats 850000

theorem clippedPhysicalVariance_price (D : Trial) (hTrial : MomentTrial D) (j : ℕ)
    (η : Measure Level) (hη : η ≤ (freeMeasure D).restrict (cdfBand D j))
    {T : ℝ} (hT : 0 ≤ T) :
    let M := clockMass D.N D.β D.ρ * bandValue D.s j
    let m := η.real univ
    let L := restrictedMeanDiameter D η
    (∫ q, clippedPhysicalVarianceAt D T q ∂η) ≤
      (1024/M)*Real.log (1+m*T*M/512) + 512*(L/M)^(2/3:ℝ)*m^(1/3:ℝ) := by
  let M := clockMass D.N D.β D.ρ * bandValue D.s j
  let m := η.real univ
  let L := restrictedMeanDiameter D η
  let : IsFiniteMeasure η := ⟨lt_of_le_of_lt (rvFiniteOf D j η hη) ENNReal.ofReal_lt_top⟩
  have hN : 0 < D.N := D.positiveSize
  have hClock : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    exact mul_pos (Nat.cast_pos.mpr hN) (mul_pos (sq_pos_of_ne_zero D.positiveBeta.ne') hTrial.2.2.1)
  have hM : 0 < M := mul_pos hClock (Geometry.bandValue_pos D j)
  by_cases hm : 0 < m
  swap
  · have he : η = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      exact (measureReal_eq_zero_iff (measure_ne_top η _)).mp
        (le_antisymm (not_lt.mp hm) measureReal_nonneg)
    simp [he]
  have hL := rvDiam_nonneg D η hm
  obtain ⟨_,hMon,_,g,hg,hEq,_⟩ := spinMomentsBracketsMeanEvolution_of_base D hTrial.1 hTrial.2.2.1
  have hMeas : Measurable (expectedSelfOverlap D) := by
    rw [show expectedSelfOverlap D = fun x : Level => g (x:ℝ) from funext fun x => (hEq x).symm]
    exact hg.continuous.measurable.comp measurable_subtype_coe
  let P := volume.restrict (Ioo (0:ℝ) m)
  let Q := restrictedQuantile η
  let f := clippedPhysicalVarianceAt D T ∘ Q
  have hQ : Measurable Q := rvQuantile_measurable η
  have hPush : P.map Q = η := rvRankSlice_eq η
  have hf : Measurable f := (clippedPhysicalVariance_measurable D T).comp hQ
  have hBnd (w : ℝ) := clippedPhysicalVariance_bounds D T hT (Q w)
  have hInt : Integrable f P := by
    apply Integrable.of_bound hf.aestronglyMeasurable T
    exact .of_forall fun w => by
      change ‖clippedPhysicalVarianceAt D T (Q w)‖ ≤ T
      rw [Real.norm_of_nonneg (hBnd w).1]
      exact (hBnd w).2.1
  have hPmass : P.real univ = m := by
    dsimp [P]
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hm.le]
  have hSuper (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) :
      P.real {w | t < f w} ≤ min m (512/M/t)+min m (1024*(L/M)*t^(-(3/2:ℝ))) := by
    have hraw := rvBinsBound D hTrial actualRestrictedWindows hMon hMeas j η hη M hM rfl
      m rfl hm hL t ht.1
    have hraw' : P.real {w | t < rvV D (Q w)} ≤
        512/M/t+1024*(L/M)*t^(-(3/2:ℝ)) := by
      convert hraw using 1
      ring
    have hle : P.real {w | t < f w} ≤ P.real {w | t < rvV D (Q w)} :=
      measureReal_mono fun w hw => by
        change t < f w at hw
        exact hw.trans_le (hBnd w).2.2
    have hTop : P.real {w | t < f w} ≤ m := hPmass ▸ measureReal_mono (subset_univ _)
    exact (le_min hTop (hle.trans hraw')).trans
      (rv_min_add_le _ _ _ hm.le
        (div_nonneg (div_nonneg (by norm_num) hM.le) ht.1.le)
        (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hL hM.le))
          (Real.rpow_nonneg ht.1.le _)))
  have hPay := clippedLayerBound P f hm hM hL hT hInt
    (.of_forall fun w => (hBnd w).1) (.of_forall fun w => (hBnd w).2.1) hSuper
  have hEqInt : (∫ q, clippedPhysicalVarianceAt D T q ∂η) = (∫ w, f w ∂P) := by
    conv_lhs => rw [← hPush]
    exact integral_map hQ.aemeasurable (clippedPhysicalVariance_measurable D T).aestronglyMeasurable
  dsimp only
  rw [hEqInt]
  exact hPay

end
end SKSharp
