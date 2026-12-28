module
public import SKUpper.Statements.III.ReceiveProjectionEstimatesV3
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Statements.I.PenalizedSlope
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Route.MixedExteriorScheduledPrice
public import SKUpper.Assemblies.III.SingleForkMixedPriceV4
public import SKUpper.Route.MixedRankPhysical
public import SKUpper.Assemblies.VI.ReservedSelectedIntactStemV1
public import SKUpper.Route.BothFreshDemo

import all SKUpper.Assemblies.III.SingleForkMixedPartsV4
import all SKUpper.Assemblies.III.OriginalThermalSquaresV6
import all SKUpper.Native.PhysicalSummandForkMarginals
import all SKUpper.Route.MixedExteriorRows
import all SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
import all SKUpper.Assemblies.VI.ReservedSelectedIntactStemV1
import SKUpper.Assemblies.II.SpinMeanEvolution
import SKUpper.Marked.ComparisonJetMass
import SKUpper.Marked.EndpointCompatibility
import SKUpper.MarkedAdapters.FixedObservedPruningV3
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import QuantitativeFollowup.VectorKernelScoreCentering
import QuantitativePaper.VectorMeasureCovarianceTrace

import all SKUpper.Assemblies.III.SingleForkRawParityV4

import SKUpper.Assemblies.VI.ReservedAddressRankIntegralV4

import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4

import SKUpper.Assemblies.VI.ReservedCanonicalConnectedTransportV9

import all SKUpper.Assemblies.VI.ReservedCanonicalMarkGeometryV11

import all SKUpper.Assemblies.VI.ReservedCanonicalMarkListsV11

import all SKUpper.Joint.ContractedMeets

import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

import SKUpper.Assemblies.VI.ReservedClassScalarScheduleV5

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy
  QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology BigOperators

namespace SKUpper

private theorem absIntegralMul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ x, f x * g x ∂P| ≤
      Real.sqrt (∫ x, (f x)^2 ∂P) * Real.sqrt (∫ x, (g x)^2 ∂P) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (htwo.symm ▸ hf) (htwo.symm ▸ hg)
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [abs_mul, Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using h

private def reciprocalRank (s w : ℝ) : ℝ := (s + max w 0)⁻¹

private theorem reciprocalRank_nonneg {s : ℝ} (hs : 0 < s) (w : ℝ) :
    0 ≤ reciprocalRank s w :=
  inv_nonneg.mpr (add_nonneg hs.le (le_max_right _ _))

private theorem reciprocalRank_integrable (D : Trial) :
    Integrable (reciprocalRank D.s) (freeRanks D.s) := by
  let _ := Marked.freeRanks_finite D
  refine (integrable_const D.s⁻¹).mono' (show Measurable (reciprocalRank D.s) from
    (measurable_const.add (measurable_id.max measurable_const)).inv).aestronglyMeasurable ?_
  exact .of_forall fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (reciprocalRank_nonneg D.floorRange.1 w)]
    exact inv_anti₀ D.floorRange.1 (le_add_of_nonneg_right (le_max_right _ _))

private theorem reciprocalRank_integral_le (D : Trial) (hs : (D.N : ℝ)⁻¹ ≤ D.s) :
    (∫ w, reciprocalRank D.s w ∂freeRanks D.s) ≤ logSize D.N := by
  have hs1 : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
  have he :
      (∫ w, reciprocalRank D.s w ∂freeRanks D.s) =
        ∫ w in (0 : ℝ)..(1 - D.s), (D.s + w)⁻¹ := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hs1), integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 (1 - D.s))
      measurableSet_Ioo] with w hw
    rw [reciprocalRank, max_eq_left hw.1.le]
  have hLog :
      (∫ w in (0 : ℝ)..(1 - D.s), (D.s + w)⁻¹) = Real.log D.s⁻¹ := by
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹), add_zero,
      show D.s + (1 - D.s) = 1 by ring,
      integral_inv_of_pos D.floorRange.1 zero_lt_one, one_div]
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hInv : D.s⁻¹ ≤ (D.N : ℝ) := (inv_anti₀ (inv_pos.mpr hN) hs).trans_eq (inv_inv _)
  rw [he, hLog]
  have h := Real.log_le_log (inv_pos.mpr D.floorRange.1) (hInv.trans
    (show (D.N : ℝ) ≤ 2 + D.N by linarith))
  unfold logSize
  linarith

private theorem reciprocalCDF_le_rank (D : Trial) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s)) :
    (cdf D (freeQuantile D w))⁻¹ ≤ reciprocalRank D.s w := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have h := parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hw
  rw [reciprocalRank, max_eq_left hw.1.le]
  exact inv_anti₀ (add_pos D.floorRange.1 hw.1) h

private theorem clockPositive (D : Trial) (hρ : 0 < D.ρ) : 0 < clockMass D.N D.β D.ρ :=
  mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)

private theorem hessianOnInterior (D : Trial) (hD : MomentTrial D) {q : Level}
    (hq : q ∈ freeSupport D) (hqi : q ∈ physicalInterior) :
    meanHessianSquare D q ≤ 4 / clockMass D.N D.β D.ρ := by
  obtain ⟨_, _, _, f, _, hf, hd⟩ := spinMomentsBracketsMeanEvolution_of_base D hD.1 hD.2.2.1
  have hc : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := hqi
  have h := norm_deriv_le_of_lip' (f := f) (x₀ := (q : ℝ)) (C := 4) (by norm_num) (by
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with x hx
    let p : Level := ⟨x, ⟨hx.1.le, hx.2.le⟩⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← show (p : ℝ) = x from rfl, hf p, hf q]
    exact hD.2.2.2 q hq p)
  rw [(hd q).deriv, Real.norm_eq_abs] at h
  have hmul : clockMass D.N D.β D.ρ * meanHessianSquare D q ≤ 4 :=
    (le_abs_self _).trans h
  exact (le_div_iff₀ (clockPositive D hD.2.2.1)).2 (by simpa only [mul_comm] using hmul)

private theorem nativeScoreVariance (D : Trial) (hρ : 0 < D.ρ)
    (f : Level → ℝ) (hf : Measurable f) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ q, |f q| ≤ A) :
    variance (vectorMeasureWeightedOverlapScore (n := D.N) D.profile.val D.s D.β
      (oldTime D) (oldTimeBound D) f) (physicalLaw D) ≤
      ∫ q, f q ^ 2 * (meanHessianSquare D q / cdf D q) ∂freeMeasure D := by
  let μ := D.profile.val
  let t := oldTime D
  let P := physicalLaw D
  let ν := freeMeasure D
  have ht : t < 1 := sub_lt_self _ hρ
  have hs : D.s ∈ Ioc (0 : ℝ) 1 := ⟨D.floorRange.1, D.floorRange.2.trans (by norm_num)⟩
  let W := vectorMeasureWeightedOverlapScore (n := D.N) μ D.s D.β t ht.le
  let E (q : Level) := (∫ x : VectorDisorderBrownianSample D.N,
    vectorMeasureHessianEnergy μ D.β t ht.le q x ∂vectorMeasureDisorderTilt μ D.β t D.s) / cdf D q
  let : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability μ D.β t D.s ht.le
  let : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  obtain ⟨g, hg, hgb, hlim⟩ := exists_continuous_bounded_ae_approximation ν f hf A hA hbound
  have hE (q) : 0 ≤ E q := div_nonneg
    (vectorMeasureHessianEnergyExpectation_nonneg_le μ D.β t D.s ht.le q).1
    (D.floorRange.1.le.trans (parisiCDF_floor_at_overlap μ D.s D.profile.property q))
  have hEm : Measurable E :=
    (continuous_vectorMeasureHessianEnergyExpectation μ D.β t D.s ht.le).measurable.div
      ((Paper.parisiCDF_monotone μ).measurable.comp measurable_subtype_coe)
  have hdom : Integrable (fun q => A ^ 2 * E q) ν :=
    integrable_score_energy_integrand μ D.s D.β t ht.le hs.1 D.profile.property
      (fun _ => A) measurable_const A hA (fun _ => (abs_of_nonneg hA).le)
  have he : Tendsto (fun i => ∫ q, (g i q)^2 * E q ∂ν) atTop
      (𝓝 (∫ q, f q ^ 2 * E q ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun q => A ^ 2 * E q)
    · exact fun i => (((hg i).measurable.pow_const 2).mul hEm).aestronglyMeasurable
    · exact hdom
    · intro i
      exact .of_forall fun q => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hE q))]
        exact mul_le_mul_of_nonneg_right ((sq_le_sq' (neg_le_of_abs_le (hgb i q))
          (le_of_abs_le (hgb i q)))) (hE q)
    · exact hlim.mono fun q hq => (hq.pow 2).mul tendsto_const_nhds
  have hv : Tendsto (fun i => variance (W (g i)) P) atTop (𝓝 (variance (W f) P)) :=
    tendsto_variance_weighted_score_of_bounded_kernel_ae μ D.s D.β t ht.le
      ⟨hs.1.le, hs.2⟩ (fun i => g i) f (fun i => (hg i).measurable) hf A hA hgb hbound hlim
  have hnat : (0 : ℝ) < D.N := Nat.cast_pos.mpr D.positiveSize
  have hprice : variance (W f) P ≤ (∫ q, f q ^ 2 * E q ∂ν) / (D.N : ℝ)^2 := by
    refine le_of_tendsto_of_tendsto hv (he.div_const _) (.of_forall fun i => ?_)
    exact vectorMeasureWeightedOverlapScore_variance_le_energy D.positiveSize μ D.s D.β t
      D.positiveBeta.ne' ht hs D.profile.property _ (hg i) A hA (hgb i)
  have htrace (q : Level) : E q / (D.N : ℝ)^2 = meanHessianSquare D q / cdf D q := by
    let H (x : VectorDisorderBrownianSample D.N) := vectorMeasureHessianEnergy μ D.β t ht.le q x
    have hh : (∫ x, H x ∂vectorMeasureDisorderTilt μ D.β t D.s) =
        ∫ x, (spinHessian D q x.1 * spinHessian D q x.1).trace ∂P := by
      rw [← integral_vectorMeasureSpinPathLaw_sample μ D.β t D.s ht.le H
        (measurable_vectorMeasureHessianEnergy μ D.β t ht.le q)]
      exact integral_congr_ae (.of_forall fun x =>
        (vectorMeasureHessianMatrix_trace_square μ D.β t ht.le q x.1).symm)
    dsimp only [E, meanHessianSquare]
    rw [← hh]
    ring
  convert hprice using 1
  rw [← integral_div]
  apply integral_congr_ae
  exact .of_forall fun q => by
    dsimp only
    rw [mul_div_assoc, htrace q]

private theorem nonordinary_moment_and_floor (slope : PenalizedSlopeSupportSlopeStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hn : tag ≠ .ordinary)
    (h : SectionFive D K tag) : MomentTrial D ∧ (D.N : ℝ)⁻¹ ≤ D.s := by
  rcases h with ⟨hβ, hN, ht⟩
  have hfloor (standing : Standing K D.N) (he : D.s = scheduledFloor D.N D.β) :
      (D.N : ℝ)⁻¹ ≤ D.s := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hb⟩ := standing
    rwa [he]
  cases tag with
  | ordinary => exact (hn rfl).elim
  | hard =>
      obtain ⟨hs, _, μ, he, _, hp⟩ := ht
      exact ⟨⟨hN, hβ, hp.1, (slope D _ hp).2⟩, hfloor hs he⟩
  | middle =>
      obtain ⟨hs, _, he, μ, _, hp⟩ := ht
      exact ⟨⟨hN, hβ, hp.1, (slope D _ hp).2⟩, hfloor hs he⟩

private theorem logSize_ge_one (D : Trial) : 1 ≤ logSize D.N := by
  unfold logSize
  linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N] :
    (1 : ℝ) ≤ 2 + D.N)]

private theorem cdf_pos (D : Trial) (q : Level) : 0 < cdf D q :=
  D.floorRange.1.trans_le (parisiCDF_floor_at_overlap _ _ D.profile.property q)

private theorem reciprocalCDF_integral (D : Trial) (hs : (D.N : ℝ)⁻¹ ≤ D.s) :
    Integrable (fun q : Level => (cdf D q)⁻¹) (freeMeasure D) ∧
      (∫ q, (cdf D q)⁻¹ ∂freeMeasure D) ≤ logSize D.N := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  have hm : Measurable (fun q : Level => (cdf D q)⁻¹) :=
    ((Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe).inv
  have hi : Integrable (fun q : Level => (cdf D q)⁻¹) (freeMeasure D) := by
    refine (integrable_const (D.s⁻¹)).mono' hm.aestronglyMeasurable (.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (cdf_pos D q).le)]
    exact inv_anti₀ D.floorRange.1 (parisiCDF_floor_at_overlap _ _ D.profile.property q)
  refine ⟨hi, ?_⟩
  have hMap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hQ : Measurable (freeQuantile D) := parisiFreeQuantile_measurable _ _
  rw [← hMap, integral_map hQ.aemeasurable hm.aestronglyMeasurable]
  refine (integral_mono_of_nonneg (.of_forall fun w => inv_nonneg.mpr (cdf_pos D _).le)
    (reciprocalRank_integrable D) ?_).trans (reciprocalRank_integral_le D hs)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 (1-D.s))
    measurableSet_Ioo] with w hw
  exact reciprocalCDF_le_rank D hw

private theorem interior_measurable : MeasurableSet physicalInterior :=
  measurable_subtype_coe (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))

private theorem sqrt_le_reciprocal (D : Trial) {B T : ℝ} (hB : 0 ≤ B) {q : Level}
    (h : T ≤ B / cdf D q ^ 2) :
    Real.sqrt T ≤ Real.sqrt B * (cdf D q)⁻¹ := by
  rw [← div_eq_mul_inv, ← Real.sqrt_sq (cdf_pos D q).le, ← Real.sqrt_div hB]
  exact Real.sqrt_le_sqrt h

private theorem physicalLaw_probability (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem centeredSelf_joint (D : Trial) :
    Measurable (Function.uncurry (centeredSelf D)) :=
  (measurable_uncurry_vectorSelfOverlap _ _ _ _).sub
    ((continuous_vectorMeanOverlap _ _ _ _ _).measurable.comp measurable_fst)

private theorem centeredSelf_bound (D : Trial) (q : Level) (x : Sample D) :
    |centeredSelf D q x| ≤ 1 := by
  have hx : selfOverlap D q x ∈ Icc (0 : ℝ) 1 :=
    vectorSelfOverlap_bounds D.positiveSize _ _ _ _ _ _
  have hm : expectedSelfOverlap D q ∈ Icc (0 : ℝ) 1 :=
    vectorMeanOverlap_nonneg_le_one (n := D.N) _ _ _ _ _ _
  unfold centeredSelf
  exact abs_le.mpr ⟨by linarith only [hx.1,hm.2], by linarith only [hx.2,hm.1]⟩

set_option maxHeartbeats 300000 in
private theorem score_integral_sq_bound (D : Trial) (hD : MomentTrial D)
    (hflo : (D.N : ℝ)⁻¹ ≤ D.s) (f : Level → ℝ)
    (hf : Measurable f) (hfb : ∀ q, |f q| ≤ 1)
    (hzero : ∀ q ∉ physicalInterior, f q = 0) :
    (∫ x, (∫ q, f q * (spinScore D q x - expectedSelfOverlap D q / 2) ∂freeMeasure D)^2
      ∂physicalLaw D) ≤ 4 * logSize D.N / clockMass D.N D.β D.ρ := by
  let μ := freeMeasure D
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := physicalLaw_probability D
  let _ : IsFiniteMeasure μ := parisiFreeMeasure_finite _ _
  let M := clockMass D.N D.β D.ρ
  have hM := clockPositive D hD.2.2.1
  let w := vectorMeasureWeightedOverlapScore (n := D.N) D.profile.val D.s D.β
    (oldTime D) (oldTimeBound D) f
  have hw : Measurable w :=
    measurable_vectorMeasureWeightedOverlapScore _ _ _ _ _ _ hf
  let c (q : Level) := expectedSelfOverlap D q / 2
  have hc : Measurable c := (continuous_vectorMeanOverlap _ _ _ _ _).measurable.div_const _
  have hcb (q : Level) : |c q| ≤ 1 / 2 := by
    have h := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
    change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at h
    simp only [c, abs_div, abs_of_nonneg h.1, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    linarith [h.2]
  have hSpin : Measurable (Function.uncurry (spinScore D)) :=
    measurable_uncurry_vectorMeasureOverlapScore (n := D.N)
      D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hB (q : Level) (x : Sample D) : |f q * spinScore D q x| ≤ 3 / 2 := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hfb q) |>.trans
      (vectorMeasureOverlapScore_bound _ _ _ _ q x)
  have hProd : Integrable (fun z : Level × Sample D => f z.1 * spinScore D z.1 z.2)
      (μ.prod P) := Integrable.of_bound ((hf.comp measurable_fst).mul hSpin).aestronglyMeasurable
    (3 / 2) (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hB z.1 z.2)
  have hMean : (∫ x, w x ∂P) = ∫ q, f q * c q ∂μ := by
    change (∫ x, (∫ q, f q * spinScore D q x ∂μ) ∂P) = _
    rw [← integral_integral_swap hProd]
    apply integral_congr_ae
    refine .of_forall fun q => ?_
    dsimp only
    rw [integral_const_mul]
    exact congrArg (f q * ·)
      (integral_vectorMeasureOverlapScore_eq_half_mean D.profile.val D.β (oldTime D) D.s
        D.positiveBeta.ne' (sub_lt_self _ hD.2.2.1) q)
  have hcenter : (fun x => (∫ q, f q * (spinScore D q x - c q) ∂μ)^2) =ᵐ[P]
      (fun x => (w x - ∫ y, w y ∂P)^2) := by
    filter_upwards [hProd.prod_left_ae] with x h₁
    have h₂ : Integrable (fun q => f q * c q) μ :=
      Integrable.of_bound (hf.mul hc).aestronglyMeasurable (1 / 2) (.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hfb q)).trans (hcb q))
    have he : (∫ q, f q * (spinScore D q x - c q) ∂μ) = w x - (∫ y, w y ∂P) := by
      simp_rw [mul_sub]
      rw [integral_sub h₁ h₂, hMean]
      rfl
    exact congrArg (fun y : ℝ => y^2) he
  change (∫ x, (∫ q, f q * (spinScore D q x - c q) ∂μ)^2 ∂P) ≤ _
  rw [integral_congr_ae hcenter, ← variance_eq_integral hw.aemeasurable]
  refine (nativeScoreVariance D hD.2.2.1 f hf 1 zero_le_one hfb).trans ?_
  have hnon (q : Level) : 0 ≤ meanHessianSquare D q := by
    refine div_nonneg (integral_nonneg fun x => ?_) (sq_nonneg _)
    rw [spinHessian, vectorMeasureHessianMatrix_trace_square]
    exact vectorHessianHilbertSquare_nonneg _
  obtain ⟨hinv, hInv⟩ := reciprocalCDF_integral D hflo
  calc
    _ ≤ ∫ q, (4 / M) * (cdf D q)⁻¹ ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun q =>
        mul_nonneg (sq_nonneg _) (div_nonneg (hnon q) (cdf_pos D q).le))
        (hinv.const_mul _) ?_
      filter_upwards [μ.support_mem_ae] with q hq
      by_cases hi : q ∈ physicalInterior
      · have hH := hessianOnInterior D hD hq hi
        have hf₂ : (f q)^2 ≤ 1 := by
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hfb q) 2
        rw [← div_eq_mul_inv]
        exact (mul_le_of_le_one_left (div_nonneg (hnon q) (cdf_pos D q).le) hf₂).trans
          (div_le_div_of_nonneg_right hH (cdf_pos D q).le)
      · simp only [hzero q hi, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
        positivity [cdf_pos D q]
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hInv (by positivity)).trans_eq (by dsimp [M]; ring)

private theorem lpNorm_two_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) : lpNorm f 2 P = Real.sqrt (∫ x, f x ^ 2 ∂P) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf, Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]

private theorem centeredScore_bound (D : Trial) (q : Level) (x : Sample D) :
    |centeredScore D q x| ≤ 2 := by
  have hs := vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q x
  have ⟨h₀, h₁⟩ := vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β
    (oldTime D) (oldTimeBound D) q x
  have h : |selfOverlap D q x / 2| ≤ 1 / 2 := by
    change 0 ≤ selfOverlap D q x at h₀
    change selfOverlap D q x ≤ 1 at h₁
    rw [abs_of_nonneg (by positivity)]
    linarith
  exact (abs_sub _ _).trans (by linarith [show |spinScore D q x| ≤ 3 / 2 from hs])

set_option maxHeartbeats 300000 in
private theorem residual_integral_lp (D : Trial) (hs : (D.N : ℝ)⁻¹ ≤ D.s)
    (f : Level → ℝ) (hf : Measurable f) (hb : ∀ q, |f q| ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ q ∈ freeSupport D, longitudinal D q ≤ B / cdf D q ^ 2) :
    lpNorm (fun x => ∫ q, f q * centeredScore D q x ∂freeMeasure D) 2 (physicalLaw D) ≤
      Real.sqrt B * logSize D.N := by
  let μ := freeMeasure D
  let P := physicalLaw D
  let _ : IsFiniteMeasure μ := parisiFreeMeasure_finite _ _
  let _ : IsProbabilityMeasure P := physicalLaw_probability D
  let T (x : Sample D) := ∫ q, f q * centeredScore D q x ∂μ
  have hm : Measurable (Function.uncurry (centeredScore D)) :=
    (measurable_uncurry_vectorMeasureOverlapScore _ _ _ _).sub
      ((measurable_uncurry_vectorSelfOverlap _ _ _ _).div_const _)
  have hProd : Measurable (fun p : Level × Sample D => f p.1 * centeredScore D p.1 p.2) :=
    (hf.comp measurable_fst).mul hm
  have hT : Measurable T := hProd.stronglyMeasurable.integral_prod_left'.measurable
  have ht (x : Sample D) : |T x| ≤ 2 * μ.real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun q => by
      change ‖f q * centeredScore D q x‖ ≤ 2
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb q)).trans (centeredScore_bound D q x))
  have hTLp : MemLp T 2 P := MemLp.of_bound hT.aestronglyMeasurable (2 * μ.real univ)
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using ht x)
  let R := Real.sqrt (∫ x, T x ^ 2 ∂P)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have heq : (∫ x, T x ^ 2 ∂P) = ∫ q, f q * (∫ x, centeredScore D q x * T x ∂P) ∂μ := by
    have hInt : Integrable (fun p : Level × Sample D => (f p.1 * centeredScore D p.1 p.2) * T p.2)
        (μ.prod P) :=
      Integrable.of_bound (hProd.mul (hT.comp measurable_snd)).aestronglyMeasurable
        (2 * (2 * μ.real univ)) (.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (hb p.1)).trans
            (centeredScore_bound D p.1 p.2)) (ht p.2) (abs_nonneg _) (by norm_num))
    simp only [← integral_const_mul, ← mul_assoc]
    rw [integral_integral_swap hInt]
    simp only [integral_mul_const, pow_two]
    rfl
  obtain ⟨hinv, hInv⟩ := reciprocalCDF_integral D hs
  have hBd : R ^ 2 ≤ (Real.sqrt B * logSize D.N) * R := calc
    R ^ 2 = ∫ x, T x ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    _ = _ := heq
    _ ≤ ∫ q, (Real.sqrt B * R) * (cdf D q)⁻¹ ∂μ := by
      refine integral_mono_of_nonneg
        (f := fun q => |f q * (∫ x, centeredScore D q x * T x ∂P)|)
        (.of_forall fun q => abs_nonneg _) (hinv.const_mul _) ?_ |>.trans' ?_
      · filter_upwards [μ.support_mem_ae] with q hq
        have hCLp : MemLp (centeredScore D q) 2 P :=
          MemLp.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 2
            (.of_forall fun x => by simpa only [Real.norm_eq_abs] using centeredScore_bound D q x)
        rw [abs_mul]
        calc
          _ ≤ |∫ x, centeredScore D q x * T x ∂P| :=
            mul_le_of_le_one_left (abs_nonneg _) (hb q)
          _ ≤ Real.sqrt (longitudinal D q) * R := absIntegralMul hCLp hTLp
          _ ≤ (Real.sqrt B * (cdf D q)⁻¹) * R :=
            mul_le_mul_of_nonneg_right (sqrt_le_reciprocal D hB (hL q hq)) hR
          _ = _ := by ring
      · exact (le_abs_self _).trans abs_integral_le_integral_abs
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hInv (by positivity)).trans_eq (by ring)
  change lpNorm T 2 P ≤ _
  rw [lpNorm_two_eq hTLp.aestronglyMeasurable]
  change R ≤ _
  by_contra! hn
  have hpos : 0 < R := (mul_nonneg (Real.sqrt_nonneg B) (zero_le_one.trans (logSize_ge_one D))).trans_lt hn
  nlinarith [mul_pos hpos (sub_pos.mpr hn)]

set_option maxHeartbeats 300000 in
private theorem prefix_integral_lp (D : Trial) (hD : MomentTrial D)
    (hs : (D.N : ℝ)⁻¹ ≤ D.s) (f : Level → ℝ) (hf : Measurable f)
    (hb : ∀ q, |f q| ≤ 1) (hzero : ∀ q ∉ physicalInterior, f q = 0)
    {B : ℝ} (hB : 0 ≤ B) (hBmin : (clockMass D.N D.β D.ρ)⁻¹ ≤ B)
    (hL : ∀ q ∈ freeSupport D, longitudinal D q ≤ B / cdf D q ^ 2) :
    Real.sqrt (∫ x, (∫ q, f q * centeredSelf D q x ∂freeMeasure D)^2 ∂physicalLaw D) ≤
      6 * Real.sqrt B * logSize D.N := by
  let μ := freeMeasure D
  let P := physicalLaw D
  let _ : IsFiniteMeasure μ := parisiFreeMeasure_finite _ _
  let _ : IsProbabilityMeasure P := physicalLaw_probability D
  let F (q : Level) (x : Sample D) := spinScore D q x - expectedSelfOverlap D q / 2
  let G := centeredScore D
  let A (x : Sample D) := ∫ q, f q * F q x ∂μ
  let T (x : Sample D) := ∫ q, f q * G q x ∂μ
  have hC := (continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable
  have hm₁ : Measurable (Function.uncurry F) :=
    (measurable_uncurry_vectorMeasureOverlapScore _ _ _ _).sub ((hC.div_const _).comp measurable_fst)
  have hm₂ : Measurable (Function.uncurry G) :=
    (measurable_uncurry_vectorMeasureOverlapScore _ _ _ _).sub
      ((measurable_uncurry_vectorSelfOverlap _ _ _ _).div_const _)
  have hF (q : Level) (x : Sample D) : |F q x| ≤ 2 := by
    have ⟨h₀, h₁⟩ : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
      vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) q
    change 0 ≤ expectedSelfOverlap D q at h₀
    change expectedSelfOverlap D q ≤ 1 at h₁
    have h : |expectedSelfOverlap D q / 2| ≤ 1 / 2 := by
      rw [abs_of_nonneg (div_nonneg h₀ (by norm_num))]
      linarith
    show |spinScore D q x - expectedSelfOverlap D q / 2| ≤ 2
    exact (abs_sub _ _).trans (by
      linarith [show |spinScore D q x| ≤ 3 / 2 from
        vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q x])
  have hG := centeredScore_bound D
  have hLp {U : Level → Sample D → ℝ} (hm : Measurable (Function.uncurry U))
      (hU : ∀ q x, |U q x| ≤ 2) :
      MemLp (fun x => ∫ q, f q * U q x ∂μ) 2 P := by
    apply MemLp.of_bound ((hf.comp measurable_fst).mul hm).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (2 * μ.real univ)
    exact .of_forall fun x => norm_integral_le_of_norm_le_const (.of_forall fun q => by
      change ‖f q * U q x‖ ≤ 2
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb q)).trans (hU q x))
  have hA : MemLp A 2 P := hLp hm₁ hF
  have hT : MemLp T 2 P := hLp hm₂ hG
  have heq : (fun x => ∫ q, f q * centeredSelf D q x ∂μ) = fun x => 2 * (A x + -T x) := by
    funext x
    have hInt {U : Level → Sample D → ℝ} (hm : Measurable (Function.uncurry U))
        (hU : ∀ q x, |U q x| ≤ 2) : Integrable (fun q => f q * U q x) μ := by
      refine Integrable.of_bound (hf.mul (hm.comp (measurable_id.prodMk (measurable_const (a := x))))).aestronglyMeasurable
        2 (.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb q)).trans (hU q x)
    rw [show (fun q => f q * centeredSelf D q x) = fun q => 2 * (f q * F q x - f q * G q x) by
      funext q; unfold F G centeredSelf centeredScore; ring]
    rw [integral_const_mul, integral_sub (hInt hm₁ hF) (hInt hm₂ hG)]
    dsimp only [A, T]
    ring
  have heq' (x : Sample D) : (∫ q, f q * centeredSelf D q x ∂freeMeasure D) = 2 * (A x + -T x) :=
    congrFun heq x
  simp_rw [heq']
  let Y : Sample D → ℝ := (2 : ℝ) • (A + -T)
  have hY : MemLp Y 2 P := (hA.add hT.neg).const_mul 2
  change Real.sqrt (∫ x : Sample D, Y x ^ 2 ∂P) ≤ _
  rw [← lpNorm_two_eq hY.aestronglyMeasurable]
  change lpNorm ((2 : ℝ) • (A + -T)) 2 P ≤ _
  have htwo : (↑‖(2 : ℝ)‖₊ : ℝ) = 2 := by
    change ‖(2 : ℝ)‖ = 2
    norm_num [Real.norm_eq_abs]
  rw [lpNorm_const_smul, htwo]
  refine (mul_le_mul_of_nonneg_left (lpNorm_add_le hA (by norm_num)) (by norm_num)).trans ?_
  rw [lpNorm_neg]
  have hTPrice := residual_integral_lp D hs f hf hb hB hL
  have hAPrice : lpNorm A 2 P ≤ 2 * Real.sqrt B * logSize D.N := by
    rw [lpNorm_two_eq hA.aestronglyMeasurable]
    refine (Real.sqrt_le_sqrt (score_integral_sq_bound D hD hs f hf hb hzero)).trans ?_
    have hLog := logSize_ge_one D
    have he : (2 * Real.sqrt B * logSize D.N)^2 = 4 * B * logSize D.N ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hB]
      ring
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    rw [he, div_eq_mul_inv]
    calc
      _ ≤ 4 * logSize D.N * B := mul_le_mul_of_nonneg_left hBmin (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hB (mul_nonneg (by positivity : 0 ≤ logSize D.N)
        (sub_nonneg.mpr hLog))]
  calc
    _ ≤ 2 * (2 * Real.sqrt B * logSize D.N + Real.sqrt B * logSize D.N) :=
      mul_le_mul_of_nonneg_left (add_le_add hAPrice hTPrice) (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 350000

open Marked (RawSample)
open private enteringSelf_bounds pairProduct_integrable
  from SKUpper.Assemblies.III.SingleForkMixedPartsV4
open private measurable_enteringSelf_uncurry enteringSelf_physicalLawForkEntrance
  from SKUpper.Native.PhysicalSummandForkMarginals
open private measurable_intactStemRawRead from SKUpper.Assemblies.VI.ReservedSelectedIntactStemV1
open private replicaLaw_map_thermalForkV6 from SKUpper.Assemblies.III.OriginalThermalSquaresV6
open private jointEnteringSelf_measurableV6 expectedSelfOverlap_measurableV6
  from SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6

private def rawPrefixValue (D : Trial) {k : ℕ} (G : OriginalTree k) (stem : Fin k)
    (p : Level) (y : RawSample D.N G.tree) : ℝ :=
  enteringSelf D p y.1 (fieldAlong (physicalRow D) G.level G.tree (G.labels stem) 0 y.2 p) -
    expectedSelfOverlap D p

private def rawThermalValue (D : Trial) {k : ℕ} (G : OriginalTree k) (a b : Fin k)
    (z : Level) (y : RawSample D.N G.tree) : ℝ :=
  overlap D.N (spinAt (G.labels a) y.2) (spinAt (G.labels b) y.2) -
    enteringSelf D z y.1 (fieldAlong (physicalRow D) G.level G.tree (G.labels a) 0 y.2 z)

private theorem rawPrefixValue_measurable (D : Trial) {k : ℕ} (G : OriginalTree k) (s : Fin k) :
    Measurable (Function.uncurry (rawPrefixValue D G s)) := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  have hField := (measurable_fieldAlongOnScheduleV5 R (fun i => (hR.2.2.2 i).2.1.measurable)
    (fun _ : Level => G.level) (fun _ => measurable_const) id measurable_id G.tree (G.labels s)).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd) :
      Measurable (fun p : Level × RawSample D.N G.tree => (p.1, (0 : Fin D.N → ℝ), p.2.2)))
  exact ((jointEnteringSelf_measurableV6 D).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk hField))).sub
      ((expectedSelfOverlap_measurableV6 D).comp measurable_fst)

private theorem rawPrefixValue_bound (D : Trial) {k : ℕ} (G : OriginalTree k) (s : Fin k)
    (p : Level) (y : RawSample D.N G.tree) : |rawPrefixValue D G s p y| ≤ 1 := by
  have h := enteringSelf_bounds D p y.1
    (fieldAlong (physicalRow D) G.level G.tree (G.labels s) 0 y.2 p)
  have h' : expectedSelfOverlap D p ∈ Icc (0 : ℝ) 1 :=
    vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) p
  unfold rawPrefixValue
  exact abs_le.mpr ⟨by linarith only [h.1,h'.2], by linarith only [h.2,h'.1]⟩

section
attribute [local irreducible] enteringSelf overlap

private theorem rawThermalValue_measurable (D : Trial) {k : ℕ} (G : OriginalTree k)
    (a b : Fin k) (z : Level) :
    Measurable (rawThermalValue D G a b z) := by
  have hd : Measurable (Marked.rawThermalDrawV3 (m := D.N) (G.labels a) (G.labels b)) :=
    Marked.measurable_rawThermalDrawV3 (m := D.N) G.tree (G.labels a) (G.labels b)
  have hf : Measurable (fun x : RawSample D.N G.tree =>
      fieldAlong (physicalRow D) G.level G.tree (G.labels a) 0 x.2 z) :=
    (measurable_fieldAlong (physicalRow D) G.level G.tree (G.labels a) z).comp
      (measurable_const.prodMk measurable_snd)
  have he : Measurable (fun x : RawSample D.N G.tree =>
      (x.1, fieldAlong (physicalRow D) G.level G.tree (G.labels a) 0 x.2 z)) :=
    measurable_fst.prodMk hf
  have ho : Measurable (fun x : Configuration D.N × Configuration D.N => overlap D.N x.1 x.2) :=
    measurable_of_finite _
  exact (ho.comp hd).sub ((measurable_enteringSelf_uncurry D z).comp he)

end

private theorem rawThermalValue_bound (D : Trial) {k : ℕ} (G : OriginalTree k)
    (a b : Fin k) (z : Level) (y : RawSample D.N G.tree) : |rawThermalValue D G a b z y| ≤ 2 := by
  let x := fieldAlong (physicalRow D) G.level G.tree (G.labels a) 0 y.2 z
  have h := enteringSelf_bounds D z y.1 x
  have hs := abs_vectorOverlap_le_one D.positiveSize (spinAt (G.labels a) y.2) (spinAt (G.labels b) y.2)
  change |overlap _ _ _ - enteringSelf D z y.1 x| ≤ _
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h.1]; linarith [h.2])

private theorem rawLaw_probability (D : Trial) {k : ℕ} (G : OriginalTree k) :
    IsProbabilityMeasure (rawLaw (physicalRow D) G.level G.tree) :=
  (Marked.normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
    _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2

private theorem thermalRaw_second {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) {k : ℕ}
    (G : OriginalTree k) (a b : Fin k) (hab : a ≠ b) {z : Level}
    (hz : z = pairMeet G (a,b)) :
    (∫ y, rawThermalValue D G a b z y ^ 2 ∂rawLaw (physicalRow D) G.level G.tree) =
      physicalThermalSquare D z := by
  subst z
  let z := pairMeet G (a,b)
  let F : RowEntrance D.N × (Configuration D.N × Configuration D.N) → ℝ := fun y =>
    (overlap D.N y.2.1 y.2.2 - enteringSelf D z y.1.1 y.1.2)^2
  have hf : Measurable F :=
    (((measurable_of_finite (fun p : Configuration D.N × Configuration D.N =>
      overlap D.N p.1 p.2)).comp measurable_snd).sub
        ((measurable_enteringSelf_uncurry D z).comp measurable_fst)).pow_const 2
  let raw := fun y : RawSample D.N G.tree =>
    (Marked.rawThermalEntryV3 (physicalRow D) G.level G.tree (G.labels a) (G.labels b) y,
      Marked.rawThermalDrawV3 (G.labels a) (G.labels b) y)
  have hr : Measurable raw :=
    (Marked.measurable_rawThermalEntryV3 _ _ _ _ _).prodMk
      (Marked.measurable_rawThermalDrawV3 _ _ _)
  let rep := fun y : Sample D × (Configuration D.N × Configuration D.N) =>
    (physicalLawForkEntrance D z y.1, y.2)
  have hrep : Measurable rep :=
    ((measurable_physicalLawForkEntrance D z).comp measurable_fst).prodMk measurable_snd
  calc
    _ = ∫ y, F y ∂(rawLaw (physicalRow D) G.level G.tree).map raw :=
      (integral_map hr.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂(replicaLaw D z).map rep := by
      rw [show (rawLaw (physicalRow D) G.level G.tree).map raw =
          physicalNativeForkState D z ⊗ₘ
            (physicalNativeForkArm D z ×ₖ physicalNativeForkArm D z) from
        physicalRawFork_eq_nativeV6 domain hρ G a b hab, show
          (replicaLaw D z).map rep = _ from replicaLaw_map_thermalForkV6 D z]
    _ = _ := by
      rw [integral_map hrep.aemeasurable hf.aestronglyMeasurable]
      simp only [F, rep, physicalThermalSquare, enteringSelf_physicalLawForkEntrance, z]

private def nativeMixedMoment (D : Trial) {k : ℕ} (G : OriginalTree k) (s a b : Fin k)
    (p z : Level) : ℝ :=
  ∫ y, rawPrefixValue D G s p y * rawThermalValue D G a b z y ∂rawLaw (physicalRow D) G.level G.tree

private def mixedTest (D : Trial) {k : ℕ} (a b : Fin k) (p z : Level)
    (y : ObservedTreeSample D.N k 2) : ℝ :=
  (enteringSelf D p y.1 (y.2.2 0) - expectedSelfOverlap D p) *
    (overlap D.N (y.2.1 a) (y.2.1 b) - enteringSelf D z y.1 (y.2.2 1))

section
attribute [local irreducible] enteringSelf expectedSelfOverlap overlap

private theorem mixedTest_measurable (D : Trial) {k : ℕ} (a b : Fin k) (p z : Level) :
    Measurable (mixedTest D a b p z) := by
  let S := ObservedTreeSample D.N k 2
  have hg : Measurable (Prod.fst : S → Couplings D.N) := measurable_fst
  have hFields : Measurable (fun y : S => y.2.2) := measurable_snd.snd
  have hSpins : Measurable (fun y : S => y.2.1) := measurable_snd.fst
  have hE (j : Fin 2) (q : Level) : Measurable (fun y : S => enteringSelf D q y.1 (y.2.2 j)) := by
    have he : Measurable (fun x : Fin 2 → Fin D.N → ℝ => x j) := measurable_pi_apply j
    have hx : Measurable (fun y : S => (y.1,y.2.2 j)) := hg.prodMk (he.comp hFields)
    have h := (measurable_enteringSelf_uncurry D q).comp hx
    simpa only [Function.comp_def] using h
  have hS (j : Fin k) : Measurable (fun y : S => y.2.1 j) := by
    have hs : Measurable (fun t : Fin k → Configuration D.N => t j) := measurable_pi_apply j
    exact hs.comp hSpins
  have hOv : Measurable (fun xy : Configuration D.N × Configuration D.N =>
      overlap D.N xy.1 xy.2) := measurable_of_finite _
  have H : Measurable (fun y : S => overlap D.N (y.2.1 a) (y.2.1 b)) :=
    hOv.comp ((hS a).prodMk (hS b))
  exact ((hE 0 p).sub_const (expectedSelfOverlap D p)).mul (H.sub (hE 1 z))

end

private theorem nativeMixedMoment_observed (D : Trial) {k : ℕ} (G : OriginalTree k)
    (s a b : Fin k) (p z : Level) :
    nativeMixedMoment D G s a b p z =
      ∫ y, mixedTest D a b p z y ∂observedTreeLaw (physicalRow D) G ![s,a] ![p,z] := by
  let read := Marked.fixedNativeFiniteRead (physicalRow D) G id ![s,a] ![p,z]
  have hm : Measurable read :=
    Marked.measurable_fixedNativeFiniteRead (physicalRow D) G id ![s,a] ![p,z]
  change _ = ∫ y, mixedTest D a b p z y ∂(rawLaw (physicalRow D) G.level G.tree).map read
  exact (integral_map hm.aemeasurable (mixedTest_measurable D a b p z).aestronglyMeasurable).symm

private theorem nativeMixedMoment_prune {D : Trial} {k l : ℕ}
    (G : OriginalTree k) (T : OriginalTree l) (select : Fin l → Fin k)
    (hselect : Function.Injective select) (hl : 0 < l)
    (hMeet : ∀ i j, pairMeet G (select i, select j) = pairMeet T (i,j))
    (s a b : Fin l) (p z : Level) :
    nativeMixedMoment D G (select s) (select a) (select b) p z =
      nativeMixedMoment D T s a b p z := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  obtain ⟨J, _, _, hj, ho⟩ := Marked.fixedScheduleObservedPruningV3 D.N l k R hR G select hselect hl
  have he : select ∘ (![s,a] : Fin 2 → Fin l) = ![select s, select a] := by
    funext i; fin_cases i <;> rfl
  let P := fun y : ObservedTreeSample D.N k 2 => (y.1, y.2.1 ∘ select, y.2.2)
  have hP : Measurable P := measurable_fst.prodMk
    ((Measurable.of_eval fun i => (measurable_pi_apply (select i)).comp measurable_snd.fst).prodMk
      measurable_snd.snd)
  have hp : (observedTreeLaw R G ![select s, select a] ![p,z]).map P =
      observedTreeLaw R J ![s,a] ![p,z] := by
    rw [← he]
    exact ho 2 ![s,a] ![p,z]
  have hSub : observedTreeLaw R J ![s,a] ![p,z] = observedTreeLaw R T ![s,a] ![p,z] :=
    Marked.observedRecordSubdivisionV3 D.N l 2 R hR J T
      (fun i j => (hj i j).trans (hMeet i j)) ![s,a] ![p,z]
  calc
    _ = ∫ y, mixedTest D (select a) (select b) p z y ∂observedTreeLaw R G ![select s, select a] ![p,z] :=
      nativeMixedMoment_observed D G (select s) (select a) (select b) p z
    _ = ∫ y, mixedTest D a b p z y ∂(observedTreeLaw R G ![select s, select a] ![p,z]).map P :=
      (integral_map hP.aemeasurable (mixedTest_measurable D a b p z).aestronglyMeasurable).symm
    _ = ∫ y, mixedTest D a b p z y ∂observedTreeLaw R T ![s,a] ![p,z] :=
      congrArg (fun μ => ∫ y, mixedTest D a b p z y ∂μ) (hp.trans hSub)
    _ = _ := (nativeMixedMoment_observed D T s a b p z).symm

private theorem nativeMixedMoment_move_stem {D : Trial} {k : ℕ}
    (G : OriginalTree k) (s t a b : Fin k) (p z : Level) (hp : p ≤ pairMeet G (s,t)) :
    nativeMixedMoment D G s a b p z = nativeMixedMoment D G t a b p z := by
  apply integral_congr_ae
  exact .of_forall fun y => by
    unfold rawPrefixValue
    have h := fieldAlong_agree_before_meet (physicalRow D) G.level G.schedule.1 G.tree
      (G.labels s) (G.labels t) 0 y.2 p hp
    dsimp only
    rw [h]

private theorem nativeMixedMoment_swap {D : Trial} {k : ℕ} (G : OriginalTree k)
    (s a b : Fin k) (p : Level) :
    nativeMixedMoment D G s a b p (pairMeet G (a,b)) =
      nativeMixedMoment D G s b a p (pairMeet G (a,b)) := by
  apply integral_congr_ae
  exact .of_forall fun y => by
    unfold rawThermalValue
    have h := fieldAlong_agree_before_meet (physicalRow D) G.level G.schedule.1 G.tree
      (G.labels a) (G.labels b) 0 y.2 (pairMeet G (a,b)) le_rfl
    dsimp only
    rw [h]
    simp only [overlap, mul_comm]

private abbrev mixedModelTree : FiniteTerminalGenealogy 3 :=
  .advance (.fork (.advance (.advance .leaf)) (.advance (.fork (.advance .leaf) (.advance .leaf))))

private def mixedModelSchedule (z t : Level) : ℕ → Level
  | 0 => 1
  | 1 => max z t
  | 2 => z
  | _ + 3 => 0

private theorem mixedModelSchedule_antitone (z t : Level) : Antitone (mixedModelSchedule z t) := by
  apply antitone_nat_of_succ_le
  intro n
  match n with
  | 0 => exact max_le z.property.2 t.property.2
  | 1 => exact le_max_left _ _
  | 2 => exact z.property.1
  | _+3 => exact le_rfl

private def mixedModelLabels : Fin 3 ≃ SpinAddress mixedModelTree where
  toFun i := if i = 0 then .inl () else if i = 1 then .inr (.inl ()) else .inr (.inr ())
  invFun
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr _) => 2
  left_inv i := by fin_cases i <;> decide
  right_inv a := by rcases a with u | (u | u) <;> cases u <;> rfl

private def mixedModelOriginal (z t : Level) : OriginalTree 3 :=
  ⟨3, mixedModelTree, mixedModelSchedule z t, ⟨mixedModelSchedule_antitone z t,rfl,rfl⟩,
    mixedModelLabels⟩

private theorem mixedModel_meets (z t : Level) (i j : Fin 3) :
    pairMeet (mixedModelOriginal z t) (i,j) =
      if i = j then 1 else if i = 0 ∨ j = 0 then z else max z t := by
  fin_cases i <;> fin_cases j <;> rfl

private def canonicalMixed (D : Trial) (z t p : Level) : ℝ :=
  nativeMixedMoment D (mixedModelOriginal z t) 2 0 1 p z

open Marked in
private theorem compatibleFromJointLaw {Ω X Y : Type}
    [m : MeasurableSpace Ω] [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (Q : ProbabilityMeasure Ω) (keep : Ω → X) (draw : Ω → Y)
    (hk : Measurable keep) (hd : Measurable draw) (κ : Kernel X Y) [IsMarkovKernel κ]
    (hJoint : (Q : Measure Ω).map (fun z => (keep z, draw z)) = (Q : Measure Ω).map keep ⊗ₘ κ) :
    let K := MeasurableSpace.comap keep mX
    @CompatibleContinuation Ω Y m mY Q K K draw (fun z => κ (keep z)) := by
  intro K
  classical
  let _ : MeasurableSpace Ω := m
  let P : Measure[m] Ω := @ProbabilityMeasure.toMeasure Ω m Q
  refine ⟨le_rfl, hk.comap_le, hd, κ.measurable.comp (comap_measurable keep), fun _ => inferInstance, ?_⟩
  intro S hS
  let φ : Y → ℝ := S.indicator (fun _ => 1)
  have hφ : Measurable φ := measurable_const.indicator hS
  have hInt : Integrable (φ ∘ draw) P :=
    Integrable.of_bound (hφ.comp hd).aestronglyMeasurable 1 (.of_forall fun x => by
      by_cases hx : draw x ∈ S <;> simp [φ, hx])
  let κ' := κ.map φ
  let : IsMarkovKernel κ' := Kernel.IsMarkovKernel.map κ hφ
  have hJ : JointTerminalLaw P keep (φ ∘ draw) κ' := by
    change P.map (Prod.map id φ ∘ fun z => (keep z, draw z)) = P.map keep ⊗ₘ κ'
    rw [← Measure.map_map (measurable_id.prodMap hφ) (hk.prodMk hd), hJoint, Measure.compProd_map hφ]
  have hExt (z : Ω) : (∫ w, w ∂κ' (keep z)) = (κ (keep z)).real S := by
    rw [Kernel.map_apply _ hφ,
      integral_map (f := fun w : ℝ => w) hφ.aemeasurable measurable_id.aestronglyMeasurable]
    exact integral_indicator_one hS
  have h := (condExp_of_jointTerminalLaw P hk hInt κ' hJ).trans (.of_forall hExt)
  simpa only [φ, P, K, Set.indicator, Function.comp_def] using And.intro h h

open Marked in
private theorem rawEarlierPrefixThermalZero
    (receive : ReceiveProjectionEstimatesActualUnaryReceiverStatement)
    (D : Trial) (hρ : 0 < D.ρ) {k : ℕ} (G : OriginalTree k)
    (i j a : Fin k) (hij : i ≠ j) (p : Level)
    (hp : p ≤ pairMeet G (i, j) ∨
      pairMeet G (i, a) ≤ pairMeet G (i, j) ∧ pairMeet G (j, a) ≤ pairMeet G (i, j))
    (f : RowEntrance D.N → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    let R := physicalRow D
    let z := pairMeet G (i, j)
    ∫ y, f (y.1, fieldAlong R G.level G.tree (G.labels a) 0 y.2 p) *
      (overlap D.N (spinAt (G.labels i) y.2) (spinAt (G.labels j) y.2) -
        enteringSelf D z y.1 (fieldAlong R G.level G.tree (G.labels i) 0 y.2 z))
      ∂rawLaw R G.level G.tree = 0 := by
  intro R z
  let Ω := RawSample D.N G.tree
  let ambient : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (RawSample D.N G.tree))
  let b := G.labels i
  let c := G.labels j
  let P := rawLaw R G.level G.tree
  let enter : Ω → RowEntrance D.N := rawThermalEntryV3 R G.level G.tree b c
  let kept : Ω → Ω := rawThermalRetainedV3 G.level G.tree b c
  let draw : Ω → Configuration D.N × Configuration D.N := rawThermalDrawV3 b c
  let κ := rawThermalContinuationV3 R G.level G.tree b c
  let E : MeasurableSpace Ω := MeasurableSpace.comap enter inferInstance
  let K : MeasurableSpace Ω := MeasurableSpace.comap kept ambient
  let F : ReceivingSubfields Ω := ⟨E, E, K⟩
  let _ : MeasurableSpace Ω := ambient
  let hR := physicalSourceRow_admissible D
  let : IsProbabilityMeasure P := (normalizedRowLawsV3.1 _ R hR).2.2.2.2.2.2.2
    _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let Q := P.toProbabilityMeasure
  have hMarkov : IsMarkovKernel κ := rawThermalContinuationV3_markov R hR _ _ b c
  have hm : @Measurable Ω Ω ambient ambient kept := measurable_rawThermalRetainedV3 _ _ _ _
  have hE (y : Ω) : enter (kept y) = enter y := rawThermalEntryV3_retained R _ G.schedule.1 _ _ _ _
  have hEnt : Measurable[K] enter := by
    rw [← funext hE]
    exact (measurable_rawThermalEntryV3 R _ _ _ _).comp (comap_measurable kept)
  have hJoint := rawLaw_retainedThermalPairV3 R hR G.level G.schedule.2.1 G.schedule.1 G.schedule.2.2
    G.tree b c (fun h => hij (G.labels.injective h))
  have hpoint (y : Ω) : κ (kept y) = (thermalPairFromV3 R z) (enter y) := by
    rw [show κ (kept y) = (thermalPairFromV3 R z) (enter (kept y)) from Kernel.comap_apply .., hE]
  have hMeas : Measurable[E] (fun y => κ (kept y)) := by
    simp_rw [hpoint]
    exact (thermalPairFromV3 R z).measurable.comp (comap_measurable enter)
  have hFull : @CompatibleContinuation Ω (Configuration D.N × Configuration D.N) ambient _
      Q K K draw (fun y => κ (kept y)) :=
    @compatibleFromJointLaw Ω Ω (Configuration D.N × Configuration D.N) ambient ambient _
      Q kept draw hm (measurable_rawThermalDrawV3 G.tree b c) κ hMarkov hJoint
  have hcompatible := compatibleContinuation_of_subfields Q K K E K draw _ hFull
    hEnt.comap_le le_rfl hMeas
  have hNative (y : Ω) : κ (kept y) = receivingPairKernel D z (enter y).1 (enter y).2 := by
    let := rowTerminalFromV3_markov R hR z
    rw [hpoint, thermalPairFromV3, Kernel.prod_apply, receivingPairKernel,
      physicalRowTerminalFromV3_eq_receivingSpinKernel D hρ]
  rw [funext hNative] at hcompatible
  have he : Measurable[E] enter := comap_measurable enter
  let W : Ω → ℝ := fun y => f (y.1, fieldAlong R G.level G.tree (G.labels a) 0 y.2 p)
  have hPath : Measurable (fun y : RawSample D.N G.tree =>
      fieldAlong R G.level G.tree (G.labels a) 0 y.2 p) := by
    have hMap : Measurable (fun y : RawSample D.N G.tree => ((0 : Fin D.N → ℝ), y.2)) :=
      measurable_const.prodMk measurable_snd
    exact (measurable_fieldAlong R G.level G.tree (G.labels a) p).comp hMap
  have hW : @Measurable Ω ℝ ambient _ W :=
    hf.comp ((measurable_fst : Measurable (Prod.fst : RawSample D.N G.tree → Couplings D.N)).prodMk hPath)
  have hWInv : (W ∘ kept) = W := by
    funext y
    change f (y.1, fieldAlong R G.level G.tree (G.labels a) 0
      (retainedThermalRecordV3 G.level z G.tree (fun d => d = b ∨ d = c) y.2) p) = _
    have hpath : p ≤ z ∨ ∀ d, d = b ∨ d = c → meetLevel G.level d (G.labels a) ≤ z := by
      refine hp.imp id (fun h d hd => ?_)
      rcases hd with rfl | rfl
      · exact h.1
      · exact h.2
    rw [fieldAlong_retainedThermalRecordV3 R G.level G.schedule.1 z G.tree _ (G.labels a) 0 y.2 p hpath]
  have hWK : Measurable[K] W := hWInv ▸ (hW.comp (comap_measurable kept))
  have hr := @receive D hρ Ω ambient Q F le_rfl z (fun y : Ω => (enter y).1)
    (fun y : Ω => (enter y).2) draw he.fst he.snd hcompatible
  have h := hr.2.2 W B hWK (fun y => hB _)
  have hELe : E ≤ ambient := hEnt.comap_le.trans hm.comap_le
  let Y (y : Ω) := W y * (overlap D.N (draw y).1 (draw y).2 -
    enteringSelf D z (enter y).1 (enter y).2)
  change (∫ y, Y y ∂P) = 0
  rw [← integral_condExp (μ := P) (f := Y) hELe]
  exact (integral_congr_ae h).trans (by simp)

private theorem meet_diag {k : ℕ} (G : OriginalTree k) (i : Fin k) :
    pairMeet G (i,i) = 1 := by
  rw [pairMeet, meetLevel, observationCommonLevel_self, G.schedule.2.1]

private theorem meet_symm {k : ℕ} (G : OriginalTree k) (i j : Fin k) :
    pairMeet G (i,j) = pairMeet G (j,i) :=
  Marked.meetLevel_commV3 _ _ _ _

private theorem meet_three_lower {d : ℕ} (T : FiniteTerminalGenealogy d)
    (q : ℕ → Level) (hq : Antitone q) (a b c : SpinAddress T) :
    min (meetLevel q a b) (meetLevel q b c) ≤ meetLevel q a c := by
  have hdepth {i : ℕ} (U : FiniteTerminalGenealogy i) (a b : SpinAddress U) :
      observationCommonLevel U a b ≤ i :=
    Marked.fieldNodeDepth_le U _ (Marked.fieldNodeDepth_commonFieldPathV3 U a b)
  induction T with
  | leaf => exact min_le_left _ _
  | advance U ih => exact ih a b c
  | @fork d U V ihU ihV =>
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
    · exact ihU a b c
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hq (hdepth U a c))
    · exact min_le_left _ _
    · exact min_le_left _ _
    · exact (min_le_left _ _).trans (hq (hdepth V a c))
    · exact min_le_right _ _
    · exact ihV a b c

private theorem meet_eq_lower {k : ℕ} (G : OriginalTree k) {a b c : Fin k}
    (h : pairMeet G (a,b) < pairMeet G (b,c)) : pairMeet G (a,c) = pairMeet G (a,b) := by
  have hl := meet_three_lower G.tree G.level G.schedule.1 (G.labels a) (G.labels b) (G.labels c)
  have hr := meet_three_lower G.tree G.level G.schedule.1 (G.labels a) (G.labels c) (G.labels b)
  change min (pairMeet G (a,b)) (pairMeet G (b,c)) ≤ pairMeet G (a,c) at hl
  change min (pairMeet G (a,c)) (pairMeet G (c,b)) ≤ pairMeet G (a,b) at hr
  rw [min_eq_left h.le] at hl
  rw [meet_symm G c b] at hr
  exact (le_of_not_gt fun hh => (lt_min hh h).not_ge hr).antisymm hl

private theorem singleModelSchedule_antitone (z : Level) : Antitone (singleForkSchedule z) := by
  apply antitone_nat_of_succ_le
  intro n
  match n with
  | 0 => exact z.property.2
  | 1 => exact z.property.1
  | _+2 => exact le_rfl

private def singleModelOriginal (z : Level) : OriginalTree 2 :=
  ⟨2, singleForkTree, singleForkSchedule z, ⟨singleModelSchedule_antitone z,rfl,rfl⟩, singleForkLabels⟩

private theorem moveToPairModel {D : Trial} {k : ℕ} (G : OriginalTree k)
    (a b : Fin k) (hab : a ≠ b) (p : Level) :
    let z := pairMeet G (a,b)
    nativeMixedMoment D G b a b p z = canonicalMixed D z 1 p := by
  intro z
  let H := singleModelOriginal z
  let f : Fin 2 → Fin k := ![a,b]
  let f' : Fin 2 → Fin 3 := ![0,1]
  have hf : Function.Injective f := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact (hab h).elim | exact (hab h.symm).elim
  have hf' : Function.Injective f' := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact ((by decide : f' 0 ≠ f' 1) h).elim | exact ((by decide : f' 1 ≠ f' 0) h).elim
  have hm (i j : Fin 2) : pairMeet G (f i, f j) = pairMeet H (i,j) := by
    fin_cases i <;> fin_cases j
    · exact meet_diag G a
    · rfl
    · exact meet_symm G b a
    · exact meet_diag G b
  have hm' (i j : Fin 2) : pairMeet (mixedModelOriginal z 1) (f' i, f' j) = pairMeet H (i,j) := by
    fin_cases i <;> fin_cases j <;> rfl
  have hs : p ≤ pairMeet (mixedModelOriginal z 1) (2,1) := by
    rw [mixedModel_meets]
    exact le_max_of_le_right p.property.2
  calc
    _ = nativeMixedMoment D H 1 0 1 p z := nativeMixedMoment_prune G H f hf (by decide) hm 1 0 1 p z
    _ = nativeMixedMoment D (mixedModelOriginal z 1) 1 0 1 p z :=
      (nativeMixedMoment_prune _ H f' hf' (by decide) hm' 1 0 1 p z).symm
    _ = canonicalMixed D z 1 p :=
      (nativeMixedMoment_move_stem _ _ _ _ _ _ _ hs).symm

private theorem moveToThreeModel {D : Trial} {k : ℕ} (G : OriginalTree k)
    (s a b : Fin k) (hab : a ≠ b) (p : Level) {z t : Level}
    (hz : z = pairMeet G (a,b)) (ht : t = pairMeet G (b,s)) (hzt : z < t) (htp : t < p) :
    nativeMixedMoment D G s a b p z = canonicalMixed D z t p := by
  have has : pairMeet G (a,s) = z :=
    (meet_eq_lower G (show pairMeet G (a,b) < pairMeet G (b,s) from hz ▸ ht ▸ hzt)).trans hz.symm
  have hsa : s ≠ a := by
    intro h
    subst s
    rw [meet_symm G b a, ← hz] at ht
    exact hzt.ne ht.symm
  have hsb : s ≠ b := by
    intro h
    subst s
    rw [meet_diag] at ht
    rw [ht] at htp
    exact (not_lt_of_ge p.property.2) htp
  let select : Fin 3 → Fin k := ![a,b,s]
  have hi : Function.Injective select := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (hab h).elim | exact (hab h.symm).elim |
        exact (hsa h).elim | exact (hsa h.symm).elim | exact (hsb h).elim | exact (hsb h.symm).elim
  have hm (i j : Fin 3) : pairMeet G (select i, select j) = pairMeet (mixedModelOriginal z t) (i,j) := by
    rw [mixedModel_meets, max_eq_right hzt.le]
    fin_cases i <;> fin_cases j <;> dsimp [select] <;>
      first | exact meet_diag G _ | exact hz.symm | exact has | exact ht.symm |
        exact (meet_symm G b a).trans hz.symm | exact (meet_symm G s a).trans has |
        exact (meet_symm G s b).trans ht.symm
  exact nativeMixedMoment_prune G _ select hi (by decide) hm 2 0 1 p z

private theorem nativeMixedMoment_model
    (unary : ReceiveProjectionEstimatesActualUnaryReceiverStatement)
    {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} (G : OriginalTree k) (s a b : Fin k)
    (hab : a ≠ b) (p : Level) :
    let z := pairMeet G (a,b)
    let F := nativeMixedMoment D G s a b p z
    F = 0 ∨ F = canonicalMixed D z 1 p ∨
      ∃ i : Fin k, i ≠ s ∧ let t := pairMeet G (i,s)
        z < t ∧ t < p ∧ F = canonicalMixed D z t p := by
  intro z F
  have near (a b : Fin k) (hab : a ≠ b) (hz : pairMeet G (a,b) = z)
      (ht : z < pairMeet G (b,s)) :
      nativeMixedMoment D G s a b p z = canonicalMixed D z 1 p ∨
        ∃ i : Fin k, i ≠ s ∧ let t := pairMeet G (i,s)
          z < t ∧ t < p ∧ nativeMixedMoment D G s a b p z = canonicalMixed D z t p := by
    by_cases hp : p ≤ pairMeet G (b,s)
    · left
      have he := nativeMixedMoment_move_stem (D := D) G s b a b p z ((meet_symm G b s) ▸ hp)
      exact he.trans (by rw [← hz]; exact moveToPairModel G a b hab p)
    · right
      refine ⟨b, ?_, ht, lt_of_not_ge hp, moveToThreeModel G s a b hab p hz.symm rfl ht (lt_of_not_ge hp)⟩
      intro he
      subst b
      rw [meet_diag] at hp
      exact hp p.property.2
  by_cases hb : z < pairMeet G (b,s)
  · exact .inr (near a b hab rfl hb)
  by_cases ha : z < pairMeet G (a,s)
  · have he := nativeMixedMoment_swap (D := D) G s a b p
    dsimp only [F]
    rw [he]
    exact .inr (near b a hab.symm (meet_symm G b a) ha)
  left
  let f : RowEntrance D.N → ℝ := fun y => enteringSelf D p y.1 y.2 - expectedSelfOverlap D p
  have hf : Measurable f := (measurable_enteringSelf_uncurry D p).sub_const _
  have hF (y : RowEntrance D.N) : |f y| ≤ 1 := by
    have h := enteringSelf_bounds D p y.1 y.2
    have h' : expectedSelfOverlap D p ∈ Icc (0 : ℝ) 1 :=
      vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) p
    dsimp only [f]
    exact abs_le.mpr ⟨by linarith only [h.1,h'.2], by linarith only [h.2,h'.1]⟩
  exact rawEarlierPrefixThermalZero unary D hρ G a b s hab p
    (.inr ⟨le_of_not_gt ha, le_of_not_gt hb⟩) f hf 1 hF

private theorem nativeMixedMoment_abs_le (D : Trial) {k : ℕ} (G : OriginalTree k)
    (s a b : Fin k) (p z : Level) : |nativeMixedMoment D G s a b p z| ≤ 2 := by
  let _ := rawLaw_probability D G
  simpa only [nativeMixedMoment, Real.norm_eq_abs, measureReal_def, measure_univ,
    ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := rawLaw (physicalRow D) G.level G.tree)
      (f := fun y => rawPrefixValue D G s p y * rawThermalValue D G a b z y)
      (.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (rawPrefixValue_bound D G s p y)).trans
          (rawThermalValue_bound D G a b z y)))

section
attribute [local irreducible] enteringSelf expectedSelfOverlap overlap

private theorem canonicalMixed_measurable (D : Trial) :
    Measurable (fun p : Level × Level × Level => canonicalMixed D p.1 p.2.1 p.2.2) := by
  let I := Level × Level × Level
  let S := ObservedTreeSample D.N 3 2
  let sch := fun (p : I) => mixedModelSchedule p.1 p.2.1
  have hsch (i : ℕ) : Measurable (fun p => sch p i) := by
    match i with
    | 0 => exact measurable_const
    | 1 => exact measurable_fst.max measurable_snd.fst
    | 2 => exact measurable_fst
    | _+3 => exact measurable_const
  let marked := fun (p : I) => (![p.2.2,p.1] : Fin 2 → Level)
  have hmarked (j : Fin 2) : Measurable (fun p => marked p j) := by
    fin_cases j
    · exact measurable_snd.snd
    · exact measurable_fst
  let F (y : I × S) := mixedTest D (0 : Fin 3) (1 : Fin 3) y.1.2.2 y.1.1 y.2
  have hField (j : Fin 2) : Measurable (fun y : I × S => y.2.2.2 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd.snd
  have hSpin (j : Fin 3) : Measurable (fun y : I × S => y.2.2.1 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd.fst
  let u : I × S → Level := fun y => y.1.2.2
  let o : I × S → Level := fun y => y.1.1
  have hu : Measurable u := measurable_fst.snd.snd
  have ho : Measurable o := measurable_fst.fst
  have hg : Measurable (fun y : I × S => y.2.1) := measurable_snd.fst
  have hEnter (r : I × S → Level) (hr : Measurable r) (j : Fin 2) :
      Measurable (fun y : I × S => enteringSelf D (r y) y.2.1 (y.2.2.2 j)) :=
    by
      have hh : Measurable (fun y : I × S => (r y,y.2.1,y.2.2.2 j)) :=
        hr.prodMk (hg.prodMk (hField j))
      have h := (jointEnteringSelf_measurableV6 D).comp hh
      simpa only [Function.comp_def] using h
  have hOverlap : Measurable (fun y : I × S => overlap D.N (y.2.2.1 0) (y.2.2.1 1)) :=
    (measurable_of_finite (fun p : Configuration D.N × Configuration D.N =>
      overlap D.N p.1 p.2)).comp ((hSpin 0).prodMk (hSpin 1))
  have hF : Measurable F := by
    unfold F mixedTest
    exact ((hEnter u hu 0).sub ((expectedSelfOverlap_measurableV6 D).comp hu)).mul
      (hOverlap.sub (hEnter o ho 1))
  have h := measurable_observedTreeIntegralOnScheduleV5 (I := I) (m := D.N) (k := 3) (l := 2)
    (physicalRow D) (physicalSourceRow_admissible D) Marked.normalizedRowLawsV3.1
    mixedModelTree mixedModelLabels sch hsch
    (fun p => ⟨mixedModelSchedule_antitone p.1 p.2.1,rfl,rfl⟩) ![2,0] marked hmarked F hF
  have he (p : I) : canonicalMixed D p.1 p.2.1 p.2.2 =
      ∫ x, F (p,x) ∂observedTreeLaw (physicalRow D) (mixedModelOriginal p.1 p.2.1) ![2,0] (marked p) :=
    nativeMixedMoment_observed D (mixedModelOriginal p.1 p.2.1) 2 0 1 p.2.2 p.1
  simp_rw [he]
  exact h

end

private theorem bounded_integral_comm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {P : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure P]
    (F : X × Y → ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ x, |F x| ≤ B) :
    (∫ x, (∫ y, F (x,y) ∂P) ∂μ) = ∫ y, (∫ x, F (x,y) ∂μ) ∂P :=
  integral_integral_swap (Integrable.of_bound hF.aestronglyMeasurable B
    (.of_forall fun x => by
      change ‖F x‖ ≤ B
      rw [Real.norm_eq_abs]
      exact hB x))

private theorem average_square_formula {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (P : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure P]
    (F : X → Y → ℝ) (hm : Measurable (Function.uncurry F)) (hb : ∀ q x, |F q x| ≤ 1) :
    (∫ x, (∫ q, F q x ∂μ) ^ 2 ∂(P)) = ∫ q, ∫ r, ∫ x, F q x * F r x ∂P ∂μ ∂μ := by
  let avg (x : Y) := ∫ q, F q x ∂μ
  have havg : Measurable avg := hm.stronglyMeasurable.integral_prod_left'.measurable
  have hB (x : Y) : |avg x| ≤ μ.real univ := by
    have he := norm_integral_le_of_norm_le_const (μ := μ) (f := fun q => F q x) (C := 1)
      (.of_forall fun q => by simpa only [Real.norm_eq_abs] using hb q x)
    rwa [one_mul, Real.norm_eq_abs] at he
  have h (x : Y) : (avg x)^2 = ∫ q, F q x * avg x ∂μ := by
    rw [integral_mul_const, pow_two]
  change (∫ x, (avg x) ^ 2 ∂(P)) = _
  simp_rw [h]
  rw [← bounded_integral_comm (fun p : X × Y => F p.1 p.2 * avg p.2)
    (hm.mul (havg.comp measurable_snd)) (μ.real univ) (fun p => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb p.1 p.2)).trans (hB p.2))]
  apply integral_congr_ae
  refine .of_forall fun q => ?_
  have hswap := bounded_integral_comm (μ := μ) (P := P) (fun p : X × Y => F q p.2 * F p.1 p.2)
    ((hm.comp (measurable_const.prodMk measurable_snd)).mul hm) 1 (fun p => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb _ _)).trans (hb _ _))
  change (∫ x, F q x * avg x ∂P) = ∫ r, ∫ x, F q x * F r x ∂P ∂μ
  refine Eq.trans ?_ hswap.symm
  simp only [avg, integral_const_mul]

set_option maxHeartbeats 1000000 in
private theorem rawPrefix_average_square {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {k : ℕ} (G : OriginalTree k) (s : Fin k)
    (f : Level → ℝ) (hf : Measurable f) (hb : ∀ q, |f q| ≤ 1) :
    (∫ y, (∫ q, f q * rawPrefixValue D G s q y ∂freeMeasure D)^2
      ∂rawLaw (physicalRow D) G.level G.tree) =
      ∫ x, (∫ q, f q * centeredSelf D q x ∂freeMeasure D)^2 ∂physicalLaw D := by
  let μ := freeMeasure D
  let R := rawLaw (physicalRow D) G.level G.tree
  let P := physicalLaw D
  let _ : IsFiniteMeasure μ := parisiFreeMeasure_finite _ _
  let _ : IsProbabilityMeasure R := rawLaw_probability D G
  let _ : IsProbabilityMeasure P := physicalLaw_probability D
  let F (q : Level) (y : RawSample D.N G.tree) := f q * rawPrefixValue D G s q y
  let H (q : Level) (x : Sample D) := f q * centeredSelf D q x
  have hF : Measurable (Function.uncurry F) := (hf.comp measurable_fst).mul (rawPrefixValue_measurable D G s)
  have hH : Measurable (Function.uncurry H) := (hf.comp measurable_fst).mul (centeredSelf_joint D)
  have hFb (q : Level) (y : RawSample D.N G.tree) : |F q y| ≤ 1 := by
    rw [show F q y = f q * rawPrefixValue D G s q y from rfl, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb q)).trans (rawPrefixValue_bound D G s q y)
  have hHb (q : Level) (y : Sample D) : |H q y| ≤ 1 := by
    rw [show H q y = f q * centeredSelf D q y from rfl, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb q)).trans (centeredSelf_bound D q y)
  change (∫ y, (∫ q, F q y ∂μ) ^ 2 ∂(R)) = ∫ x, (∫ q, H q x ∂μ) ^ 2 ∂(P)
  rw [average_square_formula μ R F hF hFb, average_square_formula μ P H hH hHb]
  apply integral_congr_ae
  refine .of_forall fun q => ?_
  apply integral_congr_ae
  refine .of_forall fun r => ?_
  let test (y : Route.IntactStemRecord D) :=
    (f q * (enteringSelf D q y.1.1.1 y.1.1.2 - expectedSelfOverlap D q)) *
      (f r * (enteringSelf D r y.1.1.1 y.2 - expectedSelfOverlap D r))
  have hTest : Measurable test :=
    (measurable_const.mul (((measurable_enteringSelf_uncurry D q).comp
      measurable_fst.fst).sub_const _)).mul
      (measurable_const.mul (((measurable_enteringSelf_uncurry D r).comp
        (measurable_fst.fst.fst.prodMk measurable_snd)).sub_const _))
  have hMap := Route.intactStemJointLaw domain G s (q := q) (o := q) (f := r) le_rfl
  calc
    _ = (∫ y, test y ∂(R.map (Route.intactStemRawRead D G s q q r))) :=
      (integral_map (measurable_intactStemRawRead D G s q q r).aemeasurable
        hTest.aestronglyMeasurable).symm
    _ = (∫ y, test y ∂(P.map (Route.intactStemPhysicalRead D q q r))) :=
      congrArg (fun μ => ∫ y, test y ∂μ) hMap
    _ = _ := by
      rw [integral_map (Route.measurable_intactStemPhysicalRead D q q r).aemeasurable
        hTest.aestronglyMeasurable]
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      simp only [test, Route.intactStemPhysicalRead, reservedPrefixReadPhysicalV4, H, centeredSelf]
      rw [enteringSelf_physicalLawForkEntrance D q x]
      rw [show (physicalLawForkEntrance D q x).1 = (physicalLawForkEntrance D r x).1 from rfl,
        enteringSelf_physicalLawForkEntrance D r x]

section
attribute [local irreducible] rawPrefixValue rawThermalValue canonicalMixed

set_option maxHeartbeats 1000000 in
private theorem canonicalMixed_prefix_price
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (hd : MomentTrial D) (hs : (D.N : ℝ)⁻¹ ≤ D.s)
    {B : ℝ} (hB : 0 ≤ B) (hBmin : (clockMass D.N D.β D.ρ)⁻¹ ≤ B)
    (hL : ∀ q ∈ freeSupport D, longitudinal D q ≤ B / cdf D q ^ 2)
    (z t : Level) :
    (∫ p in physicalInterior, |canonicalMixed D z t p| ∂freeMeasure D) ≤
      6 * Real.sqrt B * logSize D.N * Real.sqrt (physicalThermalSquare D z) := by
  let μ := freeMeasure D
  let G := mixedModelOriginal z t
  let P := rawLaw (physicalRow D) G.level G.tree
  let _ : IsFiniteMeasure μ := parisiFreeMeasure_finite _ _
  let _ : IsProbabilityMeasure P := rawLaw_probability D G
  let M := canonicalMixed D z t
  have hpt : Measurable (fun p : Level => (z,t,p)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hM : Measurable M := by
    have h := (canonicalMixed_measurable D).comp hpt
    simpa only [Function.comp_def, M] using h
  let f : Level → ℝ := physicalInterior.indicator (fun p => if 0 ≤ M p then 1 else -1)
  have hsign : Measurable (fun p : Level => if 0 ≤ M p then (1:ℝ) else -1) :=
    Measurable.ite (measurableSet_le measurable_const hM) measurable_const measurable_const
  have hf : Measurable f := hsign.indicator interior_measurable
  have hfb (p : Level) : |f p| ≤ 1 := by
    by_cases hp : p ∈ physicalInterior
    · by_cases hM : 0 ≤ M p <;> simp [f,hp,hM]
    · simp [f,hp]
  have hzero (p : Level) (hp : p ∉ physicalInterior) : f p = 0 := indicator_of_notMem hp _
  let F := rawPrefixValue D G 2
  let Z := rawThermalValue D G 0 1 z
  let A (y : RawSample D.N G.tree) := ∫ p, f p * F p y ∂μ
  have hm : Measurable (Function.uncurry F) := rawPrefixValue_measurable D G 2
  have hZ : Measurable Z := rawThermalValue_measurable D G 0 1 z
  have hZb : ∀ y, |Z y| ≤ 2 := rawThermalValue_bound D G 0 1 z
  have hF : Measurable (fun p : Level × RawSample D.N G.tree => f p.1 * F p.1 p.2) :=
    (hf.comp measurable_fst).mul hm
  have hAM : Measurable A := hF.stronglyMeasurable.integral_prod_left'.measurable
  have hA : MemLp A 2 P := by
    apply MemLp.of_bound hAM.aestronglyMeasurable (μ.real univ)
    refine .of_forall fun y => ?_
    change ‖∫ p, f p * F p y ∂μ‖ ≤ μ.real univ
    have hb : ∀ᵐ p ∂μ, ‖f p * F p y‖ ≤ (1 : ℝ) := .of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hfb p)).trans (rawPrefixValue_bound D G 2 p y)
    exact (norm_integral_le_of_norm_le_const hb).trans_eq (one_mul _)
  have hZLp : MemLp Z 2 P := MemLp.of_bound hZ.aestronglyMeasurable 2
    (.of_forall fun y => by simpa only [Real.norm_eq_abs] using hZb y)
  have he : (∫ p in physicalInterior, |M p| ∂μ) = ∫ y, A y * Z y ∂P := by
    rw [← integral_indicator interior_measurable]
    calc
      _ = ∫ p, f p * M p ∂μ := by
        apply integral_congr_ae
        refine .of_forall fun p => ?_
        by_cases hp : p ∈ physicalInterior
        · by_cases hn : 0 ≤ M p <;> simp [f,hp,hn,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
        · simp [f,hp]
      _ = ∫ p, ∫ y, (f p * F p y) * Z y ∂P ∂μ := by
        simp only [mul_assoc, integral_const_mul, M, canonicalMixed, nativeMixedMoment, F, Z, G, P]
      _ = ∫ y, A y * Z y ∂P := by
        rw [bounded_integral_comm (fun p : Level × RawSample D.N G.tree => (f p.1 * F p.1 p.2) * Z p.2)
          (((hf.comp measurable_fst).mul hm).mul (hZ.comp measurable_snd)) 2
          (fun p => by rw [abs_mul, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _)
            ((mul_le_of_le_one_left (abs_nonneg _) (hfb _)).trans (rawPrefixValue_bound D G 2 _ _))).trans (hZb _))]
        simp_rw [integral_mul_const]
        rfl
  rw [he]
  refine (le_abs_self _).trans ((absIntegralMul hA hZLp).trans ?_)
  have hEq := rawPrefix_average_square domain G 2 f hf hfb
  have hz : z = pairMeet G (0,1) := rfl
  rw [show (∫ y, (Z y) ^ 2 ∂(P)) = physicalThermalSquare D z from thermalRaw_second domain hd.2.2.1 G 0 1
    (by decide) hz, show (∫ y, (A y) ^ 2 ∂(P)) = _ from hEq]
  exact mul_le_mul_of_nonneg_right (prefix_integral_lp D hd hs f hf hfb hzero hB hBmin hL)
    (Real.sqrt_nonneg _)

end

private def nativeFieldPathsLocal : {d : ℕ} → FiniteTerminalGenealogy d → List (List FieldStep)
  | _, .leaf => [[]]
  | _, .advance T => [] :: (nativeFieldPathsLocal T).map (.advance :: ·)
  | _, .fork T U => [] :: ((nativeFieldPathsLocal T).map (.left :: ·) ++ (nativeFieldPathsLocal U).map (.right :: ·))

private theorem fieldPath_memLocal {d : ℕ} (T : FiniteTerminalGenealogy d) (p : List FieldStep) {j : ℕ}
    (h : fieldNodeDepth T p = some j) : p ∈ nativeFieldPathsLocal T := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => simp [nativeFieldPathsLocal]
    | cons head tail => cases head <;> simp [fieldNodeDepth] at h
  | advance T ih =>
    cases p with
    | nil => simp [nativeFieldPathsLocal]
    | cons head tail =>
      cases head <;> simp [fieldNodeDepth] at h
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨tail, ih tail h, rfl⟩)
  | fork T U ihT ihU =>
    cases p with
    | nil => simp [nativeFieldPathsLocal]
    | cons head tail =>
      cases head <;> simp [fieldNodeDepth] at h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map.mpr ⟨tail, ihT tail h, rfl⟩))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map.mpr ⟨tail, ihU tail h, rfl⟩))

private theorem appendVertexCard_leLocal {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (attachments : List (TreeAddress H.vertices)) (extra : List (Fin (A.after.vertices+1)))
    (h : OnlyAppendVertices A attachments extra) :
    A.after.vertices+1 ≤ H.vertices+1 + attachments.length + extra.length := by
  let old := Finset.univ.image A.keep.vertex
  let insertions := (attachments.map fun b => (A.keep.point b).1).toFinset
  let new := extra.toFinset
  have cover : (Finset.univ : Finset (Fin (A.after.vertices + 1))) ⊆ old ∪ insertions ∪ new := by
    intro i _
    rcases h i with ⟨j,e⟩ | ⟨b,hb,e⟩ | he
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _,e⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨b,hb,congrArg Prod.fst e⟩)))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr he)
  have ho : old.card ≤ H.vertices+1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin (H.vertices+1)))) (f := A.keep.vertex))
  have hi : insertions.card ≤ attachments.length := by
    simpa only [List.length_map] using (List.toFinset_card_le (attachments.map (fun b => (A.keep.point b).1)))
  have hn : new.card ≤ extra.length := extra.toFinset_card_le
  have hcard := Finset.card_le_card cover
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.trans ((Finset.card_union_le _ _).trans
    (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ho hi)) hn))

private theorem legalAppendVertex_leLocal {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geometry : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (hu : ReservedMoveLegalV4 D H u) : (u.apply A).after.vertices+1 ≤ H.vertices+1 + 4 := by
  cases u with
  | oldPair i j hij =>
    have hm := appendVertexCard_leLocal _ _ _ (geometry.1 i j hij).2.2.1
    simp only [List.length_nil,add_zero] at hm
    exact hm.trans (Nat.le_add_right _ _)
  | oldFresh i b =>
    obtain ⟨v, _, _, _, hV, _⟩ := geometry.2.1 i b hu
    have hm := appendVertexCard_leLocal _ _ _ hV
    simp only [List.length_singleton] at hm
    simp only [WithinMove.apply]
    omega
  | separate b c =>
    obtain ⟨v,w, _, _, _, _, _, hV, _⟩ := geometry.2.2.1 b c hu.1 hu.2
    have hm := appendVertexCard_leLocal _ _ _ hV
    simp only [List.length_cons,List.length_nil] at hm
    simp only [WithinMove.apply]
    omega
  | same b =>
    obtain ⟨v, _, _, _, _, hV, _⟩ := geometry.2.2.2.1 b hu
    have hm := appendVertexCard_leLocal _ _ _ hV
    simp only [List.length_cons,List.length_nil] at hm
    simp only [WithinMove.apply]
    omega
  | branch b w =>
    obtain ⟨v,z, _, _, _, _, _, _, _, _, hV, _⟩ := geometry.2.2.2.2.1 b w hu.1 hu.2.1 hu.2.2
    have hm := appendVertexCard_leLocal _ _ _ hV
    simp only [List.length_cons,List.length_nil] at hm
    simp only [WithinMove.apply]
    omega

private theorem singleForkBase_vertex_bound {q : Level} {H : HistoryTree 2}
    (h : IsSingleForkOriginal q H.original) : H.vertices + 1 ≤ 6 := by
  let paths := (nativeFieldPathsLocal H.original.tree).toFinset
  have onto : Function.Surjective (fun u : paths => (H.contraction.point u).1) := by
    intro i
    obtain ⟨p, j, hp, e⟩ := H.contraction.onto i
    exact ⟨⟨p, List.mem_toFinset.mpr (fieldPath_memLocal _ p hp)⟩, congrArg Prod.fst e⟩
  have n : H.vertices + 1 ≤ paths.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_surjective _ onto
  obtain ⟨hs, e⟩ := h
  have eq := congrArg (fun G : OriginalTree 2 => (nativeFieldPathsLocal G.tree).length) e
  have len : (nativeFieldPathsLocal H.original.tree).length ≤ 6 := by
    rw [eq]
    change (nativeFieldPathsLocal singleForkTree).length ≤ 6
    decide
  exact n.trans ((List.toFinset_card_le _).trans len)

private def HasSingleTrunk {n k : ℕ} (T : MarkedSkeleton n k) : Prop :=
  ∃ c, c ≠ 0 ∧ T.parent c = 0 ∧ ∀ i, i ≠ 0 → onAncestry T c i

private theorem rootChild_ancestor {n k : ℕ} (T : MarkedSkeleton n k) (i : Fin (n+1))
    (hi : i ≠ 0) : ∃ c, c ≠ 0 ∧ T.parent c = 0 ∧ onAncestry T c i := by
  have h : ∀ a : ℕ, ∀ j : Fin (n+1), j.val = a → j ≠ 0 →
      ∃ c, c ≠ 0 ∧ T.parent c = 0 ∧ onAncestry T c j := by
    intro a
    induction a using Nat.strong_induction_on with
    | h m ih =>
      intro j hj hne
      by_cases hp : T.parent j = 0
      · exact ⟨j, hne, hp, ancestry_refl T j⟩
      · have hlt : (T.parent j).val < m := hj ▸ (T.parentEarlier j hne).1
        obtain ⟨c, hc, hroot, ha⟩ := ih _ hlt _ rfl hp
        exact ⟨c, hc, hroot, ancestry_trans ha (ancestry_parent T j)⟩
  exact h _ _ rfl hi

private theorem rootChild_of_common_descendant {n k : ℕ} {T : MarkedSkeleton n k}
    {c i j : Fin (n+1)} (hc : T.parent c = 0) (hi : i ≠ 0)
    (hac : onAncestry T c j) (hai : onAncestry T i j) : onAncestry T c i := by
  rcases ancestry_comparable hac hai with h | h
  · exact h
  · by_cases he : i = c
    · rw [he]; exact ancestry_refl T _
    · have hz := ancestry_to_parent h he
      rw [hc] at hz
      obtain ⟨n, _, hn⟩ := hz
      rw [ascend_zero] at hn
      exact (hi hn.symm).elim

private theorem trunk_root_degree {n k : ℕ} {T : MarkedSkeleton n k}
    (h : HasSingleTrunk T) : outgoingCount T 0 = 1 := by
  obtain ⟨c, hc, hpc, ha⟩ := h
  have hchildren : Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = (0 : Fin (n+1))) = {c} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hp⟩
      by_contra hne
      have hx := ancestry_to_parent (ha j hj) (fun e => hne e.symm)
      rw [hp] at hx
      obtain ⟨n, _, hn⟩ := hx
      rw [ascend_zero] at hn
      exact hc hn.symm
    · rintro rfl
      exact ⟨hc, hpc⟩
  have ht : ∀ a : Fin k, T.terminal a ≠ 0 := by
    intro a h
    have ht := T.ends a
    rw [h, T.rootLevel] at ht
    exact zero_ne_one ht
  simp [outgoingCount, hchildren, ht]

private theorem injective_terminal_degree {n k : ℕ} {T : MarkedSkeleton n k}
    (ht : Function.Injective T.terminal) {i : Fin (n+1)} (hi : T.level i = 1) :
    outgoingCount T i = 1 := by
  obtain ⟨a, ha⟩ := T.occupied i hi
  have hchildren : Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hne, hp⟩ := (Finset.mem_filter.mp hj).2
    have h := (T.parentEarlier j hne).2
    rw [hp, hi] at h
    exact (not_lt_of_ge (T.level j).property.2) h
  have hterm : Finset.univ.filter (fun j => T.terminal j = i) = {a} := by
    ext b
    simp [← ha, ht.eq_iff]
  simp [outgoingCount, hchildren, hterm]

private theorem testedVertex_ancestors {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    onAncestry H.skeleton (H.testedVertex (i,j)) (H.skeleton.terminal i) ∧
      onAncestry H.skeleton (H.testedVertex (i,j)) (H.skeleton.terminal j) := by
  have hl := testedVertex_ancestryV11 H i j
  obtain ⟨s, hs⟩ := (Subdivision.commonFieldPath_geometryV7 H.original.tree (H.original.labels i)
    (H.original.labels j)).2.2
  have h := contractionAncestry H.contraction _ s
    (hs.symm ▸ Marked.fieldNodeDepth_terminalNode H.original.tree (H.original.labels j))
  rw [hs, H.contraction.terminals] at h
  exact ⟨hl, h⟩

private theorem pairMeet_mem_interior {k : ℕ} (H : HistoryTree k)
    (hs : HasSingleTrunk H.skeleton) (ht : Function.Injective H.skeleton.terminal)
    (i j : Fin k) (hij : i ≠ j) : pairMeet H.original (i,j) ∈ physicalInterior := by
  obtain ⟨c, hc, _, hAnc⟩ := hs
  have hne (a : Fin k) : H.skeleton.terminal a ≠ 0 := by
    intro ha
    have h := H.skeleton.ends a
    rw [ha, H.skeleton.rootLevel] at h
    exact zero_ne_one h
  have hcpos : (0 : Level) < H.skeleton.level c := level_ne_zero hc
  have hMeet : 0 < pairMeet H.original (i,j) := by
    change 0 < meetLevel H.original.level (H.original.labels i) (H.original.labels j)
    rw [sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ i j]
    unfold addressMeet
    split
    · rw [min_self]; exact zero_lt_one
    split
    · exact zero_lt_one
    split
    · exact zero_lt_one
    let common : Set ℝ := {r | ∃ a, onAncestry H.skeleton a (H.skeleton.terminal i) ∧
      onAncestry H.skeleton a (H.skeleton.terminal j) ∧ r = (H.skeleton.level a : ℝ)}
    have hm : (H.skeleton.level c : ℝ) ∈ common := ⟨c, hAnc _ (hne i), hAnc _ (hne j), rfl⟩
    have hTop : ∀ x ∈ common, x ≤ (1 : ℝ) := by
      rintro _ ⟨a, _, _, rfl⟩
      exact (H.skeleton.level a).property.2
    have hs := le_csSup (show BddAbove common from ⟨1, hTop⟩) hm
    change 0 < projIcc 0 1 (by norm_num) (sSup common)
    rw [projIcc_of_mem _ ⟨(H.skeleton.level c).property.1.trans hs, csSup_le ⟨_, hm⟩ hTop⟩]
    exact (show (0 : ℝ) < (H.skeleton.level c : ℝ) from hcpos).trans_le hs
  refine ⟨hMeet, ?_⟩
  have hLvl := testedVertex_hasLevelV11 H i j
  obtain ⟨hi, hj⟩ := testedVertex_ancestors H i j
  apply lt_of_le_of_ne (pairMeet H.original (i,j)).property.2
  intro he
  have hEq (a : Fin k) (ha : onAncestry H.skeleton (H.testedVertex (i,j)) (H.skeleton.terminal a)) :
      H.testedVertex (i,j) = H.skeleton.terminal a := by
    by_contra hne
    have ht := ancestry_level_lt ha hne
    rw [hLvl, H.skeleton.ends] at ht
    exact ht.ne (Subtype.ext he)
  exact hij (ht ((hEq i hi).symm.trans (hEq j hj)))

private theorem terminal_has_ancestor {n k : ℕ} (T : MarkedSkeleton n k) (i : Fin (n+1)) :
    ∃ a, onAncestry T i (T.terminal a) := by
  have walk (m : ℕ) : ∀ j : Fin (n+1), n - j.val = m →
      ∃ a, onAncestry T j (T.terminal a) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hj
      obtain he | hl := eq_or_lt_of_le (T.level j).property.2
      · obtain ⟨a, rfl⟩ := T.occupied j (Subtype.ext he)
        exact ⟨a, ancestry_refl T _⟩
      · obtain ⟨child, hc, hp⟩ := T.continues j hl
        have hLater : j.val < child.val := hp ▸ (T.parentEarlier child hc).1
        obtain ⟨a, ha⟩ := ih (n - child.val) (by omega) child rfl
        exact ⟨a, ancestry_trans (hp ▸ ancestry_parent T child) ha⟩
  exact walk _ i rfl

private def GoodCreationRank (D : Trial) (w : ℝ) : Prop :=
  w ∈ Ioo 0 (1-D.s) ∧ freeQuantile D w ∈ freeSupport D ∧
    freeQuantile D w ∈ physicalInterior

private structure TrackedHistory (D : Trial) (q : Level) {k : ℕ}
    (H : HistoryTree k) (rs : List ℝ) : Prop where
  trunk : HasSingleTrunk H.skeleton
  terminal : Function.Injective H.skeleton.terminal
  hasMark : ∀ i, H.skeleton.level i ∈ physicalInterior → ∃ m ∈ H.marks, m.vertex = i
  marks : ∀ m ∈ H.marks, match m.rank with
    | none => H.skeleton.level m.vertex = q
    | some w => w ∈ rs ∧ GoodCreationRank D w ∧ H.skeleton.level m.vertex = freeQuantile D w

private theorem singleForkBase_tracked (D : Trial) (q : Level) (hq : q ∈ physicalInterior)
    (H : HistoryTree 2) (h : IsSingleForkOriginal q H.original)
    (hmark : NamedOriginalFork H 0 [.advance]) (hnext : H.nextMark = 1) : TrackedHistory D q H [] := by
  obtain ⟨hs, hG⟩ := h
  obtain ⟨m, hm, hname, hrank, hpoint⟩ := hmark
  let c := H.testedVertex (0,1)
  have hpath : commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 1) =
      [.advance] :=
    congrArg (fun G : OriginalTree 2 => commonFieldPath G.tree (G.labels 0) (G.labels 1)) hG
  have hcm : c = m.vertex := by
    change (H.contraction.point
      (commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 1))).1 = _
    rw [hpath]
    exact congrArg Prod.fst hpoint
  have hcq : H.skeleton.level c = q :=
    (testedVertex_hasLevelV11 H 0 1).trans
      (congrArg (fun G : OriginalTree 2 => pairMeet G (0,1)) hG)
  have hca (a : Fin 2) : onAncestry H.skeleton c (H.skeleton.terminal a) := by
    obtain ⟨ha,hb⟩ := testedVertex_ancestors H 0 1
    fin_cases a
    · exact ha
    · exact hb
  have hc₀ : c ≠ 0 := by
    intro h0
    rw [h0, H.skeleton.rootLevel] at hcq
    exact hq.1.ne (congrArg Subtype.val hcq)
  obtain ⟨r, hr, hroot, hrAnc⟩ := rootChild_ancestor H.skeleton c hc₀
  have hInteriorLevel (i : Fin (H.vertices+1)) (hi : H.skeleton.level i ∈ physicalInterior) :
      H.skeleton.level i = q := by
    obtain ⟨p, d, hd, hp⟩ := H.contraction.onto i
    have hL := (H.contraction.location p d hd).2
    rw [hp] at hL
    change H.skeleton.level i = H.original.level d at hL
    rw [hG] at hL
    change H.skeleton.level i = singleForkSchedule q d at hL
    cases d with
    | zero =>
        exact (hi.2.ne (congrArg Subtype.val hL)).elim
    | succ d =>
        cases d with
        | zero => exact hL
        | succ d =>
            exact (hi.1.ne (congrArg Subtype.val hL).symm).elim
  refine ⟨⟨r, hr, hroot, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, ha⟩ := terminal_has_ancestor H.skeleton i
    exact rootChild_of_common_descendant hroot hi (ancestry_trans hrAnc (hca a)) ha
  · have hne : H.skeleton.terminal 0 ≠ H.skeleton.terminal 1 := by
      intro he
      have hmeet := sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ 0 1
      have hq' : pairMeet H.original (0,1) = q :=
        congrArg (fun G : OriginalTree 2 => pairMeet G (0,1)) hG
      change pairMeet H.original (0,1) = _ at hmeet
      rw [hq', addressMeet, ite_eq_left he, min_self] at hmeet
      exact hq.2.ne (congrArg Subtype.val hmeet)
    intro a b he
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hne he).elim
    · exact (hne he.symm).elim
    · rfl
  · intro i hi
    obtain ⟨a, ha⟩ := terminal_has_ancestor H.skeleton i
    have hci := reservedSameAncestorLevelV11 (hca a) ha (hcq.trans (hInteriorLevel i hi).symm)
    exact ⟨m, hm, hcm.symm.trans hci⟩
  · intro j hj
    have hn := H.marksBelow j hj
    rw [hnext] at hn
    have hE := H.marksNamed j hj m hm (by omega)
    subst j
    rw [hrank, ← hcm]
    exact hcq

private def GoodForkAddress (D : Trial) {n k : ℕ} (T : MarkedSkeleton n k)
    (a : AddressChoice n) : Prop :=
  legalChoice D T a ∧ (choiceAddress D T a).2 ∈ physicalInterior ∧
    ∀ w ∈ choiceRanks a, GoodCreationRank D w

private theorem GoodForkAddress.legal {D : Trial} {n k : ℕ} {T : MarkedSkeleton n k}
    {a : AddressChoice n} (h : GoodForkAddress D T a) :
    legalAddress T (choiceAddress D T a) := by
  cases a
  · exact Or.inl rfl
  · exact h.1.2

private theorem goodCreationRank_ae (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) : ∀ᵐ w ∂freeRanks D.s, GoodCreationRank D w := by
  have hMap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hm : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  have hS : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ∈ freeSupport D :=
    ae_of_ae_map hm.aemeasurable (hMap.symm ▸ Measure.support_mem_ae)
  have h0 : ∀ᵐ z ∂freeMeasure D, z ≠ 0 :=
    ae_iff.mpr (by simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      free_measure_atom_zero D clock mass 0)
  have h0' := ae_of_ae_map hm.aemeasurable (hMap.symm ▸ h0)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 (1-D.s))
    measurableSet_Ioo, hS, h0'] with w hw hs hne
  have htop : freeQuantile D w ≠ 1 := fun h => clock.1.2 (h ▸ hs)
  refine ⟨hw, hs, ?_, ?_⟩
  · exact lt_of_le_of_ne (freeQuantile D w).property.1 (fun h => hne (Subtype.ext h.symm))
  · exact lt_of_le_of_ne (freeQuantile D w).property.2 (fun h => htop (Subtype.ext h))

private def GoodForkMove (D : Trial) {k : ℕ} (H : HistoryTree k) :
    WithinMove H.vertices k → Prop
  | .oldPair _ _ _ => True
  | .oldFresh _ a | .same a => GoodForkAddress D H.skeleton a
  | .separate a b => GoodForkAddress D H.skeleton a ∧ GoodForkAddress D H.skeleton b
  | .branch a w => GoodForkAddress D H.skeleton a ∧ GoodCreationRank D w ∧
      (choiceAddress D H.skeleton a).2 < freeQuantile D w

private theorem freshExit_below {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {v : Fin (U.after.vertices+1)} {a : Fin U.arity} (h : FreshExit U v a)
    (hv : U.after.skeleton.level v < 1) :
    onAncestry U.after.skeleton v (U.after.skeleton.terminal a) ∧
      OutsideOld U (U.after.skeleton.terminal a) := by
  have hh := h.2
  simp only [ite_eq_right hv.ne] at hh
  exact ⟨hh.2.1 ▸ ancestry_parent _ _, hh.2.2⟩

private theorem append_terminal_inj {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    (hi : Function.Injective H.skeleton.terminal)
    (hO : ∀ a, (∀ j, U.keep.spin j ≠ a) → OutsideOld U (U.after.skeleton.terminal a))
    (hN : (∀ j, U.keep.spin j ≠ U.first) → (∀ j, U.keep.spin j ≠ U.second) →
      U.after.skeleton.terminal U.first ≠ U.after.skeleton.terminal U.second) :
    Function.Injective U.after.skeleton.terminal := by
  have outside (a b : Fin U.arity) (hb : ∀ j, U.keep.spin j ≠ b) (i : Fin k)
      (hi' : U.keep.spin i = a) (h : U.after.skeleton.terminal a = U.after.skeleton.terminal b) :
      False := by
    apply hO b hb (H.skeleton.terminal i, H.skeleton.level (H.skeleton.terminal i)) (Or.inl rfl)
    rw [← h, ← hi', ← U.keep.terminals]
    exact U.keep.keep_vertex _
  intro a b he
  by_cases ha : ∃ i, U.keep.spin i = a
  · obtain ⟨i, h⟩ := ha
    by_cases hb : ∃ j, U.keep.spin j = b
    · obtain ⟨j, hj⟩ := hb
      have hh : U.keep.vertex (H.skeleton.terminal i) = U.keep.vertex (H.skeleton.terminal j) := by
        rw [U.keep.terminals, U.keep.terminals, h, hj, he]
      have hkey := congrArg U.after.vertexKey hh
      rw [U.keep.vertex_key, U.keep.vertex_key] at hkey
      exact h.symm.trans ((congrArg U.keep.spin (hi (H.vertexKeyInjective hkey))).trans hj)
    · exact (outside a b (not_exists.mp hb) i h he).elim
  · by_cases hb : ∃ j, U.keep.spin j = b
    · obtain ⟨j, hj⟩ := hb
      exact (outside b a (not_exists.mp ha) j hj he.symm).elim
    · rcases (U.exhaustive a).resolve_left ha with rfl | rfl <;>
        rcases (U.exhaustive b).resolve_left hb with rfl | rfl
      · rfl
      · exact (hN (not_exists.mp ha) (not_exists.mp hb) he).elim
      · exact (hN (not_exists.mp hb) (not_exists.mp ha) he.symm).elim
      · rfl

private theorem exitPair_terminal_inj {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    (hT : Function.Injective H.skeleton.terminal)
    {a b : Fin (U.after.vertices+1)} (ha : FreshExit U a U.first) (hb : FreshExit U b U.second)
    (h₁ : U.after.skeleton.level a < 1) (h₂ : U.after.skeleton.level b < 1)
    (hd : DistinctExitFields U a b) : Function.Injective U.after.skeleton.terminal := by
  apply append_terminal_inj U hT ?_ (fun _ _ h => h₁.ne (hd h).2)
  intro l hl
  rcases (U.exhaustive l).resolve_left (fun ⟨j,h⟩ => hl j h) with rfl | rfl
  · exact (freshExit_below ha h₁).2
  · exact (freshExit_below hb h₂).2

private def AppendAttachment {D : Trial} {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    (a : AddressChoice H.vertices) : Prop :=
  GoodForkAddress D H.skeleton a ∧
    ∃ v, Located U (choiceAddress D H.skeleton a) v ∧
      ((∃ i, U.keep.vertex i = v) ∨ ∃ m ∈ U.after.marks, m.vertex = v)

private theorem appendAttachment_of_mark {D : Trial} {k : ℕ} {H : HistoryTree k}
    {U : AddressedAppend H} {a : AddressChoice H.vertices} (hg : GoodForkAddress D H.skeleton a)
    {v : Fin (U.after.vertices+1)} (hl : Located U (choiceAddress D H.skeleton a) v)
    {extra : List (HistoryMark U.after.vertices)} (hm : AppendMarks U extra) (n : ℕ)
    (hMem : ∀ m ∈ newChoiceMark n v a, m ∈ extra) :
    AppendAttachment (D := D) U a := by
  refine ⟨hg, v, hl, ?_⟩
  rcases a with i | ⟨i,w⟩
  · exact Or.inl ⟨i, located_unique (U.keep.keep_vertex i) hl⟩
  · right
    refine ⟨⟨n, some w, v⟩, ?_, rfl⟩
    rw [hm.2]
    exact List.mem_append_right _ (hMem _ (by simp [newChoiceMark]))

private theorem newChoiceMark_valid {D : Trial} {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a : AddressChoice H.vertices} (hg : GoodForkAddress D H.skeleton a)
    {v : Fin (U.after.vertices+1)} (hl : Located U (choiceAddress D H.skeleton a) v) (n : ℕ)
    (m : HistoryMark U.after.vertices) (hm : m ∈ newChoiceMark n v a) :
    ∃ w ∈ choiceRanks a, m.rank = some w ∧ GoodCreationRank D w ∧
      U.after.skeleton.level m.vertex = freeQuantile D w := by
  rcases a with i | ⟨i,w⟩
  · simp [newChoiceMark] at hm
  · simp only [newChoiceMark, List.mem_singleton] at hm
    subst m
    have hw : w ∈ choiceRanks (.inr (i,w)) := by simp [choiceRanks]
    exact ⟨w, hw, rfl, hg.2.2 w hw, located_time hg.legal hl⟩

private def AppendExtra {D : Trial} {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    (attach : List (AddressChoice H.vertices)) (i : Fin (U.after.vertices+1)) : Prop :=
  (∃ a ∈ attach, ∃ v, Located U (choiceAddress D H.skeleton a) v ∧
    onAncestry U.after.skeleton v i) ∧
  (U.after.skeleton.level i = 1 ∨ ∃ m ∈ U.after.marks, m.vertex = i)

private theorem appendExtra_exit {D : Trial} {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {attach : List (AddressChoice H.vertices)} {a : AddressChoice H.vertices} (ha : a ∈ attach)
    {v : Fin (U.after.vertices+1)} (hl : Located U (choiceAddress D H.skeleton a) v)
    {l : Fin U.arity} (hF : FreshExit U v l) (hv : U.after.skeleton.level v < 1) :
    AppendExtra (D := D) U attach (U.after.skeleton.terminal l) :=
  ⟨⟨a, ha, v, hl, (freshExit_below hF hv).1⟩, Or.inl (U.after.skeleton.ends l)⟩

set_option maxHeartbeats 350000 in
private theorem tracked_append {D : Trial} {q : Level} {k : ℕ} {H : HistoryTree k}
    {rs : List ℝ} (h : TrackedHistory D q H rs) (U : AddressedAppend H)
    (attach : List (AddressChoice H.vertices)) (extraV : List (Fin (U.after.vertices+1)))
    (newRanks : List ℝ) (newMarks : List (HistoryMark U.after.vertices))
    (hOnly : OnlyAppendVertices U (attach.map (choiceAddress D H.skeleton)) extraV)
    (hAtt : ∀ a ∈ attach, AppendAttachment (D := D) U a)
    (hExtra : ∀ i ∈ extraV, AppendExtra (D := D) U attach i)
    (hTerm : Function.Injective U.after.skeleton.terminal)
    (hMarks : AppendMarks U newMarks)
    (hValid : ∀ m ∈ newMarks, ∃ w ∈ newRanks, m.rank = some w ∧ GoodCreationRank D w ∧
      U.after.skeleton.level m.vertex = freeQuantile D w) :
    TrackedHistory D q U.after (rs ++ newRanks) := by
  obtain ⟨c, hc, _, hAnc⟩ := h.trunk
  have hkc : U.keep.vertex c ≠ 0 := by
    intro he
    have hl := keep_level U.keep c
    rw [he, U.after.skeleton.rootLevel] at hl
    exact (level_ne_zero hc).ne' hl.symm
  obtain ⟨r, hr, hrRoot, hrAnc⟩ := rootChild_ancestor U.after.skeleton (U.keep.vertex c) hkc
  have hKeep (i : Fin (H.vertices+1)) (hi : i ≠ 0) :
      onAncestry U.after.skeleton r (U.keep.vertex i) := by
    apply ancestry_trans hrAnc
    exact (located_ancestry (Or.inl rfl) (Or.inl rfl) (U.keep.keep_vertex c)
      (U.keep.keep_vertex i)).2 ⟨hAnc i hi, ancestry_level_le (hAnc i hi)⟩
  have hLoc {a : AddressChoice H.vertices} {i : Fin (U.after.vertices+1)}
      (hg : GoodForkAddress D H.skeleton a) (hl : Located U (choiceAddress D H.skeleton a) i) :
      onAncestry U.after.skeleton r i := by
    let b := choiceAddress D H.skeleton a
    have hb := hg.legal
    have hn : b.1 ≠ 0 := by
      intro he
      have hlevel := legal_le_level hb
      rw [he, H.skeleton.rootLevel] at hlevel
      exact (not_lt_of_ge hlevel) hg.2.1.1
    have hi : i ≠ 0 := by
      intro he
      have hlevel := located_time hb hl
      rw [he, U.after.skeleton.rootLevel] at hlevel
      exact hg.2.1.1.ne (congrArg Subtype.val hlevel)
    apply rootChild_of_common_descendant hrRoot hi (hKeep b.1 hn)
    exact (located_ancestry hb (Or.inl rfl) hl (U.keep.keep_vertex b.1)).2
      ⟨ancestry_refl _ _, legal_le_level hb⟩
  refine ⟨⟨r, hr, hrRoot, ?_⟩, hTerm, ?_, ?_⟩
  · intro i hi
    rcases hOnly i with ⟨j, rfl⟩ | ⟨b, hb, hl⟩ | he
    · apply hKeep j
      intro he
      exact hi (he.symm ▸ keep_root U.keep)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact hLoc (hAtt a ha).1 hl
    · obtain ⟨⟨a, ha, v, hl, hv⟩, _⟩ := hExtra i he
      exact ancestry_trans (hLoc (hAtt a ha).1 hl) hv
  · have hOld (j : Fin (H.vertices+1)) (hj : U.after.skeleton.level (U.keep.vertex j) ∈ physicalInterior) :
        ∃ m ∈ U.after.marks, m.vertex = U.keep.vertex j := by
        have hh := h.hasMark j ((keep_level U.keep j) ▸ hj)
        obtain ⟨m, hm, hEq⟩ := hh
        refine ⟨⟨m.name, m.rank, U.keep.vertex m.vertex⟩, ?_, congrArg U.keep.vertex hEq⟩
        rw [hMarks.2]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
    intro i hi
    rcases hOnly i with ⟨j, rfl⟩ | ⟨b, hb, hl⟩ | he
    · exact hOld j hi
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      obtain ⟨_, v, hv, hmark⟩ := hAtt a ha
      have hi' := located_unique hl hv
      subst v
      rcases hmark with ⟨j, rfl⟩ | hs
      · exact hOld j hi
      · exact hs
    · rcases (hExtra i he).2 with hh | hs
      · exact (hi.2.ne (congrArg Subtype.val hh)).elim
      · exact hs
  · intro m hm
    rw [hMarks.2, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      have hm := h.marks p hp
      rcases hRank : p.rank with _ | w
      · simpa only [hRank, keep_level] using hm
      · obtain ⟨hw, hg, ht⟩ := (show w ∈ rs ∧ GoodCreationRank D w ∧
          H.skeleton.level p.vertex = freeQuantile D w by simpa only [hRank] using hm)
        simpa only [hRank, keep_level] using And.intro (List.mem_append_left newRanks hw) (And.intro hg ht)
    · obtain ⟨w, hw, hr, hg, hq⟩ := hValid m hm
      rw [hr]
      exact ⟨List.mem_append_right _ hw, hg, hq⟩

set_option maxHeartbeats 850000 in
private theorem tracked_move {D : Trial} {q : Level} {k : ℕ} {H : HistoryTree k}
    {rs : List ℝ} (h : TrackedHistory D q H rs) (A : AddressedSource D H)
    (geom : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (hu : GoodForkMove D H u) :
    TrackedHistory D q (u.apply A).after (rs ++ u.creationRanks) := by
  cases u with
  | oldPair i j ne =>
      let U := A.oldPair i j ne
      obtain ⟨h₁, h₂, hOnly, hMarks⟩ := geom.1 i j ne
      have hTerm : Function.Injective U.after.skeleton.terminal := by
        apply append_terminal_inj U h.terminal
        · intro a ha
          rcases U.exhaustive a with ⟨l, e⟩ | e | e
          · exact (ha l e).elim
          · exact (ha i (h₁.symm.trans e.symm)).elim
          · exact (ha j (h₂.symm.trans e.symm)).elim
        · intro hf _
          exact (hf i h₁.symm).elim
      exact tracked_append h U [] [] [] [] hOnly (by simp) (by simp) hTerm hMarks (by simp)
  | oldFresh i a =>
      let U := A.oldFresh i a
      have ha : GoodForkAddress D H.skeleton a := hu
      obtain ⟨v, hv, h₁, hf, hOnly, hm⟩ := geom.2.1 i a ha.1
      have hc : U.after.skeleton.level v < 1 := (located_time ha.legal hv).symm ▸ ha.2.1.2
      have hTerm : Function.Injective U.after.skeleton.terminal := by
        apply append_terminal_inj U h.terminal
        · intro l hl
          rcases (U.exhaustive l).resolve_left (fun ⟨j,he⟩ => hl j he) with he | rfl
          · exact (hl i (h₁.symm.trans he.symm)).elim
          · exact (freshExit_below hf hc).2
        · intro ht _
          exact (ht i h₁.symm).elim
      refine tracked_append h U [a] [U.after.skeleton.terminal U.second] (choiceRanks a)
        (newChoiceMark H.nextMark v a) hOnly ?_ ?_ hTerm hm (newChoiceMark_valid ha hv _)
      · intro b hb
        obtain rfl := List.mem_singleton.mp hb
        exact appendAttachment_of_mark ha hv hm _ (fun _ h => h)
      · intro z hz
        obtain rfl := List.mem_singleton.mp hz
        exact appendExtra_exit (by simp) hv hf hc
  | separate a b =>
      let U := A.separate a b
      obtain ⟨ha, hb⟩ := (show GoodForkAddress D H.skeleton a ∧ GoodForkAddress D H.skeleton b from hu)
      obtain ⟨v, w, hv, hw, hf, hg, hd, hOnly, hm⟩ := geom.2.2.1 a b ha.1 hb.1
      have hc : U.after.skeleton.level v < 1 := (located_time ha.legal hv).symm ▸ ha.2.1.2
      have he : U.after.skeleton.level w < 1 := (located_time hb.legal hw).symm ▸ hb.2.1.2
      refine tracked_append h U [a,b] [U.after.skeleton.terminal U.first, U.after.skeleton.terminal U.second]
        (choiceRanks a ++ choiceRanks b)
        (newChoiceMark H.nextMark v a ++ newChoiceMark (H.nextMark+1) w b)
        hOnly ?_ ?_ (exitPair_terminal_inj h.terminal hf hg hc he hd) hm ?_
      · intro a' ha'
        rcases (show a' = a ∨ a' = b by simpa using ha') with rfl | rfl
        · exact appendAttachment_of_mark ha hv hm _ (fun _ => List.mem_append_left _)
        · exact appendAttachment_of_mark hb hw hm _ (fun _ => List.mem_append_right _)
      · intro i hi
        rcases (show i = _ ∨ i = _ by simpa using hi) with rfl | rfl
        · exact appendExtra_exit (by simp) hv hf hc
        · exact appendExtra_exit (by simp) hw hg he
      · intro m hM
        rcases List.mem_append.mp hM with hM | hM
        · obtain ⟨r, hr, hx⟩ := newChoiceMark_valid ha hv _ m hM
          exact ⟨r, List.mem_append_left _ hr, hx⟩
        · obtain ⟨r, hr, hx⟩ := newChoiceMark_valid hb hw _ m hM
          exact ⟨r, List.mem_append_right _ hr, hx⟩
  | same a =>
      let U := A.same a
      have ha : GoodForkAddress D H.skeleton a := hu
      obtain ⟨v, hv, hf, hg, hd, hOnly, hm⟩ := geom.2.2.2.1 a ha.1
      have hc : U.after.skeleton.level v < 1 := (located_time ha.legal hv).symm ▸ ha.2.1.2
      refine tracked_append h U [a] [U.after.skeleton.terminal U.first, U.after.skeleton.terminal U.second]
        (choiceRanks a) (newChoiceMark H.nextMark v a)
        hOnly ?_ ?_ (exitPair_terminal_inj h.terminal hf hg hc hc hd) hm (newChoiceMark_valid ha hv _)
      · intro b hb
        obtain rfl := List.mem_singleton.mp hb
        exact appendAttachment_of_mark ha hv hm _ (fun _ h => h)
      · intro i hi
        rcases (show i = _ ∨ i = _ by simpa using hi) with rfl | rfl
        · exact appendExtra_exit (by simp) hv hf hc
        · exact appendExtra_exit (by simp) hv hg hc
  | branch a r =>
      let U := A.branch a r
      obtain ⟨ha, hr, hl⟩ := (show GoodForkAddress D H.skeleton a ∧ GoodCreationRank D r ∧
        (choiceAddress D H.skeleton a).2 < freeQuantile D r from hu)
      obtain ⟨v, z, hv, _, hLevel, _, hp, hf, hg, hd, hOnly, hm⟩ :=
        geom.2.2.2.2.1 a r ha.1 hr.1 hl
      have hc : U.after.skeleton.level z < 1 := hLevel.symm ▸ hr.2.2.2
      have hvz : onAncestry U.after.skeleton v z := hp ▸ ancestry_parent U.after.skeleton z
      refine tracked_append h U [a] [z, U.after.skeleton.terminal U.first, U.after.skeleton.terminal U.second]
        (choiceRanks a ++ [r]) (newChoiceMark H.nextMark v a ++ [⟨H.nextMark+1, some r, z⟩])
        hOnly ?_ ?_ (exitPair_terminal_inj h.terminal hf hg hc hc hd) hm ?_
      · intro b hb
        obtain rfl := List.mem_singleton.mp hb
        exact appendAttachment_of_mark ha hv hm _ (fun _ => List.mem_append_left _)
      · intro i hi
        rcases (show i = z ∨ i = U.after.skeleton.terminal U.first ∨
            i = U.after.skeleton.terminal U.second by simpa using hi) with hZ | hZ | hZ
        · rw [hZ]
          refine ⟨⟨a, by simp, v, hv, hvz⟩, Or.inr ⟨⟨H.nextMark+1, some r, z⟩, ?_, rfl⟩⟩
          rw [hm.2]
          exact List.mem_append_right _ (by simp)
        · rw [hZ]
          exact ⟨⟨a, by simp, v, hv, ancestry_trans hvz (freshExit_below hf hc).1⟩,
            Or.inl (U.after.skeleton.ends U.first)⟩
        · rw [hZ]
          exact ⟨⟨a, by simp, v, hv, ancestry_trans hvz (freshExit_below hg hc).1⟩,
            Or.inl (U.after.skeleton.ends U.second)⟩
      · intro m hM
        rcases List.mem_append.mp hM with hM | hM
        · obtain ⟨w, hw, hx⟩ := newChoiceMark_valid ha hv _ m hM
          exact ⟨w, List.mem_append_left _ hw, hx⟩
        · obtain rfl := List.mem_singleton.mp hM
          exact ⟨r, List.mem_append_right _ (by simp), rfl, hr, hLevel⟩

private theorem tracked_testedPair {D : Trial} {q : Level} {k : ℕ} {H : HistoryTree k}
    {rs : List ℝ} (h : TrackedHistory D q H rs) (ab : Fin k × Fin k) (hne : ab.1 ≠ ab.2) :
    atOriginalTag H ab q ∨
      ∃ w ∈ rs, GoodCreationRank D w ∧ pairMeet H.original ab = freeQuantile D w ∧
        isDrawn (H.testedOrigin ab) = true := by
  rcases ab with ⟨i,j⟩
  let t := H.testedVertex (i,j)
  have hLvl : H.skeleton.level t = pairMeet H.original (i,j) := testedVertex_hasLevelV11 H i j
  have hI : H.skeleton.level t ∈ physicalInterior :=
    hLvl ▸ pairMeet_mem_interior H h.trunk h.terminal i j hne
  obtain ⟨m, hm, hv⟩ := h.hasMark t hI
  have hv' : decide (m.vertex = t) = true := decide_eq_true hv
  cases hFind : H.marks.find? (fun M => decide (M.vertex = t)) with
  | none =>
      exact (((List.find?_eq_none.mp hFind) m hm) hv').elim
  | some p =>
      have hp := List.mem_of_find?_eq_some hFind
      have hx : p.vertex = t := of_decide_eq_true
        (List.find?_some (p := fun M : HistoryMark H.vertices => decide (M.vertex = t)) hFind)
      have ho : H.testedOrigin (i,j) = (match p.rank with
        | none => if p.name = 0 then TestedOrigin.earlier else TestedOrigin.later
        | some w => TestedOrigin.drawn p.name w) := by
          unfold HistoryTree.testedOrigin
          change (match H.marks.find? (fun M => decide (M.vertex = t)) with
            | none => TestedOrigin.unmarked
            | some P => _) = _
          rw [hFind]
          cases hr : p.rank <;> simp [hr]
      have hSpec := h.marks p hp
      cases hr : p.rank with
      | none =>
          left
          refine ⟨?_, ?_⟩
          · rwa [hr, hx, hLvl] at hSpec
          · rw [ho, hr]
            split_ifs <;> simp
      | some w =>
          right
          obtain ⟨hw, hgood, hq⟩ := (show w ∈ rs ∧ GoodCreationRank D w ∧
            H.skeleton.level p.vertex = freeQuantile D w by simpa only [hr] using hSpec)
          rw [hx, hLvl] at hq
          exact ⟨w, hw, hgood, hq, by simp [ho, hr, isDrawn]⟩

private theorem tracked_summand_selected {D : Trial} {q : Level} (A : ConnectedAppends D 2)
    (u : A.FirstChoice) (v : A.SecondChoice u)
    (h : TrackedHistory D q (v.apply (A.second u)).after (u.creationRanks ++ v.creationRanks)) :
    let X := A.summand u v
    ¬(singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X) →
    ∃ w ∈ u.creationRanks ++ v.creationRanks,
      w ∈ Ioo 0 (1-D.s) ∧ freeQuantile D w ∈ freeSupport D ∧
      ((pairMeet X.history.original X.first = q ∧
        pairMeet X.history.original X.second = freeQuantile D w) ∨
       (pairMeet X.history.original X.second = q ∧
        pairMeet X.history.original X.first = freeQuantile D w)) := by
  let X := A.summand u v
  dsimp only
  intro hm
  change ¬(singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X) at hm
  have hne₁ : X.first.1 ≠ X.first.2 :=
    fun e => (u.apply A.first).distinct ((v.apply (A.second u)).keep.spin_injective e)
  have hne₂ : X.second.1 ≠ X.second.2 := (v.apply (A.second u)).distinct
  rcases tracked_testedPair h X.first hne₁ with ho | ⟨w, hw, hg, hl, hd⟩ <;>
    rcases tracked_testedPair h X.second hne₂ with ho' | ⟨r, hr, hg', hl', hd'⟩
  · exact (hm (Or.inr ⟨ho, ho'⟩)).elim
  · exact ⟨r, hr, hg'.1, hg'.2.1, Or.inl ⟨ho.1, hl'⟩⟩
  · exact ⟨w, hw, hg.1, hg.2.1, Or.inr ⟨ho'.1, hl⟩⟩
  · apply (hm (Or.inl ?_)).elim
    change (isDrawn ((v.apply (A.second u)).after.testedOrigin X.first) &&
      isDrawn ((v.apply (A.second u)).after.testedOrigin X.second)) = true
    simp only [hd, hd', Bool.and_self]

private theorem goodForkMove_of_coefficient {D : Trial} {q : Level} {k : ℕ}
    {H : HistoryTree k} {ranks : List ℝ} (hH : TrackedHistory D q H ranks)
    (u : WithinMove H.vertices k) (hcoeff : u.coefficient D H.skeleton ≠ 0)
    (hr : ∀ w ∈ u.creationRanks, GoodCreationRank D w) : GoodForkMove D H u := by
  let T := H.skeleton
  have addr (a : AddressChoice H.vertices) (hc : addressCoefficient D T a ≠ 0)
      (hg : ∀ w ∈ choiceRanks a, GoodCreationRank D w) : GoodForkAddress D T a := by
    have hl : legalChoice D T a := by
      by_contra h
      exact hc (by simp [addressCoefficient,h])
    refine ⟨hl, ?_, hg⟩
    rcases a with i | ⟨i,w⟩
    · change T.level i ∈ physicalInterior
      by_contra hn
      have he : outgoingCount T i = 1 := by
        by_cases hi : i = 0
        · simpa only [hi] using trunk_root_degree hH.trunk
        · apply injective_terminal_degree hH.terminal
          apply Subtype.ext
          apply le_antisymm (T.level i).property.2
          by_contra! hlt
          exact hn ⟨level_ne_zero hi, hlt⟩
      exact hc (by simp [addressCoefficient,hl,he])
    · exact (hg w (by simp [choiceRanks])).2.2
  cases u with
  | oldPair => trivial
  | oldFresh i a =>
    exact addr a (fun e => hcoeff (by simp [WithinMove.coefficient,e,T])) hr
  | same a =>
    exact addr a (fun e => hcoeff (by simp [WithinMove.coefficient,e,T])) hr
  | separate a b =>
    exact ⟨addr a (fun e => hcoeff (by simp [WithinMove.coefficient,e,T]))
        (fun w hw => hr w (List.mem_append_left _ hw)),
      addr b (fun e => hcoeff (by simp [WithinMove.coefficient,e,T]))
        (fun w hw => hr w (List.mem_append_right _ hw))⟩
  | branch a w =>
    have hw : w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D T a).2 < freeQuantile D w := by
      by_contra h
      exact hcoeff (ite_eq_right h)
    exact ⟨addr a (fun e => hcoeff (by simp [WithinMove.coefficient,hw,e,T]))
        (fun v hv => hr v (List.mem_append_left _ hv)),
      hr w (List.mem_append_right _ (by simp)), hw.2⟩

private theorem spinMeet_in_slots {D : Trial} {q : Level} {k : ℕ}
    {H : HistoryTree k} {rs : List ℝ} (h : TrackedHistory D q H rs)
    (ab : Fin k × Fin k) (hne : ab.1 ≠ ab.2) :
    pairMeet H.original ab = q ∨ ∃ w ∈ rs, pairMeet H.original ab = freeQuantile D w := by
  rcases tracked_testedPair h ab hne with ho | ⟨w, hw, _, he, _⟩
  · exact .inl ho.1
  · exact .inr ⟨w,hw,he⟩

open private measurable_physicalPairPart from SKUpper.Assemblies.III.SingleForkMixedPartsV4

private theorem summand_orientation {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H)
    (pre thr : Fin 3) :
    let G := X.history.original
    let a := X.pair 0 1 pre
    let b := X.pair 0 1 thr
    (∫ y, physicalPairPart D G a y.1 y.2.1 (y.2.2 pre) .prefix *
      physicalPairPart D G b y.1 y.2.1 (y.2.2 thr) .thermal ∂physicalSummandLaw D X 0 1) =
      nativeMixedMoment D G a.1 b.1 b.2 (pairMeet G a) (pairMeet G b) := by
  intro G a b
  let path : Fin 3 → Fin X.arity := fun j => (X.pair 0 1 j).1
  let mark : Fin 3 → Level := fun j => pairMeet G (X.pair 0 1 j)
  have hp : path = fun i => if i = 0 then X.original 0 else if i = 1 then X.first.1 else X.second.1 := by
    funext i; fin_cases i <;> rfl
  have hm : mark = fun i => if i = 0 then pairMeet G (X.original 0, X.original 1)
      else if i = 1 then pairMeet G X.first else pairMeet G X.second := by
    funext i; fin_cases i <;> rfl
  have hl : physicalSummandLaw D X 0 1 = observedTreeLaw (physicalRow D) G path mark := by
    rw [hp,hm]
    rfl
  let read := Marked.fixedNativeFiniteRead (physicalRow D) G id path mark
  have hr : Measurable read :=
    Marked.measurable_fixedNativeFiniteRead (physicalRow D) G id path mark
  let S := ObservedTreeSample D.N X.arity 3
  let f (y : S) := physicalPairPart D G a y.1 y.2.1 (y.2.2 pre) .prefix *
    physicalPairPart D G b y.1 y.2.1 (y.2.2 thr) .thermal
  have hf : Measurable f := (measurable_physicalPairPart D G a pre .prefix).mul
    (measurable_physicalPairPart D G b thr .thermal)
  rw [hl]
  change (∫ y, f y ∂(rawLaw (physicalRow D) G.level G.tree).map read) = _
  rw [integral_map hr.aemeasurable hf.aestronglyMeasurable]
  rfl

private theorem summand_mixed_eq {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H) :
    let G := X.history.original
    let p := pairMeet G X.first
    let z := pairMeet G X.second
    singleForkPartMomentV4 D X .oneThermal =
      nativeMixedMoment D G X.first.1 X.second.1 X.second.2 p z +
      nativeMixedMoment D G X.second.1 X.first.1 X.first.2 z p := by
  intro G p z
  let _ : IsProbabilityMeasure (physicalSummandLaw D X 0 1) :=
    Marked.observedTreeLaw_probability (physicalRow D) G
    (fun i : Fin 3 => if i = 0 then X.original 0 else if i = 1 then X.first.1 else X.second.1)
    (fun i : Fin 3 => if i = 0 then pairMeet G (X.original 0, X.original 1)
      else if i = 1 then pairMeet G X.first else pairMeet G X.second) (rawLaw_probability D G)
  change (∫ y, singleForkPartProductV4 D X .prefix .thermal y +
    singleForkPartProductV4 D X .thermal .prefix y ∂physicalSummandLaw D X 0 1) = _
  refine (integral_add (pairProduct_integrable D X .prefix .thermal)
    (pairProduct_integrable D X .thermal .prefix)).trans ?_
  apply congrArg₂ (· + ·)
  · exact summand_orientation X 1 2
  · refine Eq.trans ?_ (summand_orientation X 2 1)
    exact integral_congr_ae (.of_forall fun y => mul_comm _ _)

private def mixedCost (D : Trial) (t z p : Level) : ℝ :=
  if z ∈ physicalInterior ∧ p ∈ physicalInterior then |canonicalMixed D z t p| else 0

private theorem mixedCost_nonneg (D : Trial) (t z p : Level) : 0 ≤ mixedCost D t z p := by
  unfold mixedCost
  split <;> positivity

private theorem mixedCost_bound (D : Trial) (t z p : Level) : mixedCost D t z p ≤ 2 := by
  unfold mixedCost
  split
  · exact nativeMixedMoment_abs_le D _ _ _ _ _ _
  · norm_num

private theorem mixedCost_measurable (D : Trial) :
    Measurable (fun x : Level × Level × Level => mixedCost D x.1 x.2.1 x.2.2) := by
  unfold mixedCost
  apply Measurable.ite ((measurable_snd.fst interior_measurable).inter
    (measurable_snd.snd interior_measurable)) _ measurable_const
  exact ((canonicalMixed_measurable D).comp
    (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))).abs

private def levelEnvelopeMeasure (D : Trial) : Measure Level :=
  freeMeasure D + Measure.dirac 0

private instance (D : Trial) : IsFiniteMeasure (levelEnvelopeMeasure D) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  unfold levelEnvelopeMeasure
  infer_instance

private theorem levelEnvelopeMeasure_mass (D : Trial) : (levelEnvelopeMeasure D) univ ≤ 2 := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  have h := parisiFreeQuantile_printed_open_map D.profile.val D.s
  have eq : (freeRanks D.s).map (freeQuantile D) = freeMeasure D := h
  have hm := (show Measurable (freeQuantile D) from parisiFreeQuantile_measurable _ _)
  have h₁ : freeMeasure D univ ≤ 1 := by
    rw [← eq, Measure.map_apply hm MeasurableSet.univ, preimage_univ, freeRanks,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_le_one.mpr (sub_le_self _ D.floorRange.1.le)
  rw [levelEnvelopeMeasure, Measure.add_apply, measure_univ (μ := Measure.dirac (0 : Level))]
  calc
    freeMeasure D univ + 1 ≤ 1 + 1 := add_le_add h₁ le_rfl
    _ = 2 := by norm_num

private theorem cost_integral_prefix
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (hd : MomentTrial D) (hs : (D.N : ℝ)⁻¹ ≤ D.s)
    {B : ℝ} (hB : 0 ≤ B) (hBmin : (clockMass D.N D.β D.ρ)⁻¹ ≤ B)
    (hL : ∀ q ∈ freeSupport D, longitudinal D q ≤ B / cdf D q ^ 2)
    (z t : Level) :
    (∫ p, mixedCost D t z p ∂levelEnvelopeMeasure D) ≤
      if z ∈ physicalInterior then
        6 * Real.sqrt B * logSize D.N * Real.sqrt (physicalThermalSquare D z) else 0 := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  have hm : Measurable (mixedCost D t z) := (mixedCost_measurable D).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hi (P : Measure Level) [IsFiniteMeasure P] : Integrable (mixedCost D t z) P :=
    Integrable.of_bound hm.aestronglyMeasurable 2 (.of_forall fun p => by
      rw [Real.norm_of_nonneg (mixedCost_nonneg D t z p)]
      exact mixedCost_bound D t z p)
  have hz0 : 0 ∉ physicalInterior := by simp [physicalInterior]
  rw [levelEnvelopeMeasure, integral_add_measure (hi _) (hi _), integral_dirac _ _]
  rw [show mixedCost D t z 0 = 0 from ite_eq_right (fun h => hz0 h.2), add_zero]
  by_cases hz : z ∈ physicalInterior
  · rw [ite_eq_left hz]
    have he : mixedCost D t z = physicalInterior.indicator (fun p => |canonicalMixed D z t p|) := by
      funext p
      by_cases hp : p ∈ physicalInterior <;> simp [mixedCost,hz,hp]
    rw [he, integral_indicator interior_measurable]
    exact canonicalMixed_prefix_price domain hd hs hB hBmin hL z t
  · simp [mixedCost,hz]

private def exteriorCDFWeight (D : Trial) : Level → ℝ :=
  physicalInterior.indicator (fun q => (cdf D q)⁻¹)

private theorem exteriorCDFWeight_nonneg (D : Trial) (q : Level) : 0 ≤ exteriorCDFWeight D q :=
  indicator_nonneg (fun q _ => inv_nonneg.mpr (cdf_pos D q).le) _

private theorem exteriorCDFWeight_budget (D : Trial) (hs : (D.N : ℝ)⁻¹ ≤ D.s) :
    Integrable (exteriorCDFWeight D) (levelEnvelopeMeasure D) ∧
      (∫ q, exteriorCDFWeight D q ∂levelEnvelopeMeasure D) ≤ logSize D.N := by
  obtain ⟨h, h'⟩ := reciprocalCDF_integral D hs
  have hm : Measurable (exteriorCDFWeight D) :=
    (((Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe).inv).indicator
      interior_measurable
  have h₀ : exteriorCDFWeight D 0 = 0 := by
    unfold exteriorCDFWeight
    apply indicator_of_notMem
    simp [physicalInterior]
  have hDirac : Integrable (exteriorCDFWeight D) (Measure.dirac 0) :=
    integrable_dirac (f := exteriorCDFWeight D) (by simp)
  have hf : Integrable (exteriorCDFWeight D) (freeMeasure D) := h.indicator interior_measurable
  refine ⟨hf.add_measure hDirac, ?_⟩
  rw [levelEnvelopeMeasure, integral_add_measure hf hDirac, integral_dirac _ _,
    h₀,add_zero]
  refine (integral_mono hf h (fun q => ?_)).trans h'
  unfold exteriorCDFWeight
  exact indicator_le_self' (fun q _ => inv_nonneg.mpr (cdf_pos D q).le) _

private theorem cost_integral_prefix_ae
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (hd : MomentTrial D) (hs : (D.N : ℝ)⁻¹ ≤ D.s)
    {B : ℝ} (hB : 0 ≤ B) (hBmin : (clockMass D.N D.β D.ρ)⁻¹ ≤ B)
    (hL : ∀ q ∈ freeSupport D, longitudinal D q ≤ B / cdf D q ^ 2)
    (hT : ∀ q ∈ freeSupport D, physicalThermalSquare D q ≤ B / cdf D q ^ 2) :
    ∀ᵐ z ∂levelEnvelopeMeasure D, ∀ t : Level,
      (∫ p, mixedCost D t z p ∂levelEnvelopeMeasure D) ≤
        (6 * B * logSize D.N) * exteriorCDFWeight D z := by
  have hprop (z : Level) (hz : z ∈ freeSupport D ∨ z = 0) (t : Level) :
      (∫ p, mixedCost D t z p ∂levelEnvelopeMeasure D) ≤
        (6 * B * logSize D.N) * exteriorCDFWeight D z := by
    refine (cost_integral_prefix domain hd hs hB hBmin hL z t).trans ?_
    by_cases hi : z ∈ physicalInterior
    · have hz' : z ∈ freeSupport D := hz.resolve_right (fun h => by simp [h,physicalInterior] at hi)
      rw [ite_eq_left hi, exteriorCDFWeight, indicator_of_mem hi]
      calc
        _ ≤ 6 * Real.sqrt B * logSize D.N * (Real.sqrt B * (cdf D z)⁻¹) :=
          mul_le_mul_of_nonneg_left (sqrt_le_reciprocal D hB (hT z hz')) (by
            have := logSize_ge_one D
            positivity)
        _ = 6 * (Real.sqrt B)^2 * logSize D.N * (cdf D z)⁻¹ := by ring
        _ = _ := by rw [Real.sq_sqrt hB]
    · rw [ite_eq_right hi, exteriorCDFWeight, indicator_of_notMem hi, mul_zero]
  have hS : ∀ᵐ z ∂levelEnvelopeMeasure D, z ∈ freeSupport D ∨ z = 0 := by
    have hsupp : ∀ᵐ q ∂freeMeasure D, q ∈ freeSupport D := Measure.support_mem_ae
    have hzero : ∀ᵐ q ∂(Measure.dirac (0 : Level)), q = 0 := ae_eq_dirac id
    rw [levelEnvelopeMeasure, ae_add_measure_iff]
    exact ⟨hsupp.mono (fun _ h => Or.inl h), hzero.mono (fun _ h => Or.inr h)⟩
  exact hS.mono fun z hz t => hprop z hz t

private abbrev RowLevelSlot := Option (Fin 2 ⊕ Fin 2)

private def coordinateMixedCost {I : Type*} [DecidableEq I] (D : Trial)
    (p z : I) (t : Option I) (x : I → Level) : ℝ :=
  if p ≠ z ∧ t ≠ some p then mixedCost D (t.elim 1 x) (x z) (x p) else 0

private theorem coordinateMixedCost_nonneg {I : Type*} [DecidableEq I] (D : Trial)
    (p z : I) (t : Option I) (x : I → Level) : 0 ≤ coordinateMixedCost D p z t x := by
  unfold coordinateMixedCost
  split
  · exact mixedCost_nonneg _ _ _ _
  · exact le_rfl

private theorem coordinateMixedCost_bound {I : Type*} [DecidableEq I] (D : Trial)
    (p z : I) (t : Option I) (x : I → Level) : coordinateMixedCost D p z t x ≤ 2 := by
  unfold coordinateMixedCost
  split
  · exact mixedCost_bound _ _ _ _
  · norm_num

private theorem coordinateMixedCost_measurable {I : Type*} [DecidableEq I] (D : Trial)
    (p z : I) (t : Option I) : Measurable (coordinateMixedCost D p z t) := by
  unfold coordinateMixedCost
  split
  · have ht : Measurable (fun x : I → Level => t.elim 1 x) := by
      cases t with
      | none => exact measurable_const
      | some i => exact measurable_pi_apply i
    exact (mixedCost_measurable D).comp
      (ht.prodMk ((measurable_pi_apply z).prodMk (measurable_pi_apply p)))
  · exact measurable_const

private theorem constantPi_eval_price {I : Type*} [Fintype I] [DecidableEq I] (D : Trial)
    (hs : (D.N : ℝ)⁻¹ ≤ D.s) (i : I) :
    (∫ x : I → Level, exteriorCDFWeight D (x i) ∂Measure.pi (fun _ : I => levelEnvelopeMeasure D)) ≤
      (2 : ℝ) ^ Fintype.card I * logSize D.N := by
  let μ := levelEnvelopeMeasure D
  let P := Measure.pi (fun _ : I => μ)
  obtain ⟨hint,hprice⟩ := exteriorCDFWeight_budget D hs
  have hm : (P.map (Function.eval i)) =
      (∏ _ ∈ (Finset.univ : Finset I).erase i, μ univ) • μ := Measure.pi_map_eval _ _
  have hi : AEStronglyMeasurable (exteriorCDFWeight D) (P.map (Function.eval i)) := by
    rw [hm]
    exact hint.aestronglyMeasurable.smul_measure (c := (∏ _ ∈ (Finset.univ : Finset I).erase i, μ univ))
  rw [← integral_map (measurable_pi_apply i).aemeasurable hi, hm, integral_smul_measure, smul_eq_mul]
  have hCap : (∏ _ ∈ (Finset.univ : Finset I).erase i, μ univ).toReal ≤ 2 ^ Fintype.card I := by
    calc
      _ ≤ ((2 : ℝ≥0∞) ^ ((Finset.univ : Finset I).erase i).card).toReal := by
        apply ENNReal.toReal_mono (by simp)
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod fun _ _ => levelEnvelopeMeasure_mass D
      _ ≤ _ := by
        simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat]
        exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ _)
  exact mul_le_mul hCap hprice (integral_nonneg (exteriorCDFWeight_nonneg D)) (by positivity)

private theorem mixedCoordinate_price
    {I : Type*} [Fintype I] [DecidableEq I]
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (hd : MomentTrial D) (hs : (D.N : ℝ)⁻¹ ≤ D.s)
    {B : ℝ} (hB : 0 ≤ B) (hBmin : (clockMass D.N D.β D.ρ)⁻¹ ≤ B)
    (hL : ∀ q ∈ freeSupport D, longitudinal D q ≤ B / cdf D q ^ 2)
    (hT : ∀ q ∈ freeSupport D, physicalThermalSquare D q ≤ B / cdf D q ^ 2)
    (p z : I) (t : Option I) :
    (∫ x, coordinateMixedCost D p z t x ∂Measure.pi (fun _ : I => levelEnvelopeMeasure D)) ≤
      (6 * (2 : ℝ) ^ Fintype.card I) * B * logSize D.N ^ 2 := by
  by_cases hp : p ≠ z ∧ t ≠ some p
  · let U := {i : I // i = p}
    let V := {i : I // i ≠ p}
    let μ := levelEnvelopeMeasure D
    let Q := Measure.pi (fun _ : V => μ)
    let P := Measure.pi (fun _ : I => μ)
    let u : U := ⟨p,rfl⟩
    let _ : Fintype U := Subtype.fintype (· = p)
    let _ : Unique U := ⟨⟨u⟩, fun a => Subtype.ext a.property⟩
    let e := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => Level) (· = p)).trans
      ((MeasurableEquiv.piUnique (fun _ : U => Level)).prodCongr (MeasurableEquiv.refl (V → Level)))
    have he : MeasurePreserving e P (μ.prod Q) :=
      ((measurePreserving_piUnique (fun _ : U => μ)).prod
        (MeasurePreserving.id Q)).comp (measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) (· = p))
    let j : V := ⟨z,hp.1.symm⟩
    let r (x : V → Level) : Level :=
      if ht : ∃ i : V, t = some i.val then x ht.choose else 1
    have hr : Measurable r := by
      unfold r
      split
      · exact measurable_pi_apply _
      · exact measurable_const
    have hE (q : Level) (x : V → Level) :
        coordinateMixedCost D p z t (e.symm (q,x)) = mixedCost D (r x) (x j) q := by
      have e_p : e.symm (q,x) p = q := by
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
          MeasurableEquiv.piUnique, Equiv.piUnique]
        rfl
      have e_v (i : V) : e.symm (q,x) i.val = x i := by
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, i.property]
        rfl
      have ht : t.elim 1 (e.symm (q,x)) = r x := by
        cases t with
        | none => simp [r]
        | some i =>
          have h : i ≠ p := fun h => hp.2 (congrArg some h)
          have hh : ∃ a : V, some i = some a.val := ⟨⟨i,h⟩,rfl⟩
          dsimp only [r]
          rw [dite_eq_left hh]
          have hEQ : hh.choose = (⟨i,h⟩ : V) := Subtype.ext (Option.some.inj hh.choose_spec).symm
          rw [hEQ]
          exact e_v ⟨i,h⟩
      unfold coordinateMixedCost
      rw [ite_eq_left hp,e_p,ht]
      exact congrArg (fun y => mixedCost D (r x) y q) (e_v j)
    have hm : Measurable (fun y : Level × (V → Level) => mixedCost D (r y.2) (y.2 j) y.1) :=
      (mixedCost_measurable D).comp ((hr.comp measurable_snd).prodMk
        (((measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst))
    have hi : Integrable (fun y : Level × (V → Level) => mixedCost D (r y.2) (y.2 j) y.1) (μ.prod Q) :=
      Integrable.of_bound hm.aestronglyMeasurable 2 (.of_forall fun y => by
        rw [Real.norm_of_nonneg (mixedCost_nonneg _ _ _ _)]
        exact mixedCost_bound _ _ _ _)
    have hInt : (∫ x, coordinateMixedCost D p z t x ∂P) =
        ∫ x, ∫ q, mixedCost D (r x) (x j) q ∂μ ∂Q := by
      rw [← (he.symm e).integral_comp']
      calc
        _ = ∫ y : Level × (V → Level), mixedCost D (r y.2) (y.2 j) y.1 ∂(μ.prod Q) :=
          integral_congr_ae (.of_forall fun y => hE y.1 y.2)
        _ = _ := integral_prod_symm _ hi
    rw [hInt]
    have hV : ∀ᵐ x ∂Q, (∫ q, mixedCost D (r x) (x j) q ∂μ) ≤
        (6 * B * logSize D.N) * exteriorCDFWeight D (x j) :=
      (Measure.quasiMeasurePreserving_eval (fun _ : V => μ) j).ae
        (cost_integral_prefix_ae domain hd hs hB hBmin hL hT) |>.mono (fun x hx => hx (r x))
    have hW : Integrable (fun x : V → Level => exteriorCDFWeight D (x j)) Q := by
      obtain ⟨hi,_⟩ := exteriorCDFWeight_budget D hs
      have hmap := Measure.pi_map_eval (fun _ : V => μ) j
      have hI : Integrable (exteriorCDFWeight D) (Q.map (Function.eval j)) := by
        rw [hmap]
        exact hi.smul_measure (by simp)
      exact hI.comp_aemeasurable (measurable_pi_apply j).aemeasurable
    have hlog : 0 ≤ logSize D.N := zero_le_one.trans (logSize_ge_one D)
    calc
      _ ≤ ∫ x : V → Level, (6 * B * logSize D.N) * exteriorCDFWeight D (x j) ∂Q :=
        integral_mono_of_nonneg (.of_forall fun x => integral_nonneg fun q =>
          mixedCost_nonneg _ _ _ _) (hW.const_mul _) hV
      _ ≤ _ := by
        rw [integral_const_mul]
        have hc : Fintype.card V ≤ Fintype.card I :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        have h := constantPi_eval_price D hs j
        refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hc) (by positivity))) (by positivity)).trans_eq ?_
        ring
  · have hZ : coordinateMixedCost D p z t = fun _ => 0 := by funext x; simp [coordinateMixedCost,hp]
    rw [hZ,integral_zero]
    positivity

private def mixedEnvelope (D : Trial) (x : RowLevelSlot → Level) : ℝ :=
  ∑ p : RowLevelSlot, ∑ z : RowLevelSlot, ∑ t : Option RowLevelSlot, coordinateMixedCost D p z t x

private theorem mixedEnvelope_nonneg (D : Trial) (x : RowLevelSlot → Level) : 0 ≤ mixedEnvelope D x :=
  Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t _ =>
    coordinateMixedCost_nonneg D p z t x

private theorem mixedEnvelope_measurable (D : Trial) : Measurable (mixedEnvelope D) :=
  Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun z _ =>
    Finset.measurable_sum _ fun t _ => coordinateMixedCost_measurable D p z t

private theorem mixedEnvelope_bound (D : Trial) (x : RowLevelSlot → Level) :
    mixedEnvelope D x ≤ 300 := by
  have h : ∀ p z t, coordinateMixedCost D p z t x ≤ 2 := fun p z t => coordinateMixedCost_bound D p z t x
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun z _ =>
    Finset.sum_le_sum fun t _ => h p z t).trans_eq ?_
  have h₅ : Fintype.card RowLevelSlot = 5 := by decide
  have h₆ : Fintype.card (Option RowLevelSlot) = 6 := by decide
  norm_num [h₅,h₆]

private theorem mixedEnvelope_price
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (hd : MomentTrial D) (hs : (D.N : ℝ)⁻¹ ≤ D.s)
    {B : ℝ} (hB : 0 ≤ B) (hBmin : (clockMass D.N D.β D.ρ)⁻¹ ≤ B)
    (hL : ∀ q ∈ freeSupport D, longitudinal D q ≤ B / cdf D q ^ 2)
    (hT : ∀ q ∈ freeSupport D, physicalThermalSquare D q ≤ B / cdf D q ^ 2) :
    (∫ x, mixedEnvelope D x ∂Measure.pi (fun _ : RowLevelSlot => levelEnvelopeMeasure D)) ≤
      28800 * B * logSize D.N ^ 2 := by
  let μ := Measure.pi (fun _ : RowLevelSlot => levelEnvelopeMeasure D)
  have hInt (p z : RowLevelSlot) (t : Option RowLevelSlot) :
      Integrable (coordinateMixedCost D p z t) μ := by
    apply Integrable.of_bound (coordinateMixedCost_measurable D p z t).aestronglyMeasurable 2
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (coordinateMixedCost_nonneg D p z t x)]
    exact coordinateMixedCost_bound D p z t x
  unfold mixedEnvelope
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun z _ => integrable_finsetSum _
    (fun t _ => hInt p z t)))]
  simp_rw [integral_finsetSum _ (fun z _ => integrable_finsetSum _ (fun t _ => hInt _ z t)),
    integral_finsetSum _ (fun t _ => hInt _ _ t)]
  have h₅ : Fintype.card RowLevelSlot = 5 := by decide
  have h₆ : Fintype.card (Option RowLevelSlot) = 6 := by decide
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ =>
    mixedCoordinate_price domain hd hs hB hBmin hL hT p z t).trans_eq ?_
  norm_num [h₅,h₆]
  ring

open Marked.NativeSchedule (SingleForkExterior singleForkFamily AllGeometry)
open Route (MoveSlot rankSlotLaw rankPairLaw)
open private mixedPayoff_abs_le from SKUpper.Route.MixedExteriorRows
open private reservedMoveWeightBound from SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
open private scalarCumulant_abs_leV4 from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
open private sourcePrefactor_bound from SKUpper.Assemblies.III.SingleForkRawParityV4

private abbrev RowCoordinates := (Level × (ℝ × ℝ)) × (ℝ × ℝ)

private def sampledLevel (D : Trial) (b : Bool) (w : ℝ) : Level :=
  if b then freeQuantile D w else 0

private theorem sampledLevel_measurable (D : Trial) (b : Bool) : Measurable (sampledLevel D b) := by
  cases b
  · exact measurable_const
  · exact parisiFreeQuantile_measurable _ _

private def rowLevels (D : Trial) (left right : Bool × Bool) (x : RowCoordinates) :
    RowLevelSlot → Level
  | none => x.1.1
  | some (.inl i) => if i = 0 then sampledLevel D left.1 x.1.2.1 else sampledLevel D left.2 x.1.2.2
  | some (.inr i) => if i = 0 then sampledLevel D right.1 x.2.1 else sampledLevel D right.2 x.2.2

private def rowRankGood (D : Trial) (use : Bool × Bool) (w : ℝ × ℝ) : Prop :=
  (use.1 = true → GoodCreationRank D w.1) ∧ (use.2 = true → GoodCreationRank D w.2)

private theorem rowRankGood_ae {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (use : Bool × Bool) :
    ∀ᵐ w ∂rankPairLaw D use, rowRankGood D use w := by
  have h (b : Bool) : ∀ᵐ w ∂rankSlotLaw D b, b = true → GoodCreationRank D w := by
    cases b
    · exact .of_forall fun _ h => Bool.noConfusion h
    · exact (goodCreationRank_ae D clock mass).mono fun _ h _ => h
  exact (Measure.quasiMeasurePreserving_fst.ae (h use.1)).and (Measure.quasiMeasurePreserving_snd.ae (h use.2))

private theorem slot_rank_coordinate {v k : ℕ} (s : Route.MoveSlot v k)
    (w : ℝ × ℝ) (r : ℝ) (hr : r ∈ (s.sample w).creationRanks) :
    (s.usage.1 = true ∧ r = w.1) ∨ (s.usage.2 = true ∧ r = w.2) := by
  cases s with
  | oldPair => simp [Route.MoveSlot.sample, WithinMove.creationRanks] at hr
  | oldFresh i a | same a =>
    cases a <;>
      simp_all [Route.MoveSlot.sample, Route.MoveSlot.usage, Route.AddressSlot.sample,
        Route.AddressSlot.usesRank, WithinMove.creationRanks, choiceRanks]
  | separate a b =>
    cases a <;> cases b <;>
      simp_all [Route.MoveSlot.sample, Route.MoveSlot.usage, Route.AddressSlot.sample,
        Route.AddressSlot.usesRank, WithinMove.creationRanks, choiceRanks]
  | branch a =>
    cases a <;>
      simp_all [Route.MoveSlot.sample, Route.MoveSlot.usage, Route.AddressSlot.sample,
        Route.AddressSlot.usesRank, WithinMove.creationRanks, choiceRanks]

private theorem slot_good_ranks {D : Trial} {v k : ℕ} (s : Route.MoveSlot v k) (w : ℝ × ℝ)
    (h : rowRankGood D s.usage w) : ∀ r ∈ (s.sample w).creationRanks, GoodCreationRank D r := by
  intro r hr
  rcases slot_rank_coordinate s w r hr with ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact h.1 hu
  · exact h.2 hu

private theorem orientation_le_envelope
    (unary : ReceiveProjectionEstimatesActualUnaryReceiverStatement)
    {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} (G : OriginalTree k) (s a b : Fin k)
    (hab : a ≠ b) {p z : Level} (hz : z = pairMeet G (a,b))
    (hp : p ∈ physicalInterior) (hzi : z ∈ physicalInterior)
    (L : RowLevelSlot → Level) (i j : RowLevelSlot) (hij : i ≠ j)
    (hi : L i = p) (hj : L j = z)
    (hslots : ∀ b : Fin k, b ≠ s → ∃ u, L u = pairMeet G (b,s)) :
    |nativeMixedMoment D G s a b p z| ≤ mixedEnvelope D L := by
  have hle (t : Option RowLevelSlot) :
      coordinateMixedCost D i j t L ≤ mixedEnvelope D L := by
    unfold mixedEnvelope
    apply le_trans (Finset.single_le_sum (f := fun t => coordinateMixedCost D i j t L)
      (fun a _ => coordinateMixedCost_nonneg D i j a L) (Finset.mem_univ t))
    apply le_trans (Finset.single_le_sum (f := fun z => ∑ t, coordinateMixedCost D i z t L)
      (fun b _ => Finset.sum_nonneg fun a _ => coordinateMixedCost_nonneg D i b a L)
      (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun p => ∑ z, ∑ t, coordinateMixedCost D p z t L)
      (fun c _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => coordinateMixedCost_nonneg D c b a L)
      (Finset.mem_univ i)
  have hModel := nativeMixedMoment_model unary hρ G s a b hab p
  rw [← hz] at hModel
  rcases hModel with he | he | ⟨b,hne, _, hlt, he⟩
  · rw [he,abs_zero]; exact mixedEnvelope_nonneg D L
  · rw [he]
    have h := hle none
    rwa [coordinateMixedCost, ite_eq_left ⟨hij,by simp⟩, show (none : Option RowLevelSlot).elim 1 L = 1 from rfl,
      hi,hj,mixedCost,ite_eq_left ⟨hzi,hp⟩] at h
  · obtain ⟨u,hu⟩ := hslots b hne
    have hne : some u ≠ some i := by
      intro h
      have e := Option.some.inj h
      exact hlt.ne (hu.symm.trans (e ▸ hi))
    rw [he]
    have h := hle (some u)
    rwa [coordinateMixedCost, ite_eq_left ⟨hij,hne⟩, show (some u).elim 1 L = L u from rfl,
      hi,hj,hu,mixedCost,ite_eq_left ⟨hzi,hp⟩] at h

private theorem scheduled_row_payoff_le
    (unary : ReceiveProjectionEstimatesActualUnaryReceiverStatement)
    {D : Trial} (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {choices : SourceChoices D} (g : AllGeometry choices) (R : Marked.NativeSchedule.RowIndex choices singleForkFamily)
    (q : SingleForkExterior) (w v : ℝ × ℝ)
    (hw : rowRankGood D R.left.usage w) (hv : rowRankGood D R.right.usage v) :
    |R.payoff g (Route.singleForkScheduledMixedReadout choices g .oneThermal) ((q,w),v)| ≤
      768 * mixedEnvelope D (rowLevels D R.left.usage R.right.usage ((q.val,w),v)) := by
  let x := ((q,w),v)
  let row := R.row g
  let C := Route.singleForkScheduledChoice choices g q
  let A : ConnectedAppends D 2 := C.val
  let s := R.secondSlot g q w
  let u : A.FirstChoice := row.firstMove q w
  let b : A.SecondChoice u := row.secondMove q w v
  let U : AddressedAppend A.base := u.apply A.first
  let X := A.summand u b
  let L := rowLevels D R.left.usage R.right.usage ((q.val,w),v)
  change |row.occupied.indicator (fun _ => row.coefficient x *
      singleForkMixedPartTestV4 A q.val .oneThermal u b) x| ≤ 768 * mixedEnvelope D L
  by_cases hx : x ∈ row.occupied
  · rw [indicator_of_mem hx,abs_mul]
    have hr : row.coefficient x ≠ 0 := by
      let y : R.occupied := ⟨x,hx⟩
      let p := R.lift y
      have hp := R.lift_support y
      have he : row.coefficient (R.flatten p) = row.coefficient x :=
        congrArg row.coefficient (R.flatten_lift y)
      have hc := he.symm.trans (R.row_coefficient_flatten g p hp.1)
      exact fun hz => hp.2.2 (hc.symm.trans hz)
    change u.coefficient D A.base.skeleton * b.coefficient D U.after.skeleton ≠ 0 at hr
    have hG : TrackedHistory D q.val A.base [] :=
      singleForkBase_tracked D q.val q.property _ C.property.1 C.property.2.1 C.property.2.2
    have hsr : s.usage = R.right.usage := R.secondSlot_usage g q w
    have hu := goodForkMove_of_coefficient hG u (left_ne_zero_of_mul hr)
      (slot_good_ranks R.left w hw)
    have hU := tracked_move hG _ A.firstGeometry u hu
    have hb := goodForkMove_of_coefficient hU b (right_ne_zero_of_mul hr)
      (slot_good_ranks s v (hsr.symm ▸ hv))
    have hX := tracked_move hU _ (A.secondGeometry u) b hb
    have hX' : TrackedHistory D q.val X.history (u.creationRanks ++ b.creationRanks) := by
      rw [List.nil_append] at hX
      exact hX
    have hsh : ∀ r ∈ u.creationRanks ++ b.creationRanks, ∃ i : RowLevelSlot, i ≠ none ∧ L i = freeQuantile D r := by
      intro r h
      rcases List.mem_append.mp h with h | h
      · rcases slot_rank_coordinate R.left w r h with ⟨hU,rfl⟩ | ⟨hU,rfl⟩
        · exact ⟨some (.inl 0), by simp, by simp [L,rowLevels,sampledLevel,hU]⟩
        · exact ⟨some (.inl 1), by simp, by simp [L,rowLevels,sampledLevel,hU]⟩
      · rcases slot_rank_coordinate s v r h with ⟨hU,rfl⟩ | ⟨hU,rfl⟩
        · rw [hsr] at hU
          exact ⟨some (.inr 0), by simp, by simp [L,rowLevels,sampledLevel,hU]⟩
        · rw [hsr] at hU
          exact ⟨some (.inr 1), by simp, by simp [L,rowLevels,sampledLevel,hU]⟩
    have hslots (s t : Fin X.arity) (h : t ≠ s) : ∃ i, L i = pairMeet X.history.original (t,s) := by
      rcases spinMeet_in_slots hX' (t,s) h with h | ⟨r,hr,he⟩
      · exact ⟨none,h.symm⟩
      · obtain ⟨i,_,hi⟩ := hsh r hr
        exact ⟨i,hi.trans he.symm⟩
    have hC : |row.coefficient x| ≤ 64 := by
      have h₁ : |u.coefficient D A.base.skeleton| ≤ 4 := by
        have h := reservedMoveWeightBound D A.base.skeleton u (L := 2) (by norm_num) (by norm_num)
        norm_num at h
        exact h
      have hArity : (U.arity : ℝ) ≤ 4 := by
        exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
      have h₂ : |b.coefficient D U.after.skeleton| ≤ 16 := by
        have h := reservedMoveWeightBound D U.after.skeleton b (L := 4) (by norm_num) hArity
        norm_num at h
        exact h
      change |u.coefficient D A.base.skeleton * b.coefficient D U.after.skeleton| ≤ _
      rw [abs_mul]
      exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hRead : |singleForkMixedPartTestV4 A q.val .oneThermal u b| ≤ 12 * mixedEnvelope D L := by
      unfold singleForkMixedPartTestV4
      change |if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q.val X then 0
        else scalarSourceCumulant D X 0 1 * singleForkPartMomentV4 D X .oneThermal| ≤ _
      split_ifs with hm
      · rw [abs_zero]; exact mul_nonneg (by norm_num) (mixedEnvelope_nonneg D L)
      have hne₁ : X.first.1 ≠ X.first.2 := fun he => U.distinct ((b.apply (A.second u)).keep.spin_injective he)
      have hne₂ : X.second.1 ≠ X.second.2 := (b.apply (A.second u)).distinct
      obtain ⟨r,hr,_,_,hmeet⟩ := tracked_summand_selected A u b hX' hm
      obtain ⟨i,hi,hL⟩ := hsh r hr
      let G := X.history.original
      let p₁ := pairMeet G X.first
      let p₂ := pairMeet G X.second
      have hp₁ : p₁ ∈ physicalInterior := pairMeet_mem_interior X.history hX'.trunk hX'.terminal _ _ hne₁
      have hp₂ : p₂ ∈ physicalInterior := pairMeet_mem_interior X.history hX'.trunk hX'.terminal _ _ hne₂
      have hBounds (i j : RowLevelSlot) (hij : i ≠ j) (e₁ : L i = p₁) (e₂ : L j = p₂) :
          |singleForkPartMomentV4 D X .oneThermal| ≤ 2 * mixedEnvelope D L := by
        rw [summand_mixed_eq]
        exact (abs_add_le _ _).trans ((add_le_add
          (orientation_le_envelope unary clock.1.1 G X.first.1 X.second.1 X.second.2 hne₂
            rfl hp₁ hp₂ L i j hij e₁ e₂ (hslots X.first.1))
          (orientation_le_envelope unary clock.1.1 G X.second.1 X.first.1 X.first.2 hne₁
            rfl hp₂ hp₁ L j i hij.symm e₂ e₁ (hslots X.second.1))).trans_eq (by ring))
      have m : |singleForkPartMomentV4 D X .oneThermal| ≤ 2 * mixedEnvelope D L := by
        rcases hmeet with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
        · exact hBounds none i hi.symm h₁.symm (hL.trans h₂.symm)
        · exact hBounds i none hi (hL.trans h₁.symm) h₂.symm
      rw [abs_mul]
      exact (mul_le_mul (scalarCumulant_abs_leV4 D Marked.normalizedRowLawsV3.1 clock mass X 0 1) m
        (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (mul_le_mul hC hRead (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [indicator_of_notMem hx,abs_zero]
    exact mul_nonneg (by norm_num) (mixedEnvelope_nonneg D L)

private def mapRankPair (D : Trial) (u : Bool × Bool) : (ℝ × ℝ) → Level × Level :=
  Prod.map (sampledLevel D u.1) (sampledLevel D u.2)

private theorem mapRankPair_measurable (D : Trial) (u : Bool × Bool) :
    Measurable (mapRankPair D u) :=
  (sampledLevel_measurable D u.1).prodMap (sampledLevel_measurable D u.2)

private theorem mapRankPair_le (D : Trial) (u : Bool × Bool) :
    (rankPairLaw D u).map (mapRankPair D u) ≤
      (levelEnvelopeMeasure D).prod (levelEnvelopeMeasure D) := by
  have h (b : Bool) : (rankSlotLaw D b).map (sampledLevel D b) ≤ levelEnvelopeMeasure D := by
    cases b
    · change (Measure.dirac (0:ℝ)).map (sampledLevel D false) ≤ _
      rw [Measure.map_dirac' (sampledLevel_measurable D false)]
      exact Measure.le_add_left le_rfl
    · have hm : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
        parisiFreeQuantile_printed_open_map D.profile.val D.s
      change (freeRanks D.s).map (freeQuantile D) ≤ _
      rw [hm]
      exact Measure.le_add_right le_rfl
  rw [rankPairLaw, mapRankPair, ← Measure.map_prod_map _ _ (sampledLevel_measurable D u.1)
    (sampledLevel_measurable D u.2)]
  exact Measure.prod_mono (h u.1) (h u.2)

private def levelCube :
    ((Level × Level) × (Level × Level)) × Level ≃ᵐ (RowLevelSlot → Level) :=
  (((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Level)).symm.prodCongr
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Level)).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => Level)).symm).prodCongr
      (MeasurableEquiv.refl Level) |>.trans (MeasurableEquiv.piOptionEquivProd (fun _ : RowLevelSlot => Level)).symm

private theorem levelCube_preserves (ν : Measure Level) [IsFiniteMeasure ν] :
    MeasurePreserving levelCube (((ν.prod ν).prod (ν.prod ν)).prod ν)
      (Measure.pi (fun _ : RowLevelSlot => ν)) := by
  have hTwo := (measurePreserving_piFinTwo (fun _ : Fin 2 => ν)).symm
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Level))
  have hSum := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Fin 2 => ν)
  have hOpt : MeasurePreserving (MeasurableEquiv.piOptionEquivProd (fun _ : RowLevelSlot => Level)).symm
      ((Measure.pi fun _ : Fin 2 ⊕ Fin 2 => ν).prod ν) (Measure.pi (fun _ : RowLevelSlot => ν)) :=
    ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable,
      Measure.pi_map_piOptionEquivProd (fun _ : RowLevelSlot => ν)⟩
  exact hOpt.comp (((hSum.comp (hTwo.prod hTwo)).prod (MeasurePreserving.id ν)))

private theorem rowLevel_measure
    (D : Trial) (η : Measure Level) [IsFiniteMeasure η] (hη : η ≤ freeMeasure D)
    (l r : Bool × Bool) :
    let P := (η.prod (rankPairLaw D l)).prod (rankPairLaw D r)
    Measurable (rowLevels D l r) ∧
      P.map (rowLevels D l r) ≤ Measure.pi (fun _ : RowLevelSlot => levelEnvelopeMeasure D) := by
  intro P
  let M := rankPairLaw D l
  let R := rankPairLaw D r
  let ν := levelEnvelopeMeasure D
  let e : RowCoordinates ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) × Level :=
    (MeasurableEquiv.prodAssoc : RowCoordinates ≃ᵐ Level × ((ℝ × ℝ) × (ℝ × ℝ))).trans
      MeasurableEquiv.prodComm
  have he : MeasurePreserving e P ((M.prod R).prod η) :=
    Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc η M R)
  let f := Prod.map (Prod.map (mapRankPair D l) (mapRankPair D r)) (id : Level → Level)
  have hf : Measurable f :=
    ((mapRankPair_measurable D l).prodMap (mapRankPair_measurable D r)).prodMap measurable_id
  have hMap : Measure.map f ((M.prod R).prod η) ≤ ((ν.prod ν).prod (ν.prod ν)).prod ν := by
    unfold f
    rw [← Measure.map_prod_map _ _ ((mapRankPair_measurable D l).prodMap (mapRankPair_measurable D r))
      measurable_id, ← Measure.map_prod_map _ _ (mapRankPair_measurable D l) (mapRankPair_measurable D r),
      Measure.map_id]
    exact Measure.prod_mono (Measure.prod_mono (mapRankPair_le D l) (mapRankPair_le D r))
      (hη.trans (Measure.le_add_right le_rfl))
  have hEq : rowLevels D l r = levelCube ∘ f ∘ e := by
    funext x i
    rcases i with _ | (i | i)
    · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  rw [hEq]
  refine ⟨levelCube.measurable.comp (hf.comp he.measurable), ?_⟩
  rw [← Measure.map_map levelCube.measurable (hf.comp he.measurable),
    ← Measure.map_map hf he.measurable, he.map_eq, ← (levelCube_preserves ν).map_eq]
  exact Measure.map_mono hMap levelCube.measurable

private def rowPayoffOnLevels {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (R : Marked.NativeSchedule.RowIndex choices singleForkFamily) (x : RowCoordinates) : ℝ :=
  if h : x.1.1 ∈ physicalInterior then
    R.payoff g (Route.singleForkScheduledMixedReadout choices g .oneThermal)
      ((⟨x.1.1,h⟩,x.1.2),x.2)
  else 0

private theorem rowPayoffOnLevels_measurable {D : Trial} {choices : SourceChoices D}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : AllGeometry choices) (R : Marked.NativeSchedule.RowIndex choices singleForkFamily) :
    Measurable (rowPayoffOnLevels g R) := by
  have hm := R.measurable_payoff g _ (Route.measurable_singleForkScheduledMixedReadout R g .oneThermal clock mass)
  let S : Set RowCoordinates := {x | x.1.1 ∈ physicalInterior}
  have hS : MeasurableSet S := measurable_fst.fst interior_measurable
  let emb (x : S) : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ) :=
    ((⟨x.val.1.1,x.property⟩,x.val.1.2),x.val.2)
  have hFirst : Measurable (fun x : S => (⟨x.val.1.1,x.property⟩ : SingleForkExterior)) :=
    (measurable_subtype_coe.fst.fst : Measurable (fun x : S => x.val.1.1)).subtype_mk
  have he : Measurable emb :=
    (hFirst.prodMk measurable_subtype_coe.fst.snd).prodMk measurable_subtype_coe.snd
  exact (hm.comp he).dite measurable_const hS

private theorem rowPayoffOnLevels_bound {D : Trial} {choices : SourceChoices D}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : AllGeometry choices) (R : Marked.NativeSchedule.RowIndex choices singleForkFamily) (x : RowCoordinates) :
    |rowPayoffOnLevels g R x| ≤ 3072 := by
  unfold rowPayoffOnLevels
  split
  · exact mixedPayoff_abs_le R g .oneThermal clock mass _
  · norm_num

private theorem row_price
    (unary : ReceiveProjectionEstimatesActualUnaryReceiverStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (hd : MomentTrial D) (hs : (D.N : ℝ)⁻¹ ≤ D.s)
    {B : ℝ} (hB : 0 ≤ B) (hBmin : (clockMass D.N D.β D.ρ)⁻¹ ≤ B)
    (hL : ∀ q ∈ freeSupport D, longitudinal D q ≤ B / cdf D q ^ 2)
    (hT : ∀ q ∈ freeSupport D, physicalThermalSquare D q ≤ B / cdf D q ^ 2)
    {choices : SourceChoices D} (g : AllGeometry choices) (R : Marked.NativeSchedule.RowIndex choices singleForkFamily)
    (η : Measure Level) [IsFiniteMeasure η] (hη : η ≤ freeMeasure D) :
    (∫ q, |∫ w, ∫ v, rowPayoffOnLevels g R ((q,w),v) ∂rankPairLaw D R.right.usage
      ∂rankPairLaw D R.left.usage| ∂η) ≤ (768 * 28800) * B * logSize D.N ^ 2 := by
  let W := rankPairLaw D R.left.usage
  let V := rankPairLaw D R.right.usage
  let P := (η.prod W).prod V
  let F := rowPayoffOnLevels g R
  let L := rowLevels D R.left.usage R.right.usage
  let E := mixedEnvelope D
  have hm : Measurable F := rowPayoffOnLevels_measurable clock mass g R
  have hB' (x) : |F x| ≤ 3072 := rowPayoffOnLevels_bound clock mass g R x
  have hIntAbs (μ : Measure RowCoordinates) [IsFiniteMeasure μ] : Integrable (fun x => |F x|) μ := by
    apply Integrable.of_bound hm.abs.aestronglyMeasurable 3072
    exact .of_forall fun x => by simpa only [Real.norm_eq_abs, abs_abs] using hB' x
  have hAux (q : Level) :
      |∫ w, ∫ v, F ((q,w),v) ∂V ∂W| ≤ ∫ w, ∫ v, |F ((q,w),v)| ∂V ∂W := by
    let lift (x : (ℝ × ℝ) × (ℝ × ℝ)) : RowCoordinates := ((q,x.1),x.2)
    have hLift : Measurable lift := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have hF : Integrable (F ∘ lift) (W.prod V) :=
      Integrable.of_bound (hm.comp hLift).aestronglyMeasurable 3072
        (.of_forall fun x => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hB' (lift x))
    have h := abs_integral_le_integral_abs (μ := W.prod V) (f := F ∘ lift)
    rw [integral_prod _ hF, integral_prod _ hF.abs] at h
    exact h
  have hInner := (hIntAbs P).integral_prod_left
  have hOut : Integrable (fun q => ∫ w, ∫ v, |F ((q,w),v)| ∂V ∂W) η :=
    hInner.integral_prod_left
  obtain ⟨hLm,hMap⟩ := rowLevel_measure D η hη R.left.usage R.right.usage
  have hE (μ : Measure (RowLevelSlot → Level)) [IsFiniteMeasure μ] : Integrable E μ := by
    apply Integrable.of_bound (mixedEnvelope_measurable D).aestronglyMeasurable 300
    exact .of_forall fun x => by
      rw [Real.norm_of_nonneg (mixedEnvelope_nonneg D x)]
      exact mixedEnvelope_bound D x
  have hEP : Integrable (E ∘ L) P := (hE (P.map L)).comp_aemeasurable hLm.aemeasurable
  have hAE : ∀ᵐ x ∂P, |F x| ≤ 768 * E (L x) := by
    have h₁ := (Measure.quasiMeasurePreserving_snd (μ := η) (ν := W)).ae (rowRankGood_ae clock mass R.left.usage)
    have h₁' := (Measure.quasiMeasurePreserving_fst (μ := η.prod W) (ν := V)).ae h₁
    have h₂ := (Measure.quasiMeasurePreserving_snd (μ := η.prod W) (ν := V)).ae
      (rowRankGood_ae clock mass R.right.usage)
    filter_upwards [h₁', h₂] with x h₁ h₂
    unfold F rowPayoffOnLevels
    split
    · exact scheduled_row_payoff_le unary clock mass g R ⟨_,by assumption⟩ x.1.2 x.2 h₁ h₂
    · rw [abs_zero]
      exact mul_nonneg (by norm_num) (mixedEnvelope_nonneg D _)
  calc
    _ ≤ ∫ q, ∫ w, ∫ v, |F ((q,w),v)| ∂V ∂W ∂η :=
      integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hOut (.of_forall hAux)
    _ = ∫ x, |F x| ∂P := by
      have hProd := integral_prod (fun x : RowCoordinates => |F x|) (hIntAbs P)
      have hQ := integral_prod (fun x : Level × (ℝ × ℝ) => ∫ v, |F (x,v)| ∂V) hInner
      exact (hProd.trans hQ).symm
    _ ≤ ∫ x, 768 * E (L x) ∂P := integral_mono_ae (hIntAbs P) (hEP.const_mul _) hAE
    _ = 768 * ∫ y, E y ∂P.map L := by
      rw [integral_const_mul]
      exact congrArg ((768 : ℝ) * ·) (integral_map hLm.aemeasurable (hE (P.map L)).aestronglyMeasurable).symm
    _ ≤ 768 * (28800 * B * logSize D.N ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_trans (integral_mono_measure hMap (.of_forall (mixedEnvelope_nonneg D)) (hE _))
      exact mixedEnvelope_price domain hd hs hB hBmin hL hT
    _ = _ := by ring

private abbrev SingleForkRowCode :=
  (Route.MoveSlot singleForkFamily.ref.vertices 2 × Marked.NativeSchedule.MovePattern singleForkFamily.ref.vertices) ×
    (Σ n : Fin 10, Σ k : Fin 5, Route.MoveSlot n.val k.val × Marked.NativeSchedule.MovePattern n.val)

private theorem legal_of_coefficient_ne {D : Trial} {k : ℕ} (H : HistoryTree k)
    (u : WithinMove H.vertices k) (h : u.coefficient D H.skeleton ≠ 0) :
    ReservedMoveLegalV4 D H u := by
  cases u with
  | oldPair => trivial
  | oldFresh i b =>
    change legalChoice D H.skeleton b
    by_contra hb
    simp [WithinMove.coefficient,addressCoefficient,hb] at h
  | same b =>
    change legalChoice D H.skeleton b
    by_contra hb
    simp [WithinMove.coefficient,addressCoefficient,hb] at h
  | separate b c =>
    change legalChoice D H.skeleton b ∧ legalChoice D H.skeleton c
    constructor
    · by_contra hb
      simp [WithinMove.coefficient,addressCoefficient,hb] at h
    · by_contra hc
      simp [WithinMove.coefficient,addressCoefficient,hc] at h
  | branch b w =>
    change legalChoice D H.skeleton b ∧ w ∈ Ioo 0 (1-D.s) ∧
      (choiceAddress D H.skeleton b).2 < freeQuantile D w
    by_cases hr : w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D H.skeleton b).2 < freeQuantile D w
    · refine ⟨?_,hr⟩
      by_contra hb
      simp [WithinMove.coefficient,addressCoefficient,hr,hb] at h
    · apply (h ?_).elim
      change (if w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D H.skeleton b).2 < freeQuantile D w then
        addressCoefficient D H.skeleton b else 0) = 0
      rw [ite_eq_right hr]

private theorem activeRow_size {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (R : Marked.NativeSchedule.RowIndex choices singleForkFamily) (hR : R.occupied.Nonempty) :
    (R.firstCell.output.ref.vertices < 10 ∧ R.firstCell.template.arity < 5) := by
  obtain ⟨_,p,hp,_⟩ := hR
  let x := p.val.1.val.1
  let H := singleForkFamily.history x
  let A := Marked.NativeSchedule.pipeline choices g singleForkFamily
  let u := R.left.sample p.val.1.val.2
  have hCoeff : u.coefficient D H.skeleton ≠ 0 := left_ne_zero_of_mul hp.2.2
  have hu : ReservedMoveLegalV4 D H u := legal_of_coefficient_ne H u hCoeff
  have b₀ := singleForkBase_vertex_bound (Marked.NativeSchedule.singleFork_original x)
  have b₁ := legalAppendVertex_leLocal (A.first x) (A.firstGeometry x) u hu
  have b₂ := (Marked.addressedAppend_arity_bounds (R.firstAppend g x p.val.1.val.2)).2
  change (R.firstAppend g x p.val.1.val.2).after.vertices + 1 ≤ H.vertices + 1 + 4 at b₁
  rw [R.firstAppend_eq g p.val.1 hp.1] at b₁ b₂
  change R.firstCell.output.ref.vertices + 1 ≤ H.vertices + 1 + 4 at b₁
  change R.firstCell.template.arity ≤ 4 at b₂
  change H.vertices + 1 ≤ 6 at b₀
  omega

private theorem activeRows_card {D : Trial} {choices : SourceChoices D} (g : AllGeometry choices) :
    let _ := Fintype.ofFinite (Marked.NativeSchedule.RowIndex choices singleForkFamily)
    ((Finset.univ : Finset (Marked.NativeSchedule.RowIndex choices singleForkFamily)).filter (fun R => R.occupied.Nonempty)).card
      ≤ Fintype.card SingleForkRowCode := by
  intro inst
  let V := (Finset.univ : Finset (Marked.NativeSchedule.RowIndex choices singleForkFamily)).filter (fun R => R.occupied.Nonempty)
  let code (R : V) : SingleForkRowCode :=
    let h := activeRow_size g R.val ((Finset.mem_filter.mp R.property).2)
    ((R.val.left,R.val.first.val),
      ⟨⟨R.val.firstCell.output.ref.vertices,h.1⟩,⟨R.val.firstCell.template.arity,h.2⟩,
        R.val.right,R.val.second.val⟩)
  have hi : Function.Injective code := by
    rintro ⟨⟨l,f,r,s⟩,h⟩ ⟨⟨l',f',r',s'⟩,h'⟩ he
    have hl : l = l' := congrArg (fun x : SingleForkRowCode => x.1.1) he
    subst l'
    have hf : f = f' := Subtype.ext (congrArg (fun x : SingleForkRowCode => x.1.2) he)
    subst f'
    have hR := congrArg Prod.snd he
    dsimp only [code] at hR
    have hR' := eq_of_heq (Sigma.mk.inj_iff.mp hR).2
    have hR'' := eq_of_heq (Sigma.mk.inj_iff.mp hR').2
    have hr : r = r' := congrArg Prod.fst hR''
    subst r'
    have hs : s = s' := Subtype.ext (congrArg Prod.snd hR'')
    subst s'
    rfl
  show V.card ≤ _
  rw [← Fintype.card_coe V]
  exact Fintype.card_le_of_injective code hi

private theorem selected_price_of_rows
    (unary : ReceiveProjectionEstimatesActualUnaryReceiverStatement)
    {D : Trial} (K : Constants D.β) (tag : TrialClass) (hD : SectionFive D K tag)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (hd : MomentTrial D) (hs : (D.N : ℝ)⁻¹ ≤ D.s)
    {B : ℝ} (hB : 0 ≤ B) (hBmin : (clockMass D.N D.β D.ρ)⁻¹ ≤ B)
    (hL : ∀ q ∈ freeSupport D, longitudinal D q ≤ B / cdf D q ^ 2)
    (hT : ∀ q ∈ freeSupport D, physicalThermalSquare D q ≤ B / cdf D q ^ 2)
    (J : Set Level) (hJ : MeasurableSet J) (hI : J ⊆ physicalInterior)
    (a : Level → ℝ) (ha : ∀ q, |a q| ≤ 1) :
    (∫ q, a q * Route.selectedSingleForkMixedPartExterior K tag hD .oneThermal q
      ∂(freeMeasure D).restrict J) ≤
      (768 * 28800 * ((Fintype.card SingleForkRowCode : ℝ) + 1)) * D.β ^ 4 * B * logSize D.N ^ 2 := by
  let η := (freeMeasure D).restrict J
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  let domain : sourceTestDomain D K tag := ⟨hD.1,hD.2.1,hD⟩
  let choices := Marked.NativeSchedule.selectedChoices K tag domain
  let g := Marked.NativeSchedule.selectedGeometry K tag domain
  let _ := Fintype.ofFinite (Marked.NativeSchedule.RowIndex choices singleForkFamily)
  let Q := (Finset.univ : Finset (Marked.NativeSchedule.RowIndex choices singleForkFamily)).filter (fun R => R.occupied.Nonempty)
  let F : Route.ScheduledMoveRows.Readout (Marked.NativeSchedule.pipeline choices g singleForkFamily) :=
    Route.singleForkScheduledMixedReadout choices g .oneThermal
  let row (R : Marked.NativeSchedule.RowIndex choices singleForkFamily) (q : Level) :=
    ∫ w, ∫ v, rowPayoffOnLevels g R ((q,w),v) ∂rankPairLaw D R.right.usage ∂rankPairLaw D R.left.usage
  have hRow (R : Marked.NativeSchedule.RowIndex choices singleForkFamily) :
      Integrable (fun q => |row R q|) η := by
    have hi : Integrable (rowPayoffOnLevels g R)
        ((η.prod (rankPairLaw D R.left.usage)).prod (rankPairLaw D R.right.usage)) :=
      Integrable.of_bound (rowPayoffOnLevels_measurable clock mass g R).aestronglyMeasurable 3072
        (.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact rowPayoffOnLevels_bound clock mass g R x)
    exact hi.integral_prod_left.integral_prod_left.abs
  have hEq (q : Level) (hq : q ∈ J) :
      Route.selectedSingleForkMixedPartExterior K tag hD .oneThermal q =
        sourcePrefactor D false * ∑ R ∈ Q, row R q := by
    unfold Route.selectedSingleForkMixedPartExterior
    rw [dite_eq_left (hI hq)]
    let x : SingleForkExterior := ⟨q,hI hq⟩
    change sourcePrefactor D false * Route.ScheduledMoveRows.nativeValue
      (Marked.NativeSchedule.pipeline choices g singleForkFamily) F x =
      sourcePrefactor D false * ∑ R ∈ Q, row R q
    apply congrArg (sourcePrefactor D false * ·)
    have h : Route.ScheduledMoveRows.nativeValue (Marked.NativeSchedule.pipeline choices g singleForkFamily) F x =
        ∑ R : Marked.NativeSchedule.RowIndex choices singleForkFamily, R.integral g F x :=
      Marked.NativeSchedule.nativeValue_eq_sum_rows g singleForkFamily F
        (fun R => R.measurable_payoff g F (Route.measurable_singleForkScheduledMixedReadout
          R g .oneThermal clock mass))
        (fun R => ⟨3072,mixedPayoff_abs_le R g .oneThermal clock mass⟩) x
    refine h.trans ?_
    have hqEq (R : Marked.NativeSchedule.RowIndex choices singleForkFamily) :
        R.integral g F x = row R q := by
      unfold row Marked.NativeSchedule.RowIndex.integral
      simp_rw [rowPayoffOnLevels,dite_eq_left (hI hq)]
      rfl
    refine (Finset.sum_congr rfl (fun R _ => hqEq R)).trans ?_
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro R _ hn
    have hEmpty : ¬R.occupied.Nonempty := fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hZero (w v : ℝ × ℝ) : rowPayoffOnLevels g R ((q,w),v) = 0 := by
      rw [rowPayoffOnLevels,dite_eq_left (hI hq)]
      change R.occupied.indicator (fun y => (R.row g).coefficient y *
        F y.1.1 ((R.row g).firstMove y.1.1 y.1.2) ((R.row g).secondMove y.1.1 y.1.2 y.2))
        ((x,w),v) = 0
      exact indicator_of_notMem (fun he => hEmpty ⟨_,he⟩) _
    simp_rw [row,hZero,integral_zero]
  have hPoint : ∀ᵐ q ∂η, |a q * Route.selectedSingleForkMixedPartExterior K tag hD .oneThermal q| ≤
      D.β ^ 4 * ∑ R ∈ Q, |row R q| := by
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) hJ] with q hq
    have hp : |sourcePrefactor D false| ≤ D.β ^ 4 :=
      (sourcePrefactor_bound D).trans (div_le_self (pow_nonneg D.positiveBeta.le 4) (by norm_num))
    rw [abs_mul, hEq q hq, abs_mul]
    calc
      _ ≤ |sourcePrefactor D false| * |∑ R ∈ Q, row R q| :=
        mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (ha q)
      _ ≤ _ := mul_le_mul hp (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
  have hInt := (integrable_finsetSum Q (fun R _ => hRow R)).const_mul (D.β ^ 4)
  have hNum : (Q.card : ℝ) ≤ Fintype.card SingleForkRowCode + 1 :=
    (by exact_mod_cast activeRows_card g : (Q.card : ℝ) ≤ Fintype.card SingleForkRowCode).trans
      (le_add_of_nonneg_right zero_le_one)
  calc
    _ ≤ ∫ q, |a q * Route.selectedSingleForkMixedPartExterior K tag hD .oneThermal q| ∂η :=
      (le_abs_self _).trans abs_integral_le_integral_abs
    _ ≤ ∫ q, D.β ^ 4 * ∑ R ∈ Q, |row R q| ∂η :=
      integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hInt hPoint
    _ = D.β ^ 4 * ∑ R ∈ Q, ∫ q, |row R q| ∂η := by
      rw [integral_const_mul, integral_finsetSum _ (fun R _ => hRow R)]
    _ ≤ D.β ^ 4 * ∑ _R ∈ Q, (768 * 28800) * B * logSize D.N ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun R _ => row_price unary domain clock mass hd hs hB hBmin hL hT
          g R η Measure.restrict_le_self)) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ D.β ^ 4 * ((Fintype.card SingleForkRowCode + 1) *
            ((768 * 28800) * B * logSize D.N ^ 2)) := by gcongr
        _ = _ := by ring

private theorem scheduled_oneThermal_price (receivers : ReceiveProjectionEstimatesV3Statement)
    (thermal : BandThermalTraceStatement) (slope : PenalizedSlopeSupportSlopeStatement)
    (transport : VarianceMapTransportStatement) :
    Route.SingleForkMixedOneThermalScheduledPriceV1Statement := by
  intro β hβ
  obtain ⟨c,hc,hTrace⟩ := thermal.2 β (zero_lt_one.trans hβ)
  let C₀ := max 1 c
  let W : ℝ := 768 * 28800 * ((Fintype.card SingleForkRowCode : ℝ) + 1)
  have hC₀ : 0 < C₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨W * β ^ 4 * C₀, c+2, by dsimp [W]; positivity, by positivity, 0, ?_⟩
  intro D K tag hEq _ htag hD j J hJ hband a _ ha
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    have h := transport D K tag hD
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact h
    | middle => exact h
  obtain ⟨hmom,hs⟩ := nonordinary_moment_and_floor slope D K tag htag hD
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  let B := C₀ * L ^ c / M
  have hM := clockPositive D clock.1.1
  have hL := logSize_ge_one D
  have hB : 0 ≤ B := by dsimp [B,M,L]; positivity
  have hLc : 1 ≤ L ^ c := Real.one_le_rpow hL hc.le
  have hBmin : M⁻¹ ≤ B := by
    rw [← one_div]
    apply div_le_div_of_nonneg_right _ hM.le
    exact (le_max_left 1 c).trans (le_mul_of_one_le_right hC₀.le hLc)
  have qBound (q : Level) (hq : q ∈ freeSupport D) :
      longitudinal D q + physicalThermalSquare D q ≤ B / cdf D q ^ 2 := by
    refine ((hTrace D hEq.symm hmom).1 q hq).trans ?_
    dsimp only [B,L,M]
    rw [div_div]
    gcongr
    exact le_max_right _ _
  have hLong (q : Level) (hq : q ∈ freeSupport D) : longitudinal D q ≤ B / cdf D q ^ 2 :=
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans (qBound q hq)
  have hTherm (q : Level) (hq : q ∈ freeSupport D) : physicalThermalSquare D q ≤ B / cdf D q ^ 2 :=
    (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans (qBound q hq)
  have h := selected_price_of_rows receivers.1 K tag hD clock mass hmom hs hB hBmin hLong hTherm
    J hJ (fun q hq => (hband hq).2) a ha
  refine h.trans_eq ?_
  change W * D.β ^ 4 * B * L ^ (2:ℕ) = W * β ^ 4 * C₀ * L ^ (c + 2) / M
  rw [Real.rpow_add (zero_lt_one.trans_le hL), Real.rpow_two, hEq]
  unfold B
  ring

end SKUpper

public theorem SKUpper.W.K_route_III_mixed_one_thermal_scheduled_price_V1_1b9f5d30eb55.main :
    SKUpper.ReceiveProjectionEstimatesV3Statement →
    SKUpper.PhysicalSourceEndpointStatement →
    SKUpper.BandThermalTraceStatement →
    SKUpper.PenalizedSlopeSupportSlopeStatement →
    SKUpper.VarianceMapTransportStatement →
    SKUpper.Route.SingleForkMixedOneThermalScheduledPriceV1Statement := by
  intro receivers _ thermal slope transport
  exact SKUpper.scheduled_oneThermal_price receivers thermal slope transport
