module
public import SKUpper.Statements.II.ScalarTransportUpper
public import SKUpper.Statements.II.ImageProfileExcessParts

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SKUpper

private theorem varianceGamma_range (β : ℝ) (hβ : 0 < β)
    (μ : Paper.ParisiMeasure) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
    HexagonPaper.scalarVarianceGamma (β ^ 2) μ q ∈ Icc (0 : ℝ) 1 := by
  have hd : 0 < β ^ 2 := sq_pos_of_pos hβ
  have hroot : Real.sqrt (β ^ 2) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hint := FRSB.integrable_M_sq (Real.sqrt (β ^ 2)) μ q hq
  have hbound (ω : Paper.BrownianSample) :
      ‖FRSB.M (Real.sqrt (β ^ 2)) μ q ω‖ ≤ 1 := by
    simp only [FRSB.M, FRSB.jetProcess, FRSB.parisiSpatialJet_one]
    exact Paper.norm_parisiGradient_le_one _ _ _
  have hnonneg : 0 ≤ HexagonPaper.scalarVarianceGamma (β ^ 2) μ q := by
    rw [HexagonPaper.scalarVarianceGamma, FRSB.Gamma]
    exact integral_nonneg (fun ω => sq_nonneg (FRSB.M (Real.sqrt (β ^ 2)) μ q ω))
  have hle : HexagonPaper.scalarVarianceGamma (β ^ 2) μ q ≤ 1 := by
    rw [HexagonPaper.scalarVarianceGamma, FRSB.Gamma]
    calc
      _ ≤ ∫ _ω, (1 : ℝ) ∂Paper.canonicalBrownianMeasure :=
        integral_mono hint (integrable_const 1) (fun ω => by
          have hb := hbound ω
          rw [Real.norm_eq_abs] at hb
          exact (sq_le_one_iff_abs_le_one _).2 hb)
      _ = 1 := by simp
  exact ⟨hnonneg, hle⟩

private theorem varianceGamma_strictMono (β : ℝ) (hβ : 0 < β)
    (μ : Paper.ParisiMeasure) :
    StrictMonoOn (HexagonPaper.scalarVarianceGamma (β ^ 2) μ) (Icc (0 : ℝ) 1) := by
  have hd : 0 < β ^ 2 := sq_pos_of_pos hβ
  have hroot : Real.sqrt (β ^ 2) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hcont : ContinuousOn (HexagonPaper.scalarVarianceGamma (β ^ 2) μ) (Icc (0 : ℝ) 1) := by
    change ContinuousOn (FRSB.Gamma (Real.sqrt (β ^ 2)) μ) (Icc (0 : ℝ) 1)
    exact FRSB.continuousOn_Gamma _ hroot μ
  apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) hcont
  intro q hq
  have hq' : q ∈ Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using hq
  have hderiv := HexagonPaper.scalar_variance_Gamma_hasDerivAt (β ^ 2) hd μ q hq'
  rw [hderiv.deriv]
  unfold HexagonPaper.scalarVarianceK
  exact mul_pos hd (FRSB.curvatureMoment2_pos (Real.sqrt (β ^ 2)) hroot μ
    ⟨hq'.1.le, hq'.2.le⟩)

private theorem varianceGamma_monoOn (β : ℝ) (hβ : 0 < β)
    (μ : Paper.ParisiMeasure) :
    MonotoneOn (HexagonPaper.scalarVarianceGamma (β ^ 2) μ) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases lt_or_eq_of_le hxy with hlt | heq
  · exact (varianceGamma_strictMono β hβ μ hx hy hlt).le
  · simpa [heq]

private def varianceGammaMap (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) :
    Paper.Overlap → Paper.Overlap := fun q =>
      ⟨HexagonPaper.scalarVarianceGamma (β ^ 2) μ (q : ℝ),
        varianceGamma_range β hβ μ q q.property⟩

private theorem varianceGammaMap_continuous (β : ℝ) (hβ : 0 < β)
    (μ : Paper.ParisiMeasure) : Continuous (varianceGammaMap β hβ μ) := by
  apply Continuous.subtype_mk
  · exact (continuousOn_iff_continuous_restrict.mp
      (by
        change ContinuousOn (FRSB.Gamma (Real.sqrt (β ^ 2)) μ) (Icc (0 : ℝ) 1)
        exact FRSB.continuousOn_Gamma _ (Real.sqrt_pos.2 (sq_pos_of_pos hβ)).ne' μ))

private theorem varianceGammaMap_strictMono (β : ℝ) (hβ : 0 < β)
    (μ : Paper.ParisiMeasure) : StrictMono (varianceGammaMap β hβ μ) := by
  intro x y hxy
  change (HexagonPaper.scalarVarianceGamma (β ^ 2) μ (x : ℝ)) <
    HexagonPaper.scalarVarianceGamma (β ^ 2) μ (y : ℝ)
  exact varianceGamma_strictMono β hβ μ x.property y.property hxy

private theorem parisiCDF_varianceGammaMap (β : ℝ) (hβ : 0 < β)
    (μ : Paper.ParisiMeasure) (q : Paper.Overlap) :
    Paper.parisiCDF ((μ.map (varianceGammaMap β hβ μ)))
        (varianceGammaMap β hβ μ q : ℝ) = Paper.parisiCDF μ q := by
  let g := varianceGammaMap β hβ μ
  have hg := varianceGammaMap_continuous β hβ μ
  have hpre : g ⁻¹' {x : Paper.Overlap | (x : ℝ) ≤ (g q : ℝ)} =
      {x : Paper.Overlap | (x : ℝ) ≤ (q : ℝ)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · intro hx
      by_contra hn
      have hqx : (q : ℝ) < (x : ℝ) := lt_of_not_ge hn
      have hlt := varianceGammaMap_strictMono β hβ μ hqx
      exact (not_lt_of_ge hx) hlt
    · intro hx
      exact (varianceGammaMap_strictMono β hβ μ).monotone hx
  unfold Paper.parisiCDF
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hg.measurable
      (isClosed_le continuous_subtype_val continuous_const).measurableSet,
    hpre]

private theorem parisiQuantile_varianceGammaMap (β : ℝ) (hβ : 0 < β)
    (μ : Paper.ParisiMeasure) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (QuantitativeFollowup.parisiQuantile (μ.map (varianceGammaMap β hβ μ)) u) =
      HexagonPaper.scalarVarianceGamma (β ^ 2) μ
        (QuantitativeFollowup.parisiQuantile μ u) := by
  let ν := μ.map (varianceGammaMap β hβ μ)
  let q := QuantitativeFollowup.parisiQuantile μ u
  let v := QuantitativeFollowup.parisiQuantile ν u
  have hq : q ∈ Icc (0 : ℝ) 1 := QuantitativeFollowup.parisiQuantile_mem μ u
  have hv : v ∈ Icc (0 : ℝ) 1 := QuantitativeFollowup.parisiQuantile_mem ν u
  have hlevel : QuantitativeFollowup.quantileLevel u = u :=
    QuantitativeFollowup.quantileLevel_eq ⟨hu.1.le, hu.2.le⟩
  have hcdfimage : Paper.parisiCDF ν
      (HexagonPaper.scalarVarianceGamma (β ^ 2) μ q) = Paper.parisiCDF μ q := by
    simpa only [ν, varianceGammaMap] using
      parisiCDF_varianceGammaMap β hβ μ ⟨q, hq⟩
  have hqcdf : u ≤ Paper.parisiCDF μ q := by
    simpa only [hlevel] using QuantitativeFollowup.quantileLevel_le_parisiCDF_quantile μ u
  have hupper : v ≤ HexagonPaper.scalarVarianceGamma (β ^ 2) μ q := by
    apply (QuantitativeFollowup.parisiQuantile_le_iff ν u _
      (varianceGamma_range β hβ μ q hq)).2
    rw [hlevel, hcdfimage]
    exact hqcdf
  have hlower : HexagonPaper.scalarVarianceGamma (β ^ 2) μ q ≤ v := by
    by_contra hn
    have hvlt : v < HexagonPaper.scalarVarianceGamma (β ^ 2) μ q := lt_of_not_ge hn
    have hzero : HexagonPaper.scalarVarianceGamma (β ^ 2) μ 0 = 0 := by
      rw [HexagonPaper.scalarVarianceGamma]
      exact FRSB.Gamma_initial_zero _ (Real.sqrt_pos.2 (sq_pos_of_pos hβ)).ne' μ
    have hvnonneg := hv.1
    have hcont : ContinuousOn (HexagonPaper.scalarVarianceGamma (β ^ 2) μ) (Icc 0 q) :=
      (by
        change ContinuousOn (FRSB.Gamma (Real.sqrt (β ^ 2)) μ) (Icc 0 q)
        exact (FRSB.continuousOn_Gamma _ (Real.sqrt_pos.2 (sq_pos_of_pos hβ)).ne' μ).mono
          (fun x hx => ⟨hx.1, hx.2.trans hq.2⟩))
    have hrange : v ∈ HexagonPaper.scalarVarianceGamma (β ^ 2) μ '' Icc 0 q := by
      apply intermediate_value_Icc hq.1 hcont
      constructor
      · simpa [hzero] using hvnonneg
      · exact hvlt.le
    obtain ⟨t, ht, htv⟩ := hrange
    have htphys : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hq.2⟩
    have htq : t < q := by
      by_contra hnq
      have hqt : q ≤ t := le_of_not_gt hnq
      have hle := varianceGamma_monoOn β hβ μ hq htphys hqt
      rw [htv] at hle
      exact (not_lt_of_ge hle) hvlt
    have hqle : q ≤ t := by
      apply (QuantitativeFollowup.parisiQuantile_le_iff μ u t htphys).2
      rw [hlevel]
      have hvle : v ≤ (varianceGammaMap β hβ μ ⟨t, htphys⟩ : ℝ) := by
        change v ≤ HexagonPaper.scalarVarianceGamma (β ^ 2) μ t
        rw [htv]
      have hquantile := (QuantitativeFollowup.parisiQuantile_le_iff ν u
        (varianceGammaMap β hβ μ ⟨t, htphys⟩ : ℝ)
        (varianceGamma_range β hβ μ t htphys)).1 (by simpa [ν, v] using hvle)
      rw [hlevel, parisiCDF_varianceGammaMap β hβ μ ⟨t, htphys⟩] at hquantile
      exact hquantile
    exact (not_le_of_gt htq) hqle
  exact le_antisymm hupper hlower

theorem W.K_5_1b_position_4f2b54154564.main :
    ScalarTransportUpperStatement → ImageProfileExcessPositionalStatement := by
  intro htransport β μ hβ
  let forwardMean : ℝ → ℝ := fun r =>
    HexagonPaper.scalarVarianceGamma (β ^ 2) μ (totalQuantile μ r : ℝ)
  have hQmeas : Measurable (totalQuantile μ) := by
    exact QuantitativeFollowup.parisiOverlapQuantile_measurable μ
  have hgammaCont : Continuous (varianceGammaMap β hβ μ) :=
    varianceGammaMap_continuous β hβ μ
  have hmeas : Measurable forwardMean := by
    change Measurable (fun r : ℝ =>
      (varianceGammaMap β hβ μ (totalQuantile μ r) : ℝ))
    exact (continuous_subtype_val.comp hgammaCont).measurable.comp hQmeas
  have hqmono : Monotone (fun r : ℝ => (totalQuantile μ r : ℝ)) := by
    intro r s hrs
    exact QuantitativeFollowup.parisiQuantile_monotone μ hrs
  have hgammaMono := varianceGamma_monoOn β hβ μ
  have hmonoon : MonotoneOn forwardMean (Ioo (0 : ℝ) 1) := by
    intro r hr s hs hrs
    change HexagonPaper.scalarVarianceGamma (β ^ 2) μ (totalQuantile μ r : ℝ) ≤
      HexagonPaper.scalarVarianceGamma (β ^ 2) μ (totalQuantile μ s : ℝ)
    exact hgammaMono (QuantitativeFollowup.parisiQuantile_mem μ r)
      (QuantitativeFollowup.parisiQuantile_mem μ s) (hqmono hrs)
  have hrange : ∀ r ∈ Ioo (0 : ℝ) 1, forwardMean r ∈ Icc 0 1 := by
    intro r hr
    exact varianceGamma_range β hβ μ _ (QuantitativeFollowup.parisiQuantile_mem μ r)
  let ν : Paper.ParisiMeasure := μ.map (varianceGammaMap β hβ μ)
  have hquantile : ∀ᵐ r ∂freeRanks 0, (totalQuantile ν r : ℝ) = forwardMean r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr' : r ∈ Ioo (0 : ℝ) 1 := by simpa using hr
    change QuantitativeFollowup.parisiQuantile ν r = forwardMean r
    exact parisiQuantile_varianceGammaMap β hβ μ r hr'
  have hE : 0 ≤ scalarExcess β μ := by
    unfold scalarExcess
    rw [Paper.parisiPDEValue_eq_finiteStep β hβ.ne' 0]
    exact sub_nonneg.mpr (Paper.parisiValue_le_parisiPDEFunctional β hβ.ne' 0 μ)
  have hIbound :
      (∫ r, ((totalQuantile μ r : ℝ) - forwardMean r) ^ 2 ∂freeRanks 0) ≤
        4 * scalarExcess β μ / β ^ 2 := by
    let q : ℝ → ℝ := fun r => (totalQuantile μ r : ℝ)
    let I : ℝ := ∫ r, (q r - forwardMean r) ^ 2 ∂freeRanks 0
    have hfirst :
        (∫ r, (q r - forwardMean r) *
          ((totalQuantile ν r : ℝ) - q r) ∂freeRanks 0) = -I := by
      calc
        _ = ∫ r, -((q r - forwardMean r) ^ 2) ∂freeRanks 0 := by
          apply integral_congr_ae
          filter_upwards [hquantile] with r hr
          rw [hr]
          ring
        _ = -I := by rw [integral_neg]
    have hsecond :
        (∫ r, ((totalQuantile ν r : ℝ) - q r) ^ 2 ∂freeRanks 0) = I := by
      apply integral_congr_ae
      filter_upwards [hquantile] with r hr
      rw [hr]
      ring
    have hlower : -scalarExcess β μ ≤
        β ^ 2 / 2 * (∫ r, (q r - forwardMean r) *
          ((totalQuantile ν r : ℝ) - q r) ∂freeRanks 0) +
        β ^ 2 / 4 * (∫ r, ((totalQuantile ν r : ℝ) - q r) ^ 2 ∂freeRanks 0) := by
      have hval : Paper.parisiPDEValue β 0 ≤ Paper.parisiPDEFunctional β 0 ν := by
        rw [Paper.parisiPDEValue_eq_finiteStep β hβ.ne' 0]
        exact Paper.parisiValue_le_parisiPDEFunctional β hβ.ne' 0 ν
      have hleft : -scalarExcess β μ ≤
          Paper.parisiPDEFunctional β 0 ν - Paper.parisiPDEFunctional β 0 μ := by
        unfold scalarExcess
        linarith
      have ht := htransport β hβ μ ν
      change Paper.parisiPDEFunctional β 0 ν - Paper.parisiPDEFunctional β 0 μ ≤ _ at ht
      exact hleft.trans ht
    have hmul : β ^ 2 / 4 * I ≤ scalarExcess β μ := by
      rw [hfirst, hsecond] at hlower
      linarith
    have hβsq : 0 < β ^ 2 := sq_pos_of_pos hβ
    change I ≤ 4 * scalarExcess β μ / β ^ 2
    apply (le_div_iff₀ hβsq).2
    dsimp [I] at hmul ⊢
    nlinarith [hmul]
  have hsqrt : Real.sqrt (∫ r, ((totalQuantile μ r : ℝ) - forwardMean r) ^ 2 ∂freeRanks 0) ≤
      2 * Real.sqrt (scalarExcess β μ) / β := by
    have hroot := Real.sqrt_le_sqrt hIbound
    have hsimp : Real.sqrt (4 * scalarExcess β μ / β ^ 2) =
        2 * Real.sqrt (scalarExcess β μ) / β := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
        Real.sqrt_sq hβ.le]
      norm_num
    simpa [hsimp] using hroot
  refine ⟨hmeas, hmonoon, hrange, ⟨ν, hquantile⟩, hsqrt⟩

end SKUpper

end
