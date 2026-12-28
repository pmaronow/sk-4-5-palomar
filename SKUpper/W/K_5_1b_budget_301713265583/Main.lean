module
public import SKUpper.Statements.II.ScalarTransportUpper
public import SKUpper.Statements.II.ImageProfileExcessParts
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Statements.I.HardTrialConstruction
public import SKUpper.Statements.I.HardTrialBudget
public import SKUpper.Statements.I.MiddleTrialConstruction

open MeasureTheory Set Filter

private theorem imageQuantile_eq (D : SKUpper.Trial)
    (hgeom : SKUpper.VarianceClockGeometry D)
    (hmass : SKUpper.VarianceClockMassTransport D) {r : ℝ}
    (_hr : r ∈ Set.Icc (0 : ℝ) 1) :
    SKUpper.totalQuantile (SKUpper.imageProfile D) r =
      SKUpper.varianceMap D (SKUpper.totalQuantile D.profile.val r) := by
  rcases hgeom with ⟨hdom, hinc, hspeed, ⟨e, he⟩, hstrict, hzero, hone, hlip, hform, hmean, hratio⟩
  let μ := D.profile.val
  let q : SKUpper.Level := SKUpper.totalQuantile μ r
  let y : SKUpper.Level := SKUpper.totalQuantile (SKUpper.imageProfile D) r
  have hcdf (z : SKUpper.Level) :
      Paper.parisiCDF (SKUpper.imageProfile D) (SKUpper.varianceMap D z) =
        Paper.parisiCDF μ z := by
    simpa [SKUpper.imageCDF, SKUpper.cdf, μ] using (hmass.1 z).1
  have hqlo : (QuantitativeFollowup.parisiQuantile μ r : ℝ) ≤ (e.symm y : ℝ) := by
    apply (QuantitativeFollowup.parisiQuantile_le_iff μ r (e.symm y) (e.symm y).property).2
    calc
      QuantitativeFollowup.quantileLevel r ≤
          Paper.parisiCDF (SKUpper.imageProfile D) (y : ℝ) :=
        QuantitativeFollowup.quantileLevel_le_parisiCDF_quantile (SKUpper.imageProfile D) r
      _ = Paper.parisiCDF (SKUpper.imageProfile D)
            (SKUpper.varianceMap D (e.symm y) : ℝ) := by
          rw [← he (e.symm y), e.apply_symm_apply]
      _ = Paper.parisiCDF μ (e.symm y : ℝ) := hcdf (e.symm y)
  have hylo : (QuantitativeFollowup.parisiQuantile (SKUpper.imageProfile D) r : ℝ) ≤
      (SKUpper.varianceMap D q : ℝ) := by
    apply (QuantitativeFollowup.parisiQuantile_le_iff (SKUpper.imageProfile D) r
      (SKUpper.varianceMap D q) (SKUpper.varianceMap D q).property).2
    rw [hcdf q]
    exact QuantitativeFollowup.quantileLevel_le_parisiCDF_quantile μ r
  have hqle : q ≤ e.symm y := by
    exact hqlo
  have hmono := hstrict.monotone hqle
  have hrel : SKUpper.varianceMap D (e.symm y) = y := by
    rw [← he (e.symm y), e.apply_symm_apply]
  have hmonoVal : (SKUpper.varianceMap D q : ℝ) ≤ (SKUpper.varianceMap D (e.symm y) : ℝ) := by exact_mod_cast hmono
  have hle : (SKUpper.varianceMap D q : ℝ) ≤ (y : ℝ) := by
    rw [hrel] at hmonoVal
    exact hmonoVal
  apply Subtype.ext
  change (QuantitativeFollowup.parisiQuantile (SKUpper.imageProfile D) r : ℝ) = _
  exact le_antisymm hylo hle

private theorem varianceDistance_bound (D : SKUpper.Trial)
    (hgeom : SKUpper.VarianceClockGeometry D)
    (hmass : SKUpper.VarianceClockMassTransport D)
    {b : ℝ} (hMismatch : (∫ q, (SKUpper.expectedSelfOverlap D q - (q : ℝ)) ^ 2 ∂SKUpper.freeMeasure D) ≤ b ^ 2)
    (hρ : 0 < D.ρ) (hb : 0 ≤ b) :
    Real.sqrt (∫ r, ((SKUpper.totalQuantile (SKUpper.imageProfile D) r : ℝ) -
      (SKUpper.totalQuantile D.profile.val r : ℝ)) ^ 2 ∂SKUpper.freeRanks 0) ≤ b := by
  rcases hgeom with ⟨hdom, hinc, hspeed, ⟨e, he⟩, hstrict, hzero, hone, hlip, hform, hmean, hratio⟩
  let μ := D.profile.val
  let f : SKUpper.Level → ℝ := fun q =>
    ((SKUpper.varianceMap D q : ℝ) - (q : ℝ)) ^ 2
  have hmap : (SKUpper.freeRanks 0).map (SKUpper.totalQuantile μ) = μ := by
    change (volume.restrict (Set.Ioo (0 : ℝ) (1 - 0))).map
      (QuantitativeFollowup.parisiOverlapQuantile μ) = μ
    rw [show Set.Ioo (0 : ℝ) (1 - 0) = Set.Ioo 0 1 by norm_num,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    simpa [QuantitativeFollowup.unitQuantileLaw] using
      QuantitativeFollowup.parisiOverlapQuantile_map_unitLaw μ
  have hfmeas : Measurable f := by
    have hvm : Measurable (SKUpper.varianceMap D) := hstrict.monotone.measurable
    dsimp [f]
    exact ((measurable_subtype_coe.comp hvm).sub measurable_subtype_coe).pow_const 2
  have htotal :
      (∫ r, f (SKUpper.totalQuantile μ r) ∂SKUpper.freeRanks 0) =
        ∫ q, f q ∂μ := by
    rw [← hmap]
    exact (MeasureTheory.integral_map
      (QuantitativeFollowup.parisiOverlapQuantile_measurable μ).aemeasurable
      hfmeas.aestronglyMeasurable).symm
  have hs : D.s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hroot :
      ENNReal.ofReal D.s • Measure.dirac (QuantitativePaper.zeroOverlap : SKUpper.Level) +
        SKUpper.freeMeasure D = μ := by
    simpa [SKUpper.freeMeasure, μ] using
      QuantitativeFollowup.root_add_parisiFreeMeasure μ D.s hs D.profile.property
  have hzeroF : f (QuantitativePaper.zeroOverlap : SKUpper.Level) = 0 := by
    dsimp [f]
    have hz : SKUpper.varianceMap D (QuantitativePaper.zeroOverlap : SKUpper.Level) = 0 := by
      simpa [QuantitativePaper.zeroOverlap] using hzero
    rw [hz]
    simp [QuantitativePaper.zeroOverlap]
  have hbound : ∀ q : SKUpper.Level, ‖f q‖ ≤ 1 := by
    intro q
    have hq := q.property
    have hq' := (SKUpper.varianceMap D q).property
    have hdiff : |(SKUpper.varianceMap D q : ℝ) - (q : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [hq.1, hq.2, hq'.1, hq'.2]
    dsimp [f]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_one_iff_abs_le_one _).2 hdiff
  letI : IsFiniteMeasure (SKUpper.freeMeasure D) := by
    change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure μ D.s)
    exact QuantitativeFollowup.parisiFreeMeasure_finite μ D.s
  letI : IsFiniteMeasure
      (ENNReal.ofReal D.s • Measure.dirac (QuantitativePaper.zeroOverlap : SKUpper.Level)) := by
    constructor
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.ofReal_lt_top
  have hIntμ : Integrable f μ :=
    (integrable_const (1 : ℝ)).mono' hfmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  have hIntFree : Integrable f (SKUpper.freeMeasure D) :=
    (integrable_const (1 : ℝ)).mono' hfmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  have hIntRoot : Integrable f
      (ENNReal.ofReal D.s • Measure.dirac (QuantitativePaper.zeroOverlap : SKUpper.Level)) :=
    (integrable_const (1 : ℝ)).mono' hfmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  have hrootI :
      (∫ q, f q ∂(ENNReal.ofReal D.s • Measure.dirac
        (QuantitativePaper.zeroOverlap : SKUpper.Level))) = 0 := by
    simp [MeasureTheory.integral_smul_measure, hzeroF]
  have hfree : (∫ q, f q ∂μ) = ∫ q, f q ∂SKUpper.freeMeasure D := by
    calc
      (∫ q, f q ∂μ) =
          ∫ q, f q ∂(ENNReal.ofReal D.s • Measure.dirac
            (QuantitativePaper.zeroOverlap : SKUpper.Level) + SKUpper.freeMeasure D) := by
              rw [← hroot]
      _ = (∫ q, f q ∂(ENNReal.ofReal D.s • Measure.dirac
            (QuantitativePaper.zeroOverlap : SKUpper.Level))) +
            ∫ q, f q ∂SKUpper.freeMeasure D := MeasureTheory.integral_add_measure hIntRoot hIntFree
      _ = ∫ q, f q ∂SKUpper.freeMeasure D := by
            rw [hrootI, zero_add]
  have hmeasure :
      (∫ r, f (SKUpper.totalQuantile μ r) ∂SKUpper.freeRanks 0) ≤ b ^ 2 := by
    rw [htotal, hfree]
    have hc : 0 ≤ SKUpper.incidentVariance D / SKUpper.scalarSpeed D :=
      div_nonneg hinc.le hspeed.le
    have hfield : 0 < SKUpper.fieldSpeed D.β D.ρ :=
      mul_pos (sq_pos_of_pos D.positiveBeta) hρ
    have hspeedFormula : SKUpper.scalarSpeed D =
        SKUpper.fieldSpeed D.β D.ρ + SKUpper.incidentVariance D := by
      rfl
    have hratioLe : SKUpper.incidentVariance D / SKUpper.scalarSpeed D ≤ 1 := by
      apply (div_le_iff₀ hspeed).2
      rw [hspeedFormula]
      linarith
    have hcont : Continuous (SKUpper.expectedSelfOverlap D) := by
      dsimp [SKUpper.expectedSelfOverlap]
      exact QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β
        (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D)
    have hmismeas : Measurable (fun q : SKUpper.Level =>
        (SKUpper.expectedSelfOverlap D q - (q : ℝ)) ^ 2) := by
      exact (hcont.measurable.sub measurable_subtype_coe).pow_const 2
    have hmisbound : ∀ q : SKUpper.Level,
        ‖(SKUpper.expectedSelfOverlap D q - (q : ℝ)) ^ 2‖ ≤ 1 := by
      intro q
      have hmeanq := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N)
        D.profile.val D.β (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D) q
      change 0 ≤ SKUpper.expectedSelfOverlap D q ∧
        SKUpper.expectedSelfOverlap D q ≤ 1 at hmeanq
      have hq := q.property
      have hd : |SKUpper.expectedSelfOverlap D q - (q : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith [hmeanq.1, hmeanq.2, hq.1, hq.2]
      change |(SKUpper.expectedSelfOverlap D q - (q : ℝ)) ^ 2| ≤ 1
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).2 hd
    have hIntMis : Integrable
        (fun q : SKUpper.Level => (SKUpper.expectedSelfOverlap D q - (q : ℝ)) ^ 2)
        (SKUpper.freeMeasure D) :=
      (integrable_const (1 : ℝ)).mono' hmismeas.aestronglyMeasurable
        (Filter.Eventually.of_forall hmisbound)
    have hpoint : ∀ᵐ q ∂SKUpper.freeMeasure D,
        f q ≤ (SKUpper.expectedSelfOverlap D q - (q : ℝ)) ^ 2 := by
      filter_upwards [(SKUpper.freeMeasure D).support_mem_ae] with q hq
      have hdisp := (hratio.1 q hq).2.2
      dsimp [f]
      rw [hdisp]
      have hc2 : (SKUpper.incidentVariance D / SKUpper.scalarSpeed D) ^ 2 ≤ 1 := by
        nlinarith [hc, hratioLe]
      have hsq := sq_nonneg (SKUpper.expectedSelfOverlap D q - (q : ℝ))
      nlinarith [mul_le_mul_of_nonneg_right hc2 hsq]
    have hmono := integral_mono_ae hIntFree hIntMis hpoint
    exact hmono.trans hMismatch
  have htarget :
      (∫ r, ((SKUpper.totalQuantile (SKUpper.imageProfile D) r : ℝ) -
        (SKUpper.totalQuantile μ r : ℝ)) ^ 2 ∂SKUpper.freeRanks 0) =
        ∫ r, f (SKUpper.totalQuantile μ r) ∂SKUpper.freeRanks 0 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) 1 := by
      exact ⟨hr.1.le, by linarith [hr.2]⟩
    rw [imageQuantile_eq D ⟨hdom, hinc, hspeed,
      ⟨e, he⟩, hstrict, hzero, hone, hlip, hform, hmean, hratio⟩ hmass hr']
  have hsq :
      (∫ r, ((SKUpper.totalQuantile (SKUpper.imageProfile D) r : ℝ) -
        (SKUpper.totalQuantile μ r : ℝ)) ^ 2 ∂SKUpper.freeRanks 0) ≤ b ^ 2 := by
    rw [htarget]
    exact hmeasure
  have hnonneg : 0 ≤
      ∫ r, ((SKUpper.totalQuantile (SKUpper.imageProfile D) r : ℝ) -
        (SKUpper.totalQuantile μ r : ℝ)) ^ 2 ∂SKUpper.freeRanks 0 :=
    integral_nonneg fun _ => sq_nonneg _
  calc
    Real.sqrt (∫ r, ((SKUpper.totalQuantile (SKUpper.imageProfile D) r : ℝ) -
        (SKUpper.totalQuantile μ r : ℝ)) ^ 2 ∂SKUpper.freeRanks 0) ≤ Real.sqrt (b ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = b := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hb]

private theorem sq_le_of_six {x c B : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (h : x ^ 6 ≤ c ^ 3 * B ^ 3) : x ^ 2 ≤ c * B := by
  have h' : (x ^ 2) ^ 3 ≤ (c * B) ^ 3 := by
    rw [mul_pow]
    calc (x ^ 2) ^ 3 = x ^ 6 := by ring
      _ ≤ _ := h
  exact (pow_le_pow_iff_left₀ (sq_nonneg x) (mul_nonneg hc hB) (by norm_num)).1 h'

private theorem base_cube (N : ℕ) (β ρ : ℝ) (hM : 0 < SKUpper.clockMass N β ρ) :
    SKUpper.baseDefect N β ρ ^ 3 * SKUpper.clockMass N β ρ ^ 2 = 1 := by
  unfold SKUpper.baseDefect
  rw [← Real.rpow_natCast (SKUpper.clockMass N β ρ ^ (-(2 / 3 : ℝ))) 3,
    ← Real.rpow_mul hM.le, ← Real.rpow_natCast (SKUpper.clockMass N β ρ) 2,
    ← Real.rpow_add hM]
  norm_num

private theorem six_bound {x β B M : ℝ} (hx : 0 ≤ x) (hβ : 1 ≤ β) (hB : 0 ≤ B)
    (hBM : B ^ 3 * M ^ 2 = 1) (h : x ^ 6 * M ^ 2 ≤ β ^ 4) : x ^ 2 ≤ β ^ 2 * B := by
  apply sq_le_of_six hx (by positivity) hB
  have hB3 : 0 ≤ B ^ 3 := by positivity
  have h46 : β ^ 4 ≤ (β ^ 2) ^ 3 := by
    have : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ hβ
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ β) 4]
  calc x ^ 6 = (x ^ 6 * M ^ 2) * B ^ 3 := by
        rw [show (x ^ 6 * M ^ 2) * B ^ 3 = x ^ 6 * (B ^ 3 * M ^ 2) by ring, hBM, mul_one]
    _ ≤ β ^ 4 * B ^ 3 := mul_le_mul_of_nonneg_right h hB3
    _ ≤ (β ^ 2) ^ 3 * B ^ 3 := mul_le_mul_of_nonneg_right h46 hB3

private theorem ramp_scale (N : ℕ) (hN : 0 < N) {β ρ : ℝ} (hβ : 1 ≤ β) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) : SKUpper.rampWeight N ^ 2 ≤ β ^ 2 * SKUpper.baseDefect N β ρ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hM : 0 < SKUpper.clockMass N β ρ := by
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    have : 0 < β := by linarith
    positivity
  have hB : 0 ≤ SKUpper.baseDefect N β ρ := by
    unfold SKUpper.baseDefect; exact Real.rpow_nonneg hM.le _
  have hr0 : 0 ≤ SKUpper.rampWeight N := by
    unfold SKUpper.rampWeight; exact Real.rpow_nonneg hNpos.le _
  have hr : SKUpper.rampWeight N * (N : ℝ) ^ 3 = 1 := by
    unfold SKUpper.rampWeight
    rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hNpos]
    norm_num
  have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
  have hr1 : SKUpper.rampWeight N ≤ 1 := by nlinarith
  have hrN : SKUpper.rampWeight N * N ≤ 1 := by
    have : SKUpper.rampWeight N * N * (N : ℝ) ^ 2 = 1 := by rw [← hr]; ring
    nlinarith [mul_nonneg hr0 hNpos.le]
  apply six_bound hr0 hβ hB (base_cube N β ρ hM)
  unfold SKUpper.clockMass SKUpper.fieldSpeed
  have heq : SKUpper.rampWeight N ^ 6 * ((N : ℝ) * (β ^ 2 * ρ)) ^ 2 =
      ((SKUpper.rampWeight N * N) ^ 2 * SKUpper.rampWeight N ^ 4 * ρ ^ 2) * β ^ 4 := by ring
  rw [heq]
  have h1 : (SKUpper.rampWeight N * N) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hrN
  have h2 : SKUpper.rampWeight N ^ 4 ≤ 1 := pow_le_one₀ hr0 hr1
  have h3 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have h12 : (SKUpper.rampWeight N * N) ^ 2 * SKUpper.rampWeight N ^ 4 ≤ 1 :=
    mul_le_one₀ h1 (by positivity) h2
  have h123 : (SKUpper.rampWeight N * N) ^ 2 * SKUpper.rampWeight N ^ 4 * ρ ^ 2 ≤ 1 :=
    mul_le_one₀ h12 (by positivity) h3
  have hβ4 : 0 ≤ β ^ 4 := by positivity
  nlinarith

private theorem hard_scale (N : ℕ) (hN : 0 < N) {β ρ : ℝ} (hβ : 1 ≤ β) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hρe : SKUpper.hardStart N ≤ ρ) :
    SKUpper.hardRadius N ρ ^ 2 ≤ 4 * β ^ 2 * SKUpper.baseDefect N β ρ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hM : 0 < SKUpper.clockMass N β ρ := by
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    have : 0 < β := by linarith
    positivity
  have hB : 0 ≤ SKUpper.baseDefect N β ρ := by
    unfold SKUpper.baseDefect; exact Real.rpow_nonneg hM.le _
  set e := SKUpper.endpointWidth N with he_def
  have he0 : 0 < e := by
    rw [he_def]; unfold SKUpper.endpointWidth; exact Real.rpow_pos_of_pos hNpos _
  have he5 : e ^ 5 * (N : ℝ) = 1 := by
    rw [he_def]; unfold SKUpper.endpointWidth
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hNpos.le]
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]
    norm_num
  have hρe' : e ^ 2 ≤ ρ := by simpa [SKUpper.hardStart, he_def] using hρe
  have hx0 : 0 ≤ e ^ 3 / ρ := by positivity
  have hx : (e ^ 3 / ρ) ^ 2 ≤ β ^ 2 * SKUpper.baseDefect N β ρ := by
    apply six_bound hx0 hβ hB (base_cube N β ρ hM)
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    have heq : (e ^ 3 / ρ) ^ 6 * ((N : ℝ) * (β ^ 2 * ρ)) ^ 2 =
        ((e ^ 2 / ρ) ^ 4 * (e ^ 5 * N) ^ 2) * β ^ 4 := by
      field_simp
    rw [heq, he5]
    have h1 : e ^ 2 / ρ ≤ 1 := (div_le_one hρ0).2 hρe'
    have h2 : (e ^ 2 / ρ) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    have hβ4 : 0 ≤ β ^ 4 := by positivity
    nlinarith
  have hr := ramp_scale N hN hβ hρ0 hρ1
  have hrad : SKUpper.hardRadius N ρ = e ^ 3 / ρ + SKUpper.rampWeight N := by
    unfold SKUpper.hardRadius SKUpper.bandScale SKUpper.hardStart
    rw [← he_def]
    field_simp
  rw [hrad]
  nlinarith [sq_nonneg (e ^ 3 / ρ - SKUpper.rampWeight N)]

private theorem cs_real {I A J a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : A ≤ a ^ 2)
    (hJ : J ≤ b ^ 2)
    (h : ∀ s t : ℝ, 0 < s → 0 < t → 2 * s * t * I ≤ t ^ 2 * A + s ^ 2 * J) :
    I ≤ a * b := by
  by_contra hlt
  push Not at hlt
  have hδ : 0 < I - a * b := by linarith
  set ε := min 1 ((I - a * b) / (a + b + 3)) with hε_def
  have hε0 : 0 < ε := lt_min one_pos (div_pos hδ (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ (I - a * b) / (a + b + 3) := min_le_right _ _
  have hε3 : ε * (a + b + 3) ≤ I - a * b := by rwa [le_div_iff₀ (by linarith)] at hε2
  have key := h (a + ε) (b + ε) (by linarith) (by linarith)
  have hA' : A ≤ (a + ε) ^ 2 := hA.trans (pow_le_pow_left₀ ha (by linarith) 2)
  have hJ' : J ≤ (b + ε) ^ 2 := hJ.trans (pow_le_pow_left₀ hb (by linarith) 2)
  have h2 : (b + ε) ^ 2 * A + (a + ε) ^ 2 * J ≤ 2 * ((a + ε) * (b + ε)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hA' (sq_nonneg (b + ε))
    have := mul_le_mul_of_nonneg_left hJ' (sq_nonneg (a + ε))
    nlinarith
  have hst : 0 < (a + ε) * (b + ε) := by positivity
  have hI : I ≤ (a + ε) * (b + ε) := by
    have h3 : (2 * ((a + ε) * (b + ε))) * I ≤
        (2 * ((a + ε) * (b + ε))) * ((a + ε) * (b + ε)) := by
      nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have : (a + ε) * (b + ε) ≤ a * b + ε * (a + b + 2) := by nlinarith
  nlinarith

private theorem integral_mul_le_of_sqrt {m : Measure ℝ} [IsFiniteMeasure m] {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f m) (hg : AEStronglyMeasurable g m)
    (hf1 : ∀ᵐ r ∂m, |f r| ≤ 1) (hg1 : ∀ᵐ r ∂m, |g r| ≤ 1) {a b : ℝ}
    (ha : Real.sqrt (∫ r, f r ^ 2 ∂m) ≤ a) (hb : Real.sqrt (∫ r, g r ^ 2 ∂m) ≤ b) :
    ∫ r, f r * g r ∂m ≤ a * b := by
  have hf2 : Integrable (fun r => f r ^ 2) m :=
    (integrable_const (1 : ℝ)).mono' (hf.pow 2) (by
      filter_upwards [hf1] with r hr
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hr)
  have hg2 : Integrable (fun r => g r ^ 2) m :=
    (integrable_const (1 : ℝ)).mono' (hg.pow 2) (by
      filter_upwards [hg1] with r hr
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hr)
  have hfg : Integrable (fun r => f r * g r) m :=
    (integrable_const (1 : ℝ)).mono' (hf.mul hg) (by
      filter_upwards [hf1, hg1] with r hr hr'
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ hr (abs_nonneg _) hr')
  have hA0 : 0 ≤ ∫ r, f r ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
  have hJ0 : 0 ≤ ∫ r, g r ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
  have ha0 : 0 ≤ a := (Real.sqrt_nonneg _).trans ha
  have hb0 : 0 ≤ b := (Real.sqrt_nonneg _).trans hb
  refine cs_real (A := ∫ r, f r ^ 2 ∂m) (J := ∫ r, g r ^ 2 ∂m) ha0 hb0 ?_ ?_ ?_
  · rw [← Real.sq_sqrt hA0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
  · rw [← Real.sq_sqrt hJ0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  · intro s t _ _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf2.const_mul _) (hg2.const_mul _)]
    apply integral_mono_ae (hfg.const_mul _) ((hf2.const_mul _).add (hg2.const_mul _))
    filter_upwards with r
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (t * f r - s * g r)]

private theorem core_bounds
    (hscalar : SKUpper.ScalarTransportUpperStatement)
    (hpos : SKUpper.ImageProfileExcessPositionalStatement)
    (D : SKUpper.Trial) (hgeom : SKUpper.VarianceClockGeometry D)
    (hmass : SKUpper.VarianceClockMassTransport D) {β b : ℝ} (hβ : 0 < β) (hb : 0 ≤ b)
    (hMismatch : (∫ q, (SKUpper.expectedSelfOverlap D q - (q : ℝ)) ^ 2
      ∂SKUpper.freeMeasure D) ≤ b ^ 2) :
    (∀ᵐ r ∂SKUpper.freeRanks 0, SKUpper.totalQuantile (SKUpper.imageProfile D) r =
      SKUpper.varianceMap D (SKUpper.totalQuantile D.profile.val r)) ∧
    Real.sqrt (∫ r, ((SKUpper.totalQuantile (SKUpper.imageProfile D) r : ℝ) -
      (SKUpper.totalQuantile D.profile.val r : ℝ)) ^ 2 ∂SKUpper.freeRanks 0) ≤ b ∧
    SKUpper.scalarExcess β (SKUpper.imageProfile D) ≤
      SKUpper.scalarExcess β D.profile.val +
        β * Real.sqrt (SKUpper.scalarExcess β D.profile.val) * b + β ^ 2 / 4 * b ^ 2 := by
  have hρ : 0 < D.ρ := hgeom.1.1
  have hae : ∀ᵐ r ∂SKUpper.freeRanks 0, SKUpper.totalQuantile (SKUpper.imageProfile D) r =
      SKUpper.varianceMap D (SKUpper.totalQuantile D.profile.val r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact imageQuantile_eq D hgeom hmass ⟨hr.1.le, by linarith [hr.2]⟩
  have hdist := varianceDistance_bound D hgeom hmass hMismatch hρ hb
  refine ⟨hae, hdist, ?_⟩
  have hP := hpos β D.profile.val hβ
  dsimp only at hP
  obtain ⟨hGm, -, hGb, -, hGs⟩ := hP
  have hS := hscalar β hβ D.profile.val (SKUpper.imageProfile D)
  haveI : IsFiniteMeasure (SKUpper.freeRanks 0) := by
    unfold SKUpper.freeRanks; infer_instance
  have hQm : Measurable (fun r => (SKUpper.totalQuantile D.profile.val r : ℝ)) :=
    measurable_subtype_coe.comp
      (QuantitativeFollowup.parisiOverlapQuantile_measurable D.profile.val)
  have hQνm : Measurable (fun r => (SKUpper.totalQuantile (SKUpper.imageProfile D) r : ℝ)) :=
    measurable_subtype_coe.comp
      (QuantitativeFollowup.parisiOverlapQuantile_measurable (SKUpper.imageProfile D))
  have hI := integral_mul_le_of_sqrt (m := SKUpper.freeRanks 0)
    (f := fun r => (SKUpper.totalQuantile D.profile.val r : ℝ) -
      HexagonPaper.scalarVarianceGamma (β ^ 2) D.profile.val
        (SKUpper.totalQuantile D.profile.val r : ℝ))
    (g := fun r => (SKUpper.totalQuantile (SKUpper.imageProfile D) r : ℝ) -
      (SKUpper.totalQuantile D.profile.val r : ℝ))
    (hQm.sub hGm).aestronglyMeasurable (hQνm.sub hQm).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have h1 := hGb r ⟨hr.1, by linarith [hr.2]⟩
      have hq := (SKUpper.totalQuantile D.profile.val r).property
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, hq.1, hq.2])
    (Filter.Eventually.of_forall fun r => by
      have hq := (SKUpper.totalQuantile D.profile.val r).property
      have hq' := (SKUpper.totalQuantile (SKUpper.imageProfile D) r).property
      rw [abs_le]
      constructor <;> linarith [hq.1, hq.2, hq'.1, hq'.2])
    hGs hdist
  have hJ0 : 0 ≤ ∫ r, ((SKUpper.totalQuantile (SKUpper.imageProfile D) r : ℝ) -
      (SKUpper.totalQuantile D.profile.val r : ℝ)) ^ 2 ∂SKUpper.freeRanks 0 :=
    integral_nonneg fun _ => sq_nonneg _
  have hJ : (∫ r, ((SKUpper.totalQuantile (SKUpper.imageProfile D) r : ℝ) -
      (SKUpper.totalQuantile D.profile.val r : ℝ)) ^ 2 ∂SKUpper.freeRanks 0) ≤ b ^ 2 := by
    rw [← Real.sq_sqrt hJ0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ β ^ 2 / 2))
    (mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ β ^ 2 / 4))
  have hcalc : β ^ 2 / 2 * (2 * Real.sqrt (SKUpper.scalarExcess β D.profile.val) / β * b) =
      β * Real.sqrt (SKUpper.scalarExcess β D.profile.val) * b := by
    field_simp
  have hEdiff : SKUpper.scalarExcess β (SKUpper.imageProfile D) =
      SKUpper.scalarExcess β D.profile.val +
        (Paper.parisiPDEFunctional β 0 (SKUpper.imageProfile D) -
          Paper.parisiPDEFunctional β 0 D.profile.val) := by
    unfold SKUpper.scalarExcess; ring
  linarith [hS.trans hsum]

private theorem budget_arith {β E b B Cb Cm : ℝ} (hβ : 0 < β) (hE0 : 0 ≤ E)
    (hE : E ≤ Cb * B) (hb2 : b ^ 2 ≤ 4 * β ^ 2 * B) (hB : 0 ≤ B) (hCm : 0 ≤ Cm) (hb : 0 ≤ b) :
    E + β * Real.sqrt E * b + β ^ 2 / 4 * b ^ 2 ≤
      ((1 + β / 2) * Cb + (β / 2 + β ^ 2 / 4) * (4 * β ^ 2) + (2 + β ^ 2) + Cm) * B := by
  have hs : Real.sqrt E * b ≤ (E + b ^ 2) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt E - b), Real.sq_sqrt hE0]
  have h1 : β * Real.sqrt E * b ≤ β * ((E + b ^ 2) / 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs hβ.le
  have h2 : (1 + β / 2) * E ≤ (1 + β / 2) * (Cb * B) :=
    mul_le_mul_of_nonneg_left hE (by positivity)
  have h3 : (β / 2 + β ^ 2 / 4) * b ^ 2 ≤ (β / 2 + β ^ 2 / 4) * (4 * β ^ 2 * B) :=
    mul_le_mul_of_nonneg_left hb2 (by positivity)
  have h4 : 0 ≤ (2 + β ^ 2) * B + Cm * B := by positivity
  nlinarith

private theorem middle_arith {β E b mdb C : ℝ} (hE0 : 0 ≤ E)
    (hmdb : E + b ^ 2 ≤ mdb) (hC : 2 + β ^ 2 ≤ C) :
    E + β * Real.sqrt E * b + β ^ 2 / 4 * b ^ 2 ≤ 2 * E + β ^ 2 / 2 * b ^ 2 ∧
    2 * E + β ^ 2 / 2 * b ^ 2 ≤ C * mdb := by
  constructor
  · nlinarith [sq_nonneg (Real.sqrt E - β * b / 2), Real.sq_sqrt hE0]
  · have hm0 : 0 ≤ mdb := by nlinarith [sq_nonneg b]
    have h1 : 2 * E + β ^ 2 / 2 * b ^ 2 ≤ (2 + β ^ 2) * (E + b ^ 2) := by
      nlinarith [sq_nonneg b, sq_nonneg β, mul_nonneg (sq_nonneg β) hE0]
    have h2 : (2 + β ^ 2) * (E + b ^ 2) ≤ (2 + β ^ 2) * mdb :=
      mul_le_mul_of_nonneg_left hmdb (by positivity)
    have h3 : (2 + β ^ 2) * mdb ≤ C * mdb := mul_le_mul_of_nonneg_right hC hm0
    linarith

public theorem SKUpper.W.K_5_1b_budget_301713265583.main : SKUpper.ScalarTransportUpperStatement → SKUpper.ImageProfileExcessPositionalStatement → SKUpper.VarianceMapTransportStatement → SKUpper.HardTrialConstructionStatement → SKUpper.HardTrialBudgetStatement → SKUpper.MiddleTrialConstructionStatement → SKUpper.ImageProfileExcessTrialBudgetStatement := by
  intro hscalar hpos hvar _hhard hbudget hmiddle β hβ
  obtain ⟨Ch, hCh, hH⟩ := hbudget β hβ
  obtain ⟨hcore, hmidbud, -⟩ := hmiddle
  obtain ⟨Cm, hCm, hM⟩ := hmidbud β hβ
  have hβ0 : 0 < β := by linarith
  refine ⟨(1 + β / 2) * (Ch + Cm) + (β / 2 + β ^ 2 / 4) * (4 * β ^ 2) + (2 + β ^ 2) + Cm,
    by positivity, ?_⟩
  intro D K hDβ tag hsec hne
  have htrans := hvar D K tag hsec
  have hEnn : 0 ≤ SKUpper.scalarExcess β D.profile.val := by
    unfold SKUpper.scalarExcess
    rw [← FRSB.parisiMinimizer_value]
    linarith [FRSB.parisiMinimizer_minimal β 0 D.profile.val]
  have hdef : 0 ≤ SKUpper.defect D :=
    QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _
  have hρ1 : D.ρ ≤ 1 := D.timeRange.2
  have hM0 : 0 ≤ SKUpper.clockMass D.N β D.ρ := by
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    have := D.timeRange.1
    positivity
  have hB : 0 ≤ SKUpper.baseDefect D.N β D.ρ := by
    unfold SKUpper.baseDefect; exact Real.rpow_nonneg hM0 _
  have hrnn : 0 ≤ SKUpper.rampWeight D.N := by
    unfold SKUpper.rampWeight; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  cases tag with
  | ordinary => exact absurd rfl hne
  | hard =>
    obtain ⟨hgeom, hmass⟩ := htrans
    obtain ⟨-, -, hstand, hρwin, μ0, hagainst⟩ := hsec
    have hwin : SKUpper.HardWindow D K := ⟨hstand, hagainst.1, hρwin⟩
    obtain ⟨-, hmis, hEB⟩ := hH D K μ0 hDβ hwin hagainst
    have hρ : 0 < D.ρ := hgeom.1.1
    have hb : 0 ≤ SKUpper.hardRadius D.N D.ρ := by
      unfold SKUpper.hardRadius SKUpper.bandScale SKUpper.hardStart SKUpper.endpointWidth
      have : 0 ≤ (D.N : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity
    have hb2 : SKUpper.hardRadius D.N D.ρ ^ 2 ≤ 4 * β ^ 2 * SKUpper.baseDefect D.N β D.ρ :=
      hard_scale D.N D.positiveSize hβ.le hρ hρ1 hρwin.1
    obtain ⟨h1, h2, h3⟩ := core_bounds hscalar hpos D hgeom hmass hβ0 hb hmis
    have hE : SKUpper.scalarExcess β D.profile.val ≤
        (Ch + Cm) * SKUpper.baseDefect D.N β D.ρ := by
      nlinarith
    exact ⟨h1, h2, h3, budget_arith hβ0 hEnn hE hb2 hB hCm.le hb, fun h => by cases h⟩
  | middle =>
    obtain ⟨hgeom, hmass⟩ := htrans
    obtain ⟨-, -, hstand, hρwin, hmidtrial⟩ := hsec
    obtain ⟨hsched, μ0, hord, hpen⟩ := hmidtrial
    have hwin : SKUpper.MiddleWindow D K := ⟨hstand, hsched, hρwin⟩
    obtain ⟨-, -, hcoreD⟩ := hcore
    have hDβ1 : 1 < D.β := by rw [hDβ]; exact hβ
    obtain ⟨hFCB, -, -⟩ := hcoreD D K μ0 hDβ1 hwin hord hpen
    have hmis := hFCB.2.2.2.1
    have hρ : 0 < D.ρ := hgeom.1.1
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, -, p10⟩ := K.positive
    let K' : SKUpper.Constants D.β :=
      { K with defectFactor := Cm, positive := ⟨p1, p2, p3, p4, p5, p6, p7, p8, hCm, p10⟩ }
    have hwin' : SKUpper.MiddleWindow D K' := hwin
    obtain ⟨-, hEB, -⟩ := hM D K' hDβ le_rfl hwin' ⟨hsched, μ0, hord, hpen⟩
    have hr2 : SKUpper.rampWeight D.N ^ 2 ≤ β ^ 2 * SKUpper.baseDefect D.N β D.ρ :=
      ramp_scale D.N D.positiveSize hβ.le hρ hρ1
    have hb2 : SKUpper.rampWeight D.N ^ 2 ≤ 4 * β ^ 2 * SKUpper.baseDefect D.N β D.ρ := by
      nlinarith [mul_nonneg (sq_nonneg β) hB]
    obtain ⟨h1, h2, h3⟩ := core_bounds hscalar hpos D hgeom hmass hβ0 hrnn hmis
    have hE : SKUpper.scalarExcess β D.profile.val ≤
        (Ch + Cm) * SKUpper.baseDefect D.N β D.ρ := by
      nlinarith
    refine ⟨h1, h2, h3, budget_arith hβ0 hEnn hE hb2 hB hCm.le hrnn, ?_⟩
    intro _ hCK
    have hCmK : Cm ≤ K.defectFactor := by
      have : 0 ≤ (1 + β / 2) * (Ch + Cm) + (β / 2 + β ^ 2 / 4) * (4 * β ^ 2) + (2 + β ^ 2) := by
        positivity
      linarith
    obtain ⟨-, -, hmdb⟩ := hM D K hDβ hCmK hwin ⟨hsched, μ0, hord, hpen⟩
    have hpad : 0 ≤ SKUpper.paddedDefect D := by
      unfold SKUpper.paddedDefect; positivity
    have hs5 : 0 ≤ D.s ^ 5 := pow_nonneg D.floorRange.1.le 5
    have hmdb' : SKUpper.scalarExcess β D.profile.val + SKUpper.rampWeight D.N ^ 2 ≤
        SKUpper.middleDefectBudget D K := by linarith
    have hC : 2 + β ^ 2 ≤
        (1 + β / 2) * (Ch + Cm) + (β / 2 + β ^ 2 / 4) * (4 * β ^ 2) + (2 + β ^ 2) + Cm := by
      have : 0 ≤ (1 + β / 2) * (Ch + Cm) + (β / 2 + β ^ 2 / 4) * (4 * β ^ 2) := by positivity
      linarith
    obtain ⟨m1, m2⟩ := middle_arith (β := β) (b := SKUpper.rampWeight D.N) hEnn hmdb' hC
    exact ⟨h3.trans m1, m2⟩
