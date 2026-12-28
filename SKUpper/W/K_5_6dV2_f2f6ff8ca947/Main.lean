module

public import SKUpper.Statements.II.ProjectionPinsV2

@[expose] public section

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal
namespace SKUpper

open QuantitativePaper QuantitativeFollowup FourPapersCommon

private theorem freeQuantile_meas (D : Trial) : Measurable (freeQuantile D) :=
  parisiFreeQuantile_measurable D.profile.val D.s

private theorem freeQuantile_map (D : Trial) :
    (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
  parisiFreeQuantile_printed_open_map D.profile.val D.s

private local instance (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  parisiFreeMeasure_finite D.profile.val D.s

private local instance (s : ℝ) : IsFiniteMeasure (freeRanks s) := by
  constructor
  simp [freeRanks, Real.volume_Ioo]

private local instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem cdfBand_meas (D : Trial) (i : ℕ) : MeasurableSet (cdfBand D i) := by
  have h : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  have hle : MeasurableSet {q : Level | bandValue D.s i ≤ cdf D q} :=
    measurableSet_le measurable_const h
  have hlt : MeasurableSet {q : Level | cdf D q < 2 * bandValue D.s i} :=
    measurableSet_lt h measurable_const
  have heq : MeasurableSet {q : Level | cdf D q = 1} :=
    measurableSet_eq_fun h measurable_const
  by_cases hv : bandValue D.s i ≤ 1
  · by_cases ht : 1 < 2 * bandValue D.s i
    · convert hle.inter (hlt.union heq) using 1
      ext q
      simp [cdfBand, hv, ht]
    · convert hle.inter hlt using 1
      ext q
      simp [cdfBand, hv, ht]
  · simp [cdfBand, hv]

private theorem freeRanks_le_one (D : Trial) : freeRanks D.s univ ≤ 1 := by
  simpa [freeRanks, Real.volume_Ioo] using
    (ENNReal.ofReal_le_ofReal (show 1 - D.s ≤ 1 by linarith [D.floorRange.1]))

private theorem band_mass (D : Trial) (i : ℕ) :
    (freeMeasure D).restrict (cdfBand D i) univ ≤ ENNReal.ofReal (2 * bandValue D.s i) := by
  rw [Measure.restrict_apply_univ, ← freeQuantile_map D,
    Measure.map_apply (freeQuantile_meas D) (cdfBand_meas D i),
    freeRanks, Measure.restrict_apply ((cdfBand_meas D i).preimage (freeQuantile_meas D)),
    ← sub_zero (2 * bandValue D.s i), ← Real.volume_Ioo (a := (0 : ℝ))]
  apply measure_mono
  intro w hw
  have hc := parisiFreeQuantile_printed_cumulative D.profile.val D.s
    ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩ hw.2
  change D.s + w ≤ cdf D (freeQuantile D w) at hc
  have hb : cdf D (freeQuantile D w) < 2 * bandValue D.s i := by
    rcases (show freeQuantile D w ∈ cdfBand D i from hw.1).2.2 with h | ⟨h, h'⟩
    · exact h
    · exact h' ▸ h
  exact ⟨hw.2.1, by linarith [D.floorRange.1]⟩

private theorem band_map (D : Trial) (i : ℕ) :
    ((freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D i)).map (freeQuantile D) =
      (freeMeasure D).restrict (cdfBand D i) := by
  rw [← Measure.restrict_map (freeQuantile_meas D) (cdfBand_meas D i), freeQuantile_map]

private theorem positive_clock {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : SectionFive D K tag) : 0 < clockMass D.N D.β D.ρ := by
  have hρ : 0 < D.ρ := by
    have hend : 0 < hardStart D.N := by
      have : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
      unfold hardStart endpointWidth
      positivity
    cases tag with
    | ordinary => exact h.2.2.2.1
    | hard => exact hend.trans_le h.2.2.2.1.1
    | middle => exact (hend.trans h.2.2.1.2.2.2.1).trans_le h.2.2.2.1.1
  unfold clockMass fieldSpeed
  exact mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)

private theorem logSize_ge_one (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  have hl : 0 ≤ Real.log (2 + (N : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  linarith

private theorem lpNorm_two_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) :
    lpNorm f 2 μ ^ 2 = ∫ x, (f x)^2 ∂μ := by
  have h := lpNorm_nnreal_eq_integral_norm_rpow (μ := μ) (p := 2)
    (by norm_num) hf.aestronglyMeasurable
  norm_num [Real.rpow_two, Real.norm_eq_abs, sq_abs] at h

  rw [h, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem measurable_integrated_mul {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {μ : Measure I} [IsFiniteMeasure μ] {U : I → Ω → ℝ} (hU : Measurable (Function.uncurry U))
    {g : I → ℝ} (hg : Measurable g) :
    Measurable (fun x => ∫ i, g i * U i x ∂μ) :=
  ((hg.comp measurable_fst).mul hU).stronglyMeasurable.integral_prod_left.measurable

private theorem clip_bound {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |clip b x| ≤ b := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem endpointWidth_bounds (D : Trial) :
    0 ≤ endpointWidth D.N ∧ endpointWidth D.N ≤ 1 := by
  unfold endpointWidth
  exact ⟨by positivity,
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast D.positiveSize) (by norm_num)⟩

private theorem spinWeight_sum (D : Trial) (q : Level) (z : Sample D) :
    ∑ σ, jointSpinWeight D q z σ = 1 := by
  let x := vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1
  let P := cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q (z.1.1, x)
  change ∑ σ : Configuration D.N, P.real {σ} = 1
  rw [sum_measureReal_singleton]
  simp

private theorem pairClip_bound (D : Trial) (q : Level) (z : Sample D) :
    |pairClip D q z| ≤ 1 := by
  have hw σ : 0 ≤ jointSpinWeight D q z σ := ENNReal.toReal_nonneg
  unfold pairClip
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ σ : Configuration D.N, jointSpinWeight D q z σ := by
      apply Finset.sum_le_sum
      intro σ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ τ : Configuration D.N, jointSpinWeight D q z σ * jointSpinWeight D q z τ := by
          apply Finset.sum_le_sum
          intro τ _
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hw σ) (hw τ))]
          exact mul_le_of_le_one_right (mul_nonneg (hw σ) (hw τ))
            ((clip_bound (endpointWidth_bounds D).1 _).trans (endpointWidth_bounds D).2)
        _ = _ := by rw [← Finset.mul_sum, spinWeight_sum, mul_one]
    _ = _ := spinWeight_sum D q z

private theorem clipMean_bound (D : Trial) (q : Level) : |clipMean D q| ≤ 1 := by
  rw [← Real.norm_eq_abs, clipMean]
  exact (norm_integral_le_of_norm_le_const (μ := physicalLaw D)
    (Filter.Eventually.of_forall fun z => (Real.norm_eq_abs _).symm ▸ pairClip_bound D q z)).trans_eq
    (by rw [probReal_univ, mul_one])

private theorem unary_bound {Ω : Type*} (D : Trial) (sample : Ω → Sample D)
    (c : Bool) (q : Level) (z : Ω) : |unaryProjectionTest D sample c q z| ≤ 2 := by
  cases c
  · have hs := vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D)
      (oldTimeBound D) q (sample z)
    have hm := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D) q
    change |selfOverlap D q (sample z) - expectedSelfOverlap D q| ≤ 2
    change 0 ≤ selfOverlap D q (sample z) ∧ selfOverlap D q (sample z) ≤ 1 at hs
    change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at hm
    exact abs_le.mpr ⟨by linarith [hs.1, hm.2], by linarith [hs.2, hm.1]⟩
  · change |pairClip D q (sample z) - clipMean D q| ≤ 2
    exact (abs_sub _ _).trans (by linarith [pairClip_bound D q (sample z), clipMean_bound D q])

private theorem rank_test_bound {Ω : Type*} (D : Trial) (i : ℕ) (sample : Ω → Sample D)
    (c : Bool) (w : ℝ) (z : Ω) : |bandRankProjectionTest D i sample c w z| ≤ 2 := by
  unfold bandRankProjectionTest
  split
  · apply unary_bound
  · norm_num

private theorem restart_meas {n : ℕ} (d : VectorAdditiveDriftData n) (σ : ℝ) :
    Measurable (fun p : Level × VectorNoiseInitialData n =>
      vectorNoiseRestartStatePath d σ p.1 p.2 (1 - (p.1 : ℝ))) := by
  let shifted (q : Level) := vectorTimeShiftDriftData d (q : ℝ).toNNReal
  let drift (p : Level × VectorNoiseInitialData n) :=
    vectorContinuousNoiseDrift (shifted p.1) σ p.2
  have hm : Measurable (fun p : (ℝ × Field n) × (Level × VectorNoiseInitialData n) =>
      drift p.2 p.1.1 p.1.2) := by
    have hnoise : Measurable (fun p : (ℝ × Field n) × (Level × VectorNoiseInitialData n) =>
        vectorContinuousNoise p.2.2.2 p.1.1) :=
      continuous_vectorContinuousNoise.measurable.comp (measurable_fst.fst.prodMk measurable_snd.snd.snd)
    have hq : Measurable (fun p : (ℝ × Field n) × (Level × VectorNoiseInitialData n) =>
        (p.2.1 : ℝ).toNNReal) :=
      continuous_real_toNNReal.measurable.comp (measurable_subtype_coe.comp measurable_snd.fst)
    exact d.measurable.comp
      ((hq.add (continuous_real_toNNReal.measurable.comp measurable_fst.fst)).prodMk
        (measurable_snd.snd.fst.fst.prodMk
          ((measurable_snd.snd.fst.snd.add measurable_fst.snd).add (hnoise.const_smul σ))))
  have hsol := VectorIntegralPicard.measurable_uncurry_solution_compProj
    (T := (1 : ℝ)) (by norm_num) (0 : Field n) drift
    (fun p => bounded_vectorContinuousNoiseDrift (shifted p.1) σ p.2) hm
  have hr : Measurable (fun p : Level × VectorNoiseInitialData n => 1 - (p.1 : ℝ)) :=
    measurable_const.sub (measurable_subtype_coe.comp measurable_fst)
  have hfixed : Measurable (fun p : Level × VectorNoiseInitialData n =>
      vectorNoiseStatePath (shifted p.1) σ 1 p.2 (1 - (p.1 : ℝ))) :=
    (measurable_snd.fst.snd.add (hsol.comp (hr.prodMk measurable_id))).add
      ((continuous_vectorContinuousNoise.measurable.comp (hr.prodMk measurable_snd.snd)).const_smul σ)
  convert hfixed using 1
  funext p
  have hT : (vectorRestartHorizon p.1 : ℝ) = 1 - (p.1 : ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr p.1.property.2)
  have hrange : 1 - (p.1 : ℝ) ∈ Icc (0 : ℝ) (vectorRestartHorizon p.1) :=
    ⟨sub_nonneg.mpr p.1.property.2, hT.ge⟩
  exact (vectorNoiseStatePath_unique (shifted p.1) σ (vectorRestartHorizon p.1) p.2
    (vectorNoiseStatePath (shifted p.1) σ 1 p.2) (continuous_vectorNoiseStatePath _ _ _ _)
    (fun r h => vectorNoiseStatePath_equation _ _ _ _ r
      ⟨h.1, by simpa using h.2.trans (hT.le.trans (sub_le_self _ p.1.property.1))⟩)
    _ hrange).symm

private theorem restart_kernel_meas {T X W Y : Type*} [MeasurableSpace T]
    [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
    (Q : Measure W) [IsProbabilityMeasure Q] (κ : Kernel X Y) {s : Set Y}
    (hs : MeasurableSet s) (advance : T → X × W → X)
    (hadv : Measurable (fun p : (T × X) × W => advance p.1.1 (p.1.2, p.2))) :
    Measurable (fun p : T × X => ((κ ∘ₖ independentNoiseKernel Q (advance p.1)) p.2 s).toReal) := by
  have hm (t : T) : Measurable (advance t) :=
    hadv.comp (measurable_const.prodMk measurable_fst |>.prodMk measurable_snd)
  have he (p : T × X) : (κ ∘ₖ independentNoiseKernel Q (advance p.1)) p.2 s =
      ∫⁻ w, κ (advance p.1 (p.2, w)) s ∂Q := by
    have ha : Measurable (fun w : W => advance p.1 (p.2, w)) :=
      (hm p.1).comp measurable_prodMk_left
    rw [Kernel.comp_apply' _ _ _ hs, independentNoiseKernel_apply _ _ (hm p.1)]
    exact lintegral_map (κ.measurable_coe hs) ha
  simp_rw [he]
  exact ((κ.measurable_coe hs).comp hadv).lintegral_prod_right'.ennreal_toReal

set_option maxHeartbeats 500000 in
private theorem endpoint_weight_meas {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ)
    (ht : t ≤ 1) (σ : Configuration n) :
    Measurable (fun p : Level × VectorState n =>
      (cavityVectorEndpointSpinKernel μ β t ht p.1 p.2 {σ}).toReal) := by
  let d := vectorMeasureDriftData (n := n) μ β t ht
  let speed := Real.sqrt ((1-t)*β^2)
  let advance := cavityVectorEndpointAdvance (n := n) μ β t ht
  let terminal : Kernel (VectorState n) (Configuration n) :=
    terminalSpinKernel (fun p => vectorTerminalExponent n β t p.1 p.2)
      (measurable_vectorTerminalExponent_state n β t)
  have harg : Measurable (fun p : (Level × VectorState n) × VectorWienerPath n =>
      (p.1.1, (p.1.2, p.2))) := by fun_prop
  have hrestart := (restart_meas d speed).comp harg
  have hadv : Measurable (fun p : (Level × VectorState n) × VectorWienerPath n =>
      advance p.1.1 (p.1.2, p.2)) := by
    change Measurable (fun p : (Level × VectorState n) × VectorWienerPath n =>
      (p.1.2.1, vectorNoiseRestartStatePath d speed p.1.1 (p.1.2, p.2) (1 - (p.1.1 : ℝ))))
    exact measurable_fst.snd.fst.prodMk hrestart
  unfold cavityVectorEndpointSpinKernel
  exact restart_kernel_meas (vectorWienerMeasure n) terminal (measurableSet_singleton σ) advance hadv

set_option maxHeartbeats 500000 in
private theorem spinWeight_meas (D : Trial) (σ : Configuration D.N) :
    Measurable (fun p : Level × Sample D => jointSpinWeight D p.1 p.2 σ) := by
  let stateArgs (p : Level × Sample D) : ℝ≥0 × VectorDisorderBrownianSample D.N :=
    ((p.1 : ℝ).toNNReal, p.2.1)
  have hargs : Measurable stateArgs :=
    (continuous_real_toNNReal.measurable.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      measurable_snd.fst
  let x := Function.uncurry
    (vectorMeasureState (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)) ∘ stateArgs
  have hx : Measurable x :=
    (measurable_uncurry_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)).comp hargs
  let state (p : Level × Sample D) : Level × VectorState D.N :=
    (p.1, (p.2.1.1, x p))
  have hstate : Measurable state := measurable_fst.prodMk (measurable_snd.fst.fst.prodMk hx)
  change Measurable (fun p : Level × Sample D =>
    (cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D)
      (state p).1 (state p).2 {σ}).toReal)
  exact (endpoint_weight_meas D.profile.val D.β (oldTime D) (oldTimeBound D) σ).comp hstate

private theorem unary_physical_meas (D : Trial) (c : Bool) :
    Measurable (Function.uncurry (unaryProjectionTest D id c)) := by
  have hm : Measurable (expectedSelfOverlap D) :=
    (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable
  cases c
  · change Measurable (fun p : Level × Sample D => selfOverlap D p.1 p.2 - expectedSelfOverlap D p.1)
    have hs : Measurable (fun p : Level × Sample D => selfOverlap D p.1 p.2) := by
      change Measurable (fun p : Level × Sample D =>
        ‖vectorMeasureSpinMean D.profile.val D.β (oldTime D) (oldTimeBound D) p.1 p.2.1‖ ^ 2 /
          (D.N : ℝ))
      exact ((((measurable_uncurry_vectorMeasureSpinMean D.profile.val D.β (oldTime D)
        (oldTimeBound D)).comp (measurable_fst.prodMk measurable_snd.fst)).norm).pow_const 2).div_const _
    exact hs.sub (hm.comp measurable_fst)
  · have hp : Measurable (Function.uncurry (pairClip D)) := by
      apply Finset.measurable_sum
      intro σ _
      apply Finset.measurable_sum
      intro τ _
      exact ((spinWeight_meas D σ).mul (spinWeight_meas D τ)).mul
        (measurable_const.max (measurable_const.min (measurable_const.sub (hm.comp measurable_fst))))
    change Measurable (fun p : Level × Sample D => pairClip D p.1 p.2 - clipMean D p.1)
    exact hp.sub (hp.stronglyMeasurable.integral_prod_right.measurable.comp measurable_fst)

private theorem measurable_pull_sample {I Ω X : Type*} [MeasurableSpace I]
    [MeasurableSpace Ω] [MeasurableSpace X] {U : I → X → ℝ}
    (hU : Measurable (Function.uncurry U)) {sample : Ω → X} (hs : Measurable sample) :
    Measurable (Function.uncurry (fun i x => U i (sample x))) :=
  hU.comp (measurable_fst.prodMk (hs.comp measurable_snd))

private theorem measurable_label_slice {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {U : I → Ω → ℝ} (hU : Measurable (Function.uncurry U)) (x : Ω) :
    Measurable (fun i => U i x) := hU.comp measurable_prodMk_right

private theorem unary_meas {Ω : Type*} [MeasurableSpace Ω] (D : Trial)
    {sample : Ω → Sample D} (hs : Measurable sample) (c : Bool) :
    Measurable (Function.uncurry (unaryProjectionTest D sample c)) := by
  change Measurable (Function.uncurry (fun q x => unaryProjectionTest D id c q (sample x)))
  exact measurable_pull_sample (unary_physical_meas D c) hs

private theorem average_weight {X Y : Type} [mx : MeasurableSpace X] [my : MeasurableSpace Y]
    (fiber : SKPortable.RankFiberL2ContractionStatement.{0, 0})
    (μ : Measure X) [IsFiniteMeasure μ] {t : X → Y} (ht : Measurable t)
    {g : X → ℝ} (hg : MemLp g 2 μ) :
    ∃ f : Y → ℝ, Measurable f ∧ MemLp f 2 (μ.map t) ∧
      (∫ y, (f y)^2 ∂μ.map t) ≤ (∫ x, (g x)^2 ∂μ) ∧
      ∀ (φ : Y → ℝ) (B : ℝ), Measurable φ → (∀ y, |φ y| ≤ B) →
        (∫ y, f y * φ y ∂μ.map t) = ∫ x, g x * φ (t x) ∂μ := by
  obtain ⟨f, hf, hLp, hmap, henergy⟩ := fiber μ t g ht hg
  have hgInt := hg.integrable (by norm_num)
  have hfInt := hLp.integrable (by norm_num)
  have hm : my.comap t ≤ mx := ht.comap_le
  have hmeas : Measurable[my.comap t] (f ∘ t) :=
    hf.comp (Measurable.of_comap_le le_rfl)
  have he : f ∘ t =ᵐ[μ] μ[g | my.comap t] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hgInt
      (fun _ _ _ => (hfInt.comp_measurable ht).integrableOn) ?_ hmeas.aestronglyMeasurable
    intro s hs _
    obtain ⟨r, hr, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have h := congrArg (fun v : SignedMeasure Y => v r) hmap
    simp only [VectorMeasure.map_apply (μ.withDensityᵥ g) ht hr, withDensityᵥ_apply hgInt (ht hr),
      withDensityᵥ_apply hfInt hr] at h
    exact (setIntegral_map hr hf.aestronglyMeasurable ht.aemeasurable).symm.trans h.symm
  refine ⟨f, hf, hLp, henergy, ?_⟩
  intro φ B hφ hB
  have hφm : Measurable[my.comap t] (φ ∘ t) := hφ.comp (Measurable.of_comap_le le_rfl)
  have hpull := condExp_stronglyMeasurable_mul_of_bound hm hφm.stronglyMeasurable
    hgInt B (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hB (t x)))
  rw [integral_map (μ := μ) ht.aemeasurable (f := fun y => f y * φ y)
    (hf.mul hφ).aestronglyMeasurable]
  calc
    _ = ∫ x, ((φ ∘ t) * (f ∘ t)) x ∂μ := by simp [Function.comp_def, mul_comm]
    _ = ∫ x, ((φ ∘ t) * μ[g | my.comap t]) x ∂μ :=
      integral_congr_ae (EventuallyEq.rfl.mul he)
    _ = ∫ x, μ[(φ ∘ t) * g | my.comap t] x ∂μ := integral_congr_ae hpull.symm
    _ = _ := by rw [integral_condExp hm]; simp [Function.comp_def, mul_comm]

private theorem squares_mass {I : Type*} [MeasurableSpace I] (μ : Measure I)
    [IsFiniteMeasure μ] {n : ℕ} {g : Fin n → I → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hg : ∀ j, Measurable (g j))
    (hb : ∀ᵐ i ∂μ, (∑ j, (g j i)^2) ≤ a^2) :
    (∀ j, MemLp (g j) 2 μ) ∧ (∑ j, ∫ i, (g j i)^2 ∂μ) ≤ a^2 * μ.real univ := by
  have hLp (j : Fin n) : MemLp (g j) 2 μ := by
    apply MemLp.of_bound (hg j).aestronglyMeasurable a
    filter_upwards [hb] with i hi
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun k => (g k i)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans hi) ha
  refine ⟨hLp, ?_⟩
  rw [← integral_finsetSum _ (fun j _ => (hLp j).integrable_sq)]
  simpa [integral_const, smul_eq_mul, mul_comm] using
    integral_mono_ae (integrable_finsetSum _ (fun j _ => (hLp j).integrable_sq))
      (integrable_const _) hb

private theorem weights_sq {I : Type*} [MeasurableSpace I] {μ : Measure I}
    {n : ℕ} {b : Fin n → I → ℝ} {f : I → ℝ} {a : ℝ}
    (hf : ∀ᵐ i ∂μ, |f i| ≤ a) (hb : ∀ᵐ i ∂μ, (∑ j, |b j i|) ≤ 1) :
    ∀ᵐ i ∂μ, (∑ j, (b j i * f i)^2) ≤ a^2 := by
  filter_upwards [hf, hb] with i hi hbi
  calc
    _ ≤ ∑ j, |b j i| * a^2 := by
      apply Finset.sum_le_sum
      intro j _
      have hbj := (Finset.single_le_sum (f := fun k => |b k i|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ j)).trans hbi
      have hsq : (b j i)^2 ≤ |b j i| := by
        rw [← sq_abs, pow_two]
        exact mul_le_of_le_one_right (abs_nonneg _) hbj
      exact (mul_pow _ _ _).le.trans (mul_le_mul hsq (sq_le_sq' (abs_le.mp hi).1 (abs_le.mp hi).2)
        (sq_nonneg _) (abs_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      simpa using mul_le_mul_of_nonneg_right hbi (sq_nonneg a)

private def UnaryBandPins (D : Trial) (C k : ℝ) : Prop :=
  ∀ (i : ℕ) (f : Level → ℝ), MemLp f 2 ((freeMeasure D).restrict (cdfBand D i)) →
    ∀ c : Bool,
      let μ := (freeMeasure D).restrict (cdfBand D i)
      Real.sqrt (∫ z, (∫ q, f q * unaryProjectionTest D id c q z ∂μ)^2 ∂physicalLaw D) ≤
        pinScale D (bandValue D.s i) C k * Real.sqrt (∫ q, (f q)^2 ∂μ)

private def unaryRadius (D : Trial) (C k : ℝ) : ℝ :=
  Real.sqrt 2 * C * (logSize D.N)^k / Real.sqrt (clockMass D.N D.β D.ρ)

private theorem unaryRadius_nonneg (D : Trial) {C k : ℝ} (hC : 0 ≤ C) :
    0 ≤ unaryRadius D C k := by
  have := logSize_ge_one D.N
  unfold unaryRadius
  positivity

private theorem unaryRadius_sq (D : Trial) (i : ℕ) (C k : ℝ)
    (hM : 0 < clockMass D.N D.β D.ρ) :
    (pinScale D (bandValue D.s i) C k)^2 * (2 * bandValue D.s i) = (unaryRadius D C k)^2 := by
  have hv : 0 < bandValue D.s i := mul_pos (by positivity) D.floorRange.1
  unfold pinScale unaryRadius
  rw [div_pow, div_pow, Real.sq_sqrt (mul_nonneg hM.le hv.le), Real.sq_sqrt hM.le,
    mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hM.ne', hv.ne']

private theorem unary_family_squares {Ω : Type*} [MeasurableSpace Ω] (D : Trial) (i : ℕ)
    (P : Measure Ω) {sample : Ω → Sample D} (hs : Measurable sample)
    (hmap : P.map sample = physicalLaw D) (c : Bool) {C k a : ℝ} (hC : 0 ≤ C)
    (hM : 0 < clockMass D.N D.β D.ρ) (hpin : UnaryBandPins D C k)
    {n : ℕ} (g : Fin n → Level → ℝ) (hg : ∀ j, Measurable (g j))
    (hLp : ∀ j, MemLp (g j) 2 ((freeMeasure D).restrict (cdfBand D i)))
    (hb : let μ := (freeMeasure D).restrict (cdfBand D i)
      (∑ j, ∫ q, (g j q)^2 ∂μ) ≤ a^2 * μ.real univ) :
    let μ := (freeMeasure D).restrict (cdfBand D i)
    (∑ j, lpNorm (fun x => ∫ q, g j q * unaryProjectionTest D sample c q x ∂μ) 2 P ^ 2) ≤
      (a * unaryRadius D C k)^2 := by
  let μ := (freeMeasure D).restrict (cdfBand D i)
  let R := pinScale D (bandValue D.s i) C k
  have hR : 0 ≤ R := by
    have := logSize_ge_one D.N
    dsimp [R, pinScale]
    positivity
  have hμ : μ.real univ ≤ 2 * bandValue D.s i := by
    have hv : 0 ≤ 2 * bandValue D.s i := mul_nonneg (by norm_num) (mul_nonneg (by positivity)
      D.floorRange.1.le)
    simpa only [Measure.real, ENNReal.toReal_ofReal hv] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (band_mass D i)
  have hsingle (j : Fin n) :
      lpNorm (fun x => ∫ q, g j q * unaryProjectionTest D sample c q x ∂μ) 2 P ^ 2 ≤
        R^2 * ∫ q, (g j q)^2 ∂μ := by
    rw [lpNorm_two_sq (measurable_integrated_mul (unary_meas D hs c) (hg j))]
    have hphys := measurable_integrated_mul (μ := μ) (unary_physical_meas D c) (hg j)
    have he := integral_map (μ := P) hs.aemeasurable
      (f := fun z => (∫ q, g j q * unaryProjectionTest D id c q z ∂μ)^2)
      (hphys.pow_const 2).aestronglyMeasurable
    rw [hmap] at he
    change _ = (∫ x, (∫ q, g j q * unaryProjectionTest D sample c q x ∂μ)^2 ∂P) at he
    rw [← he]
    have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hR (Real.sqrt_nonneg _))).2
      (hpin i (g j) (hLp j) c)
    simpa only [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] using hh
  calc
    _ ≤ ∑ j, R^2 * ∫ q, (g j q)^2 ∂μ := Finset.sum_le_sum fun j _ => hsingle j
    _ ≤ R^2 * (a^2 * (2 * bandValue D.s i)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hμ (sq_nonneg _)))
        (sq_nonneg _)
    _ = _ := by rw [mul_pow, ← unaryRadius_sq D i C k hM]; ring

private theorem rank_family_squares {Ω : Type*} [MeasurableSpace Ω]
    (fiber : SKPortable.RankFiberL2ContractionStatement.{0, 0}) (D : Trial) (i : ℕ)
    (P : Measure Ω) {sample : Ω → Sample D} (hs : Measurable sample)
    (hmap : P.map sample = physicalLaw D) (c : Bool) {C k a : ℝ} (hC : 0 ≤ C)
    (hM : 0 < clockMass D.N D.β D.ρ) (hpin : UnaryBandPins D C k) (ha : 0 ≤ a)
    {μ : Measure ℝ} (hμ : μ ≤ freeRanks D.s) {n : ℕ} (g : Fin n → ℝ → ℝ)
    (hg : ∀ j, Measurable (g j)) (hb : ∀ᵐ r ∂μ, (∑ j, (g j r)^2) ≤ a^2) :
    (∑ j, lpNorm (fun x => ∫ r, g j r * bandRankProjectionTest D i sample c r x ∂μ) 2 P ^ 2) ≤
      (a * unaryRadius D C k)^2 := by
  classical
  let ν := freeRanks D.s
  let t := freeQuantile D
  let T := t ⁻¹' cdfBand D i
  let η := ν.restrict T
  have hT : MeasurableSet T := (cdfBand_meas D i).preimage (freeQuantile_meas D)
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hμ
  have hdensity := Measure.withDensity_rnDeriv_eq μ ν (Measure.absolutelyContinuous_of_le hμ)
  have hdm := Measure.measurable_rnDeriv μ ν
  let g' (j : Fin n) (r : ℝ) := (μ.rnDeriv ν r).toReal * g j r
  have hg' (j : Fin n) : Measurable (g' j) := hdm.ennreal_toReal.mul (hg j)
  rw [← hdensity, ae_withDensity_iff hdm] at hb
  have hb' : ∀ᵐ r ∂ν, (∑ j, (g' j r)^2) ≤ a^2 := by
    filter_upwards [hb, Measure.rnDeriv_le_one_of_le hμ] with r hr hd
    by_cases hzero : μ.rnDeriv ν r = 0
    · simpa [g', hzero] using sq_nonneg a
    have hd' : (μ.rnDeriv ν r).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hd
    calc
      _ = (μ.rnDeriv ν r).toReal^2 * ∑ j, (g j r)^2 := by
        simp only [g', mul_pow, Finset.mul_sum]
      _ ≤ 1^2 * a^2 := mul_le_mul ((sq_le_sq₀ ENNReal.toReal_nonneg zero_le_one).2 hd')
        (hr hzero) (Finset.sum_nonneg fun j _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨hLp, henergy⟩ := squares_mass η ha hg' (ae_restrict_of_ae hb')
  have havg (j : Fin n) := average_weight fiber η (freeQuantile_meas D) (hLp j)
  change ∀ j, _ at havg
  simp only [show η.map (freeQuantile D) = (freeMeasure D).restrict (cdfBand D i) from band_map D i]
    at havg
  choose f hfm hfLp hfenergy hpair using havg
  have hmass : η.real univ = ((freeMeasure D).restrict (cdfBand D i)).real univ := by
    rw [← band_map D i, Measure.real, Measure.real, Measure.map_apply (freeQuantile_meas D)
      MeasurableSet.univ, preimage_univ]
  have henergy' : (∑ j, ∫ q, (f j q)^2 ∂(freeMeasure D).restrict (cdfBand D i)) ≤
      a^2 * ((freeMeasure D).restrict (cdfBand D i)).real univ :=
    (Finset.sum_le_sum fun j _ => hfenergy j).trans (hmass ▸ henergy)
  have hintegral (j : Fin n) :
      (fun x => ∫ r, g j r * bandRankProjectionTest D i sample c r x ∂μ) =
      (fun x => ∫ q, f j q * unaryProjectionTest D sample c q x
        ∂(freeMeasure D).restrict (cdfBand D i)) := by
    funext x
    have htest : Measurable (fun q => unaryProjectionTest D sample c q x) :=
      measurable_label_slice (unary_meas D hs c) x
    rw [hpair j (fun q => unaryProjectionTest D sample c q x) 2 htest
      (fun q => unary_bound D sample c q x)]
    calc
      _ = ∫ r, (μ.rnDeriv ν r).toReal • (g j r * bandRankProjectionTest D i sample c r x) ∂ν := by
        conv_lhs => rw [← hdensity]
        exact integral_withDensity_eq_integral_toReal_smul hdm (Measure.rnDeriv_lt_top μ ν) _
      _ = ∫ r, T.indicator (fun w => g' j w * unaryProjectionTest D sample c (t w) x) r ∂ν := by
        congr 1
        funext r
        by_cases hr : r ∈ T
        · simp [bandRankProjectionTest, show freeQuantile D r ∈ cdfBand D i from hr,
            Set.indicator_of_mem hr, g', t, mul_assoc, smul_eq_mul]
        · simp [bandRankProjectionTest, show freeQuantile D r ∉ cdfBand D i from hr,
            Set.indicator_of_notMem hr]
      _ = _ := integral_indicator hT
  simp_rw [hintegral]
  exact unary_family_squares D i P hs hmap c hC hM hpin f hfm hfLp henergy'

private theorem unary_weighted_pin {Ω : Type*} [MeasurableSpace Ω] (D : Trial) (i : ℕ)
    (P : Measure Ω) {sample : Ω → Sample D} (hs : Measurable sample)
    (hmap : P.map sample = physicalLaw D) (c : Bool) {C k a : ℝ} (hC : 0 ≤ C)
    (hM : 0 < clockMass D.N D.β D.ρ) (hpin : UnaryBandPins D C k)
    {f : Level → ℝ} (hf : Measurable f) (ha : 0 ≤ a)
    (hfa : ∀ᵐ q ∂(freeMeasure D).restrict (cdfBand D i), |f q| ≤ a) :
    WeightedPinBound ((freeMeasure D).restrict (cdfBand D i)) P
      (fun q x => f q * unaryProjectionTest D sample c q x) (a * unaryRadius D C k) := by
  refine ⟨mul_nonneg ha (unaryRadius_nonneg D hC), ?_⟩
  intro n b hb hba
  let g := fun (j : Fin n) q => b j q * f q
  have hg j : Measurable (g j) := (hb j).mul hf
  obtain ⟨hLp, henergy⟩ := squares_mass _ ha hg (weights_sq hfa hba)
  simpa only [g, mul_assoc] using unary_family_squares D i P hs hmap c hC hM hpin g hg hLp henergy

private theorem rank_weighted_pin {Ω : Type*} [MeasurableSpace Ω]
    (fiber : SKPortable.RankFiberL2ContractionStatement.{0, 0}) (D : Trial) (i : ℕ)
    (P : Measure Ω) {sample : Ω → Sample D} (hs : Measurable sample)
    (hmap : P.map sample = physicalLaw D) (c : Bool) {C k a : ℝ} (hC : 0 ≤ C)
    (hM : 0 < clockMass D.N D.β D.ρ) (hpin : UnaryBandPins D C k)
    {μ : Measure ℝ} (hμ : μ ≤ freeRanks D.s) {f : ℝ → ℝ} (hf : Measurable f) (ha : 0 ≤ a)
    (hfa : ∀ᵐ r ∂μ, |f r| ≤ a) :
    WeightedPinBound μ P (fun r x => f r * bandRankProjectionTest D i sample c r x)
      (a * unaryRadius D C k) := by
  refine ⟨mul_nonneg ha (unaryRadius_nonneg D hC), ?_⟩
  intro n b hb hba
  let g := fun (j : Fin n) r => b j r * f r
  have hg j : Measurable (g j) := (hb j).mul hf
  simpa only [g, mul_assoc] using
    rank_family_squares fiber D i P hs hmap c hC hM hpin ha hμ g hg (weights_sq hfa hba)

private theorem rank_pin {Ω : Type*} [MeasurableSpace Ω]
    (fiber : SKPortable.RankFiberL2ContractionStatement.{0, 0}) (D : Trial) (i : ℕ)
    (P : Measure Ω) {sample : Ω → Sample D} (hs : Measurable sample)
    (hmap : P.map sample = physicalLaw D) (c : Bool) {C k : ℝ} (hC : 0 ≤ C)
    (hM : 0 < clockMass D.N D.β D.ρ) (hpin : UnaryBandPins D C k) :
    RankPinBound D i P (bandRankProjectionTest D i sample c) (unaryRadius D C k) := by
  refine ⟨unaryRadius_nonneg D hC, ?_⟩
  intro n b hb hba
  have hsq : ∀ᵐ r ∂freeRanks D.s, (∑ j, (b j r)^2) ≤ (1 : ℝ)^2 := by
    filter_upwards [hba] with r hr
    exact hr.trans (by split <;> norm_num)
  simpa only [one_mul] using
    rank_family_squares fiber D i P hs hmap c hC hM hpin zero_le_one le_rfl b hb hsq

private theorem binary_input_diff {D : Trial} {Ω : Type} (A : BinaryPinInput D Ω)
    (sample : Ω → Sample D) (q : Level) (x y : Ω) :
    |A.value sample (q, x) - A.value sample (q, y)| ≤ 2 := by
  cases A with
  | self =>
      change |(selfOverlap D q (sample x) - expectedSelfOverlap D q) -
        (selfOverlap D q (sample y) - expectedSelfOverlap D q)| ≤ 2
      rw [sub_sub_sub_cancel_right]
      have hx : |selfOverlap D q (sample x)| ≤ 1 := by
        have h := vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D)
          (oldTimeBound D) q (sample x)
        exact (abs_of_nonneg h.1).trans_le h.2
      have hy : |selfOverlap D q (sample y)| ≤ 1 := by
        have h := vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D)
          (oldTimeBound D) q (sample y)
        exact (abs_of_nonneg h.1).trans_le h.2
      exact (abs_sub _ _).trans (by linarith)
  | prefixClip =>
      change |(pairClip D q (sample x) - clipMean D q) -
        (pairClip D q (sample y) - clipMean D q)| ≤ 2
      rw [sub_sub_sub_cancel_right]
      exact (abs_sub _ _).trans (by linarith [pairClip_bound D q (sample x), pairClip_bound D q (sample y)])
  | rawClip pair =>
      simp only [BinaryPinInput.value, centeredPairClip, sub_sub_sub_cancel_right]
      exact (abs_sub _ _).trans (by
        have hb (r : ℝ) : |clip (endpointWidth D.N) r| ≤ 1 :=
          (clip_bound (endpointWidth_bounds D).1 r).trans (endpointWidth_bounds D).2
        linarith [hb (overlap D.N (pair (q,x)).1 (pair (q,x)).2 - expectedSelfOverlap D q),
          hb (overlap D.N (pair (q,y)).1 (pair (q,y)).2 - expectedSelfOverlap D q)])

private theorem binary_centered {Ω : Type} [MeasurableSpace Ω] {D : Trial} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {sample : Ω → Sample D} {A B : BinaryPinInput D Ω}
    {a : ℝ≥0} {Ψ : (Level × Level) × (ℝ × ℝ) → ℝ} {Λ : SignedMeasure (Level × Level)}
    (hA : Measurable (A.value sample)) (hB : Measurable (B.value sample))
    (hm : Measurable Ψ) (hΨ : AnchoredBinaryTest Λ a Ψ) :
    let Z := centeredBinaryPinTest Q (A.value sample) (B.value sample) Ψ
    Measurable (Function.uncurry Z) ∧ ∀ p x, |Z p x| ≤ 4 * (a : ℝ) := by
  let f (p : Level × Level) (x : Ω) := Ψ (p, (A.value sample (p.1, x), B.value sample (p.2, x)))
  have hf : Measurable (Function.uncurry f) :=
    hm.comp (measurable_fst.prodMk
      ((hA.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
        (hB.comp (measurable_fst.snd.prodMk measurable_snd))))
  have hdiff (p : Level × Level) (x y : Ω) : |f p x - f p y| ≤ 4 * (a : ℝ) := by
    let z := Ψ (p, (A.value sample (p.1, y), B.value sample (p.2, x)))
    have h₁ : |f p x - z| ≤ (a : ℝ) * |A.value sample (p.1, x) - A.value sample (p.1, y)| := by
      simpa only [Real.dist_eq] using
        (hΨ.1 p (B.value sample (p.2, x))).dist_le_mul (A.value sample (p.1, x)) (A.value sample (p.1, y))
    have h₂ : |z - f p y| ≤ (a : ℝ) * |B.value sample (p.2, x) - B.value sample (p.2, y)| := by
      simpa only [Real.dist_eq] using
        (hΨ.2.1 p (A.value sample (p.1, y))).dist_le_mul (B.value sample (p.2, x)) (B.value sample (p.2, y))
    calc
      _ ≤ |f p x - z| + |z - f p y| := abs_sub_le _ _ _
      _ ≤ (a : ℝ) * 2 + (a : ℝ) * 2 :=
        add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (binary_input_diff A sample p.1 x y) a.coe_nonneg))
          (h₂.trans (mul_le_mul_of_nonneg_left (binary_input_diff B sample p.2 x y) a.coe_nonneg))
      _ = _ := by ring
  refine ⟨hf.sub (hf.stronglyMeasurable.integral_prod_right.measurable.comp measurable_fst), ?_⟩
  intro p x
  have hnorm : ∀ᵐ y ∂Q, ‖f p x - f p y‖ ≤ 4 * (a : ℝ) :=
    .of_forall fun y => (Real.norm_eq_abs _).trans_le (hdiff p x y)
  have hint : Integrable (fun y => f p x - f p y) Q :=
    Integrable.of_bound (measurable_const.sub (hf.comp measurable_prodMk_left)).aestronglyMeasurable
      _ hnorm
  have hfp : Integrable (f p) Q := by
    apply ((integrable_const (f p x)).sub hint).congr
    exact .of_forall fun y => sub_sub_cancel (f p x) (f p y)
  change |f p x - ∫ y, f p y ∂Q| ≤ _
  have he : (∫ _ : Ω, f p x ∂Q) = f p x := by simp
  rw [← he, ← integral_sub (integrable_const (f p x)) hfp, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const hnorm).trans_eq (by simp)

private theorem pos_le_variation {I : Type*} [MeasurableSpace I] (Λ : SignedMeasure I) :
    Λ.toJordanDecomposition.posPart ≤ Λ.totalVariation := le_add_of_nonneg_right bot_le

private theorem neg_le_variation {I : Type*} [MeasurableSpace I] (Λ : SignedMeasure I) :
    Λ.toJordanDecomposition.negPart ≤ Λ.totalVariation := le_add_of_nonneg_left bot_le

private theorem signed_density {I : Type*} [MeasurableSpace I] (Λ : SignedMeasure I) :
    ∃ σ : I → ℝ, Measurable σ ∧ (∀ p, |σ p| ≤ 1) ∧ Λ.totalVariation.withDensityᵥ σ = Λ := by
  let μ := Λ.totalVariation
  let f := Λ.rnDeriv μ
  let σ := fun p => clip 1 (f p)
  have hm : Measurable σ :=
    measurable_const.max (measurable_const.min (Λ.measurable_rnDeriv μ))
  have hsub : ∀ᵐ p ∂μ, |f p| ≤ 1 := by
    filter_upwards [Measure.rnDeriv_le_one_of_le (pos_le_variation Λ),
      Measure.rnDeriv_le_one_of_le (neg_le_variation Λ)] with p h₁ h₂
    have h₁' := ENNReal.toReal_mono ENNReal.one_ne_top h₁
    have h₂' := ENNReal.toReal_mono ENNReal.one_ne_top h₂
    simp only [ENNReal.toReal_one] at h₁' h₂'
    dsimp [f, SignedMeasure.rnDeriv_def]
    exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := Λ.toJordanDecomposition.posPart.rnDeriv μ p)],
      by linarith [ENNReal.toReal_nonneg (a := Λ.toJordanDecomposition.negPart.rnDeriv μ p)]⟩
  have he : σ =ᵐ[μ] f := by
    filter_upwards [hsub] with p hp
    change max (-1) (min 1 (f p)) = f p
    rw [min_eq_right (abs_le.mp hp).2, max_eq_right (abs_le.mp hp).1]
  refine ⟨σ, hm, fun p => clip_bound zero_le_one (f p), ?_⟩
  rw [WithDensityᵥEq.congr_ae he]
  apply SignedMeasure.withDensityᵥ_rnDeriv_eq
  rw [SignedMeasure.absolutelyContinuous_ennreal_iff, VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]

private theorem signedIntegral_congr {I : Type} [MeasurableSpace I] (Λ : SignedMeasure I)
    {f g : I → ℝ} (h : f =ᵐ[Λ.totalVariation] g) :
    signedIntegral Λ f = signedIntegral Λ g := by
  unfold signedIntegral
  rw [integral_congr_ae (h.filter_mono (ae_mono (pos_le_variation Λ))),
    integral_congr_ae (h.filter_mono (ae_mono (neg_le_variation Λ)))]

private theorem signedIntegral_density {I : Type} [MeasurableSpace I] {μ : Measure I}
    {u g : I → ℝ} (hum : Measurable u) (hui : Integrable u μ) (hgm : Measurable g)
    {B : ℝ} (hg : ∀ p, |g p| ≤ B) :
    signedIntegral (μ.withDensityᵥ u) g = ∫ p, u p * g p ∂μ := by
  let := isFiniteMeasure_withDensity_ofReal hui.2
  let := isFiniteMeasure_withDensity_ofReal hui.neg.2
  let J : JordanDecomposition I :=
    { posPart := μ.withDensity (fun p => ENNReal.ofReal (u p))
      negPart := μ.withDensity (fun p => ENNReal.ofReal (-u p))
      mutuallySingular := withDensity_ofReal_mutuallySingular hum }
  have hJ : μ.withDensityᵥ u = J.toSignedMeasure := withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hui
  rw [signedIntegral, hJ, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  change (∫ p, g p ∂μ.withDensity (fun p => ENNReal.ofReal (u p))) -
    (∫ p, g p ∂μ.withDensity (fun p => ENNReal.ofReal (-u p))) = _
  have hneg : Measurable (fun p => ENNReal.ofReal (-u p)) := hum.neg.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hum.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hneg
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  have hb : ∀ᵐ p ∂μ, ‖g p‖ ≤ B := .of_forall fun p => (Real.norm_eq_abs _).trans_le (hg p)
  rw [← integral_sub (hui.pos_part.mul_bdd hgm.aestronglyMeasurable hb)
    (hui.neg_part.mul_bdd hgm.aestronglyMeasurable hb)]
  congr 1
  funext p
  by_cases h : 0 ≤ u p
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]

private theorem occurrence_sum {n : ℕ} (Λ : Fin n → SignedMeasure (Level × Level)) :
    occurrenceVariation (List.ofFn Λ) = ∑ j, (Λ j).totalVariation := by
  simp [occurrenceVariation, List.map_ofFn, List.sum_ofFn]

private theorem occurrence_singleton (Λ : SignedMeasure (Level × Level)) :
    occurrenceVariation [Λ] = Λ.totalVariation := by
  simp [occurrenceVariation]

private theorem weighted_occurrence_le {n : ℕ} {μ : Measure (Level × Level)}
    (u : Fin n → Level × Level → ℝ) (hu : ∀ j, Measurable (u j))
    (hui : ∀ j, Integrable (u j) μ) (hb : ∀ᵐ p ∂μ, (∑ j, |u j p|) ≤ 1) :
    occurrenceVariation (List.ofFn (fun j => μ.withDensityᵥ (u j))) ≤ μ := by
  rw [occurrence_sum]
  simp_rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ (hui _)]
  have he : (∑ j, μ.withDensity (fun p => ‖u j p‖ₑ)) =
      μ.withDensity (fun p => ∑ j, ‖u j p‖ₑ) := by
    ext s hs
    simp only [Measure.finsetSum_apply, withDensity_apply _ hs]
    rw [lintegral_finsetSum _ (fun j _ => (hu j).enorm)]
  rw [he]
  calc
    _ ≤ μ.withDensity 1 := by
      apply withDensity_mono
      filter_upwards [hb] with p hp
      change (∑ j, ‖u j p‖ₑ) ≤ 1
      simp_rw [← ofReal_norm, Real.norm_eq_abs]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp
    _ = μ := withDensity_one

private theorem genuine_of_le {Ω : Type} [MeasurableSpace Ω] {D : Trial} {Q : Measure Ω}
    {sample : Ω → Sample D} {A : BinaryPinInput D Ω} {μ ν : Measure Level}
    (h : A.IsGenuine Q sample ν) (hle : μ ≤ ν) : A.IsGenuine Q sample μ := by
  refine ⟨h.1, ?_⟩
  cases A with
  | self => trivial
  | prefixClip => trivial
  | rawClip pair => exact ⟨h.2.1, h.2.2.filter_mono (ae_mono hle)⟩

private def BinaryBandPins {Ω : Type} [MeasurableSpace Ω] (D : Trial) (i : ℕ) (Cdom C k : ℝ)
    (Q : Measure Ω) (sample : Ω → Sample D) : Prop :=
  ∀ (n : ℕ) (L : Fin n → SignedMeasure (Level × Level)) (a : ℝ≥0)
    (Ψ : Fin n → (Level × Level) × (ℝ × ℝ) → ℝ),
    (∀ j, (L j).totalVariation {p | ¬ p.2 ≤ p.1} = 0) →
    OccurrenceBounds D i Cdom (List.ofFn L) →
    (∀ j, AnchoredBinaryTest (L j) a (Ψ j)) →
    ∀ (A B : BinaryPinInput D Ω),
      A.IsGenuine Q sample ((occurrenceVariation (List.ofFn L)).map Prod.fst) →
      B.IsGenuine Q sample ((occurrenceVariation (List.ofFn L)).map Prod.snd) →
      ∃ Ψ₀ : Fin n → (Level × Level) × (ℝ × ℝ) → ℝ,
        (∀ j, AnchoredProjectionVersion (L j) a (Ψ j) (Ψ₀ j)) ∧
        (∑ j : Fin n, ∫ x, (signedIntegral (L j)
          (fun p => centeredBinaryPinTest Q (A.value sample) (B.value sample) (Ψ₀ j) p x))^2 ∂Q) ≤
          C * (logSize D.N)^k * (a : ℝ)^2 * (2 * Cdom) / clockMass D.N D.β D.ρ

private def binaryRadius (D : Trial) (Cdom C k : ℝ) : ℝ :=
  Real.sqrt (C * (logSize D.N)^k * (2 * Cdom) / clockMass D.N D.β D.ρ)

set_option maxHeartbeats 700000 in
private theorem signed_binary_pin {Ω : Type} [MeasurableSpace Ω] (D : Trial) (i : ℕ)
    (Q : Measure Ω) [IsProbabilityMeasure Q] (sample : Ω → Sample D)
    {Cdom C k : ℝ} (hpin : BinaryBandPins D i Cdom C k Q sample)
    (hdom : 0 ≤ Cdom) (hC : 0 ≤ C) (hM : 0 < clockMass D.N D.β D.ρ)
    {Λ : SignedMeasure (Level × Level)} {A B : BinaryPinInput D Ω} {a : ℝ≥0}
    {Ψ : (Level × Level) × (ℝ × ℝ) → ℝ} (h : BinaryProjectionTestOn D Q sample i Cdom Λ A B a Ψ) :
    ∃ Ψ₀ σ, SignedBinaryProjectionFamilyOn D Q sample Λ A B a Ψ Ψ₀ σ ∧
      WeightedPinBound Λ.totalVariation Q
        (fun p x => σ p * centeredBinaryPinTest Q (A.value sample) (B.value sample) Ψ₀ p x)
        ((a : ℝ) * binaryRadius D Cdom C k) := by
  classical
  obtain ⟨hsupp, hocc, hΨ, hA, hB⟩ := h
  let one : Fin 1 → SignedMeasure (Level × Level) := fun _ => Λ
  have hone : List.ofFn one = [Λ] := by simp [one, List.ofFn_succ]
  obtain ⟨Ψs, hΨs, _⟩ := hpin 1 one a (fun _ => Ψ) (fun _ => hsupp)
    (by simpa only [hone] using hocc) (fun _ => hΨ) A B
    (by simpa only [hone, occurrence_singleton] using hA)
    (by simpa only [hone, occurrence_singleton] using hB)
  let Ψ₀ := Ψs 0
  have hver : AnchoredProjectionVersion Λ a Ψ Ψ₀ := hΨs 0
  obtain ⟨σ, hσ, hσb, hσd⟩ := signed_density Λ
  let Z := centeredBinaryPinTest Q (A.value sample) (B.value sample) Ψ₀
  obtain ⟨hZm, hZb⟩ := binary_centered (Q := Q) hA.1 hB.1 hver.1 hver.2.1
  let U := fun p x => σ p * Z p x
  have hU : Measurable (Function.uncurry U) := (hσ.comp measurable_fst).mul hZm
  have hUb (p x) : |U p x| ≤ 4 * (a : ℝ) := by
    rw [show U p x = σ p * Z p x from rfl, abs_mul]
    exact (mul_le_mul (hσb p) (hZb p x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨Ψ₀, σ, ⟨hver, hσ, hσb, hσd, by positivity, hU, fun p => .of_forall (hUb p)⟩,
    mul_nonneg a.coe_nonneg (Real.sqrt_nonneg _), ?_⟩
  intro n b hb hba
  let μ := Λ.totalVariation
  let u := fun (j : Fin n) p => b j p * σ p
  let L (j : Fin n) : SignedMeasure (Level × Level) := μ.withDensityᵥ (u j)
  have hum j : Measurable (u j) := (hb j).mul hσ
  have husum : ∀ᵐ p ∂μ, (∑ j, |u j p|) ≤ 1 := by
    filter_upwards [hba] with p hp
    refine (Finset.sum_le_sum fun j _ => ?_).trans hp
    rw [show u j p = b j p * σ p from rfl, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hσb p)
  have hui j : Integrable (u j) μ := by
    apply Integrable.of_bound (hum j).aestronglyMeasurable 1
    filter_upwards [husum] with p hp
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun l => |u l p|)
      (fun l _ => abs_nonneg _) (Finset.mem_univ j)).trans hp
  have hsum := weighted_occurrence_le u hum hui husum
  have hle (j : Fin n) : (L j).totalVariation ≤ μ := by
    apply le_trans _ hsum
    rw [occurrence_sum]
    exact Finset.single_le_sum (f := fun l => (L l).totalVariation)
      (fun l _ => bot_le) (Finset.mem_univ j)
  have hfst := Measure.map_mono hsum (measurable_fst : Measurable (Prod.fst : Level × Level → Level))
  have hsnd := Measure.map_mono hsum (measurable_snd : Measurable (Prod.snd : Level × Level → Level))
  unfold OccurrenceBounds at hocc
  simp only [occurrence_singleton] at hocc
  obtain ⟨Ψ', hΨ', hbound⟩ := hpin n L a (fun _ => Ψ₀)
    (fun j => nonpos_iff_eq_zero.mp ((hle j _).trans_eq hsupp))
    ⟨hfst.trans hocc.1, hsnd.trans hocc.2⟩
    (fun j => ⟨hver.2.1.1, hver.2.1.2.1,
      fun x y => (hver.2.1.2.2 x y).mono_ac (Measure.absolutelyContinuous_of_le (hle j))⟩)
    A B (genuine_of_le hA hfst) (genuine_of_le hB hsnd)
  have he (j : Fin n) :
      (fun x => ∫ p, b j p * U p x ∂μ) =
      (fun x => signedIntegral (L j)
        (fun p => centeredBinaryPinTest Q (A.value sample) (B.value sample) (Ψ' j) p x)) := by
    funext x
    have heq : ∀ᵐ p ∂(L j).totalVariation, ∀ v w : ℝ, Ψ' j (p, (v,w)) = Ψ₀ (p, (v,w)) := by
      filter_upwards [(hΨ' j).2.2.2] with p hp v w
      rw [hp, hver.2.2.1, sub_zero]
    have hcenter : (fun p => centeredBinaryPinTest Q (A.value sample) (B.value sample) (Ψ' j) p x)
        =ᵐ[(L j).totalVariation] (fun p => Z p x) := by
      filter_upwards [heq] with p hp
      simp only [Z, centeredBinaryPinTest, hp]
    calc
      _ = ∫ p, u j p * Z p x ∂μ := by simp only [u, U, mul_assoc]
      _ = signedIntegral (L j) (fun p => Z p x) :=
        (signedIntegral_density (hum j) (hui j) (measurable_label_slice hZm x) (fun p => hZb p x)).symm
      _ = _ := (signedIntegral_congr (L j) hcenter).symm
  have hn (j : Fin n) :
      lpNorm (fun x => ∫ p, b j p * U p x ∂μ) 2 Q ^ 2 =
      ∫ x, (signedIntegral (L j)
        (fun p => centeredBinaryPinTest Q (A.value sample) (B.value sample) (Ψ' j) p x))^2 ∂Q := by
    rw [lpNorm_two_sq (measurable_integrated_mul hU (hb j))]
    exact integral_congr_ae (.of_forall fun x => congrArg (fun y : ℝ => y^2) (congrFun (he j) x))
  have hl := logSize_ge_one D.N
  calc
    _ = _ := Finset.sum_congr rfl (fun j _ => hn j)
    _ ≤ C * (logSize D.N)^k * (a : ℝ)^2 * (2 * Cdom) / clockMass D.N D.β D.ρ := hbound
    _ = _ := by
      rw [mul_pow, binaryRadius, Real.sq_sqrt (by positivity)]
      ring

private theorem variation_mass {D : Trial} {i : ℕ} {Cdom : ℝ} (hdom : 0 ≤ Cdom)
    {Λ : SignedMeasure (Level × Level)} (h : OccurrenceBounds D i Cdom [Λ]) :
    Λ.totalVariation.real univ ≤ Cdom := by
  have hband : (freeMeasure D).restrict (cdfBand D i) univ ≤ 1 := by
    refine (Measure.restrict_le_self (μ := freeMeasure D) _).trans ?_
    rw [← freeQuantile_map D, Measure.map_apply (freeQuantile_meas D) MeasurableSet.univ, preimage_univ]
    exact freeRanks_le_one D
  have hle := h.1 univ
  rw [occurrence_singleton, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    Measure.smul_apply, smul_eq_mul] at hle
  have hs : Λ.totalVariation univ ≤ ENNReal.ofReal Cdom :=
    hle.trans (mul_le_of_le_one_right zero_le hband)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hdom)

private theorem weightedPin_mono {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {μ : Measure I} {Q : Measure Ω} {U : I → Ω → ℝ} {R R' : ℝ}
    (h : WeightedPinBound μ Q U R) (hle : R ≤ R') : WeightedPinBound μ Q U R' := by
  have hR' := h.1.trans hle
  exact ⟨hR', fun n b hm hb => (h.2 n b hm hb).trans ((sq_le_sq₀ h.1 hR').2 hle)⟩

private theorem rankPrice_congr {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure ℝ} {Q : Measure Ω} {k : I → ℝ → ℝ}
    {A A' B : I → ℝ → Ω → ℝ} {price : ℝ}
    (he : ∀ᵐ i ∂μ, A i = A' i) :
    RankProjectionPriceOn μ ν Q k A B price ↔ RankProjectionPriceOn μ ν Q k A' B price := by
  have hh : (fun x => ∫ i, ∫ w, k i w * A i w x * B i w x ∂ν ∂μ) =
      (fun x => ∫ i, ∫ w, k i w * A' i w x * B i w x ∂ν ∂μ) := by
    funext x
    exact integral_congr_ae (he.mono fun i hi => by simp only [hi])
  let good (H : Ω → ℝ) := Integrable H Q ∧ lpNorm H 1 Q ≤ price ∧
    ∀ (W : Ω → ℝ) (C : ℝ), Measurable W → (∀ᵐ x ∂Q, |W x| ≤ C) →
      Integrable (fun x => W x * H x) Q ∧ |∫ x, W x * H x ∂Q| ≤ C * price
  change good (fun x => ∫ i, ∫ w, k i w * A i w x * B i w x ∂ν ∂μ) ↔
    good (fun x => ∫ i, ∫ w, k i w * A' i w x * B i w x ∂ν ∂μ)
  rw [hh]

private theorem rankPrice_mono {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q] {k : I → ℝ → ℝ}
    {A B : I → ℝ → Ω → ℝ} {price price' : ℝ} (h : RankProjectionPriceOn μ ν Q k A B price)
    (hle : price ≤ price') : RankProjectionPriceOn μ ν Q k A B price' := by
  refine ⟨h.1, h.2.1.trans hle, ?_⟩
  intro W C hW hb
  obtain ⟨hint, hbound⟩ := h.2.2 W C hW hb
  obtain ⟨x, hx⟩ := hb.exists
  exact ⟨hint, hbound.trans (mul_le_mul_of_nonneg_left hle ((abs_nonneg (W x)).trans hx))⟩

private theorem single_bounds_adjust {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q] {k : I → ℝ → ℝ}
    {U U' : I → Ω → ℝ} {V : ℝ → Ω → ℝ} {Amax Bmax price price' : ℝ}
    (he : ∀ᵐ i ∂μ, U i = U' i) (hle : price ≤ price')
    (h : SingleProjectionRankBoundsOn μ ν Q k U V Amax Bmax price) :
    SingleProjectionRankBoundsOn μ ν Q k U' V Amax Bmax price' := by
  have hsame : ∀ᵐ i ∂μ, (fun _ : ℝ => U i) = fun _ : ℝ => U' i :=
    he.mono fun i hi => congrArg (fun w : Ω → ℝ => fun _ : ℝ => w) hi
  refine ⟨rankPrice_mono ((rankPrice_congr hsame).mp h.1) hle, ?_⟩
  intro F hF
  obtain ⟨hf, hr⟩ := h.2 F hF
  constructor
  · intro d hd
    obtain ⟨W, hW, hp⟩ := hf d hd
    exact ⟨W, hW, rankPrice_mono ((rankPrice_congr hsame).mp hp) hle⟩
  · intro d hd
    obtain ⟨W, ⟨hWm, hWb, hW⟩, hp⟩ := hr d hd
    refine ⟨W, ⟨hWm, hWb, ?_⟩, rankPrice_mono hp hle⟩
    filter_upwards [hW, he] with i hi hUi
    simpa only [hUi] using hi

private theorem bounded_weight {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {μ : Measure I} {Q : Measure Ω} {U : I → Ω → ℝ} {f : I → ℝ} {a : ℝ}
    (hU : Measurable (Function.uncurry U)) (hUb : ∀ i x, |U i x| ≤ 2)
    (hf : Measurable f) (ha : 0 ≤ a) (hfa : ∀ᵐ i ∂μ, |f i| ≤ a) :
    ∃ g : I → ℝ, Measurable g ∧ (∀ i, |g i| ≤ a) ∧ g =ᵐ[μ] f ∧
      BoundedPinFamily Q (fun i x => g i * U i x) (2*a) := by
  let t := {i | |f i| ≤ a}
  let g := t.indicator f
  have hg : Measurable g := hf.indicator (measurableSet_le hf.abs measurable_const)
  have hgb (i : I) : |g i| ≤ a := by
    by_cases hi : i ∈ t
    · exact (congrArg abs (indicator_of_mem hi f)).le.trans hi
    · simpa [g, indicator_of_notMem hi] using ha
  refine ⟨g, hg, hgb, hfa.mono (fun x hx => indicator_of_mem (show x ∈ t from hx) f),
    by positivity, (hg.comp measurable_fst).mul hU, fun i => .of_forall fun x => ?_⟩
  rw [abs_mul, mul_comm 2 a]
  exact mul_le_mul (hgb i) (hUb i x) (abs_nonneg _) ha

private theorem projection_price_le {c₁ c₂ M L p E a b A m r : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hM : 0 < M) (hL : 1 ≤ L) (hp : 0 ≤ p)
    (hE : 0 ≤ E) (ha : 0 ≤ a) (hb : 0 ≤ b) (_hA : 0 ≤ A) (hAm : A ≤ 4*a)
    (hm : 0 ≤ m) (hm' : m ≤ c₂) (hr : r^2 = c₁ * L^p / M) {cd : ℝ} (hcd : 0 ≤ cd) :
    cd * L^2 * b * ((a*r)*r + E*A*2*m) ≤
      cd * (c₁ + 8*c₂) * L^((2 : ℝ)+p) * (M⁻¹+E) * a * b := by
  have hLp : 1 ≤ L^p := Real.one_le_rpow hL hp
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have htail : E*A*2*m ≤ (8*c₂)*L^p*E*a := calc
    _ ≤ E*(4*a)*2*c₂ := by gcongr
    _ = (8*c₂)*1*E*a := by ring
    _ ≤ _ := by gcongr
  have hmain : (a*r)*r = c₁*L^p*M⁻¹*a := by
    rw [show (a*r)*r = a*r^2 by ring, hr, div_eq_mul_inv, mul_comm a]
  calc
    _ ≤ cd * L^2 * b * (c₁*L^p*M⁻¹*a + (8*c₂)*L^p*E*a) := by
      rw [hmain]
      gcongr
    _ = cd * L^2 * b * (L^p*a*(c₁*M⁻¹ + (8*c₂)*E)) := by ring
    _ ≤ cd * L^2 * b * (L^p*a*((c₁ + 8*c₂)*M⁻¹ + (c₁ + 8*c₂)*E)) := by
      gcongr <;> linarith
    _ = _ := by rw [Real.rpow_add hLpos, Real.rpow_two]; ring

set_option maxHeartbeats 800000 in
theorem singleProjectionRanks_of_jointDepth :
    UnaryPinStatement → LocalizedPinStatement → RankCoefficientExpansionJointDepthBoundStatement →
      SKPortable.RankFiberL2ContractionStatement.{0, 0} → SingleProjectionRanksStatement := by
  classical
  intro unary localized jointDepth fiber β precision Cdom hβ hprecision hdom
  obtain ⟨Cu, ku, hCu, hku, hu⟩ := unary β hβ
  obtain ⟨Cb, kb, hCb, hkb, hb⟩ := localized β hβ Cdom hdom
  obtain ⟨Cd, hCd, hd⟩ := jointDepth precision hprecision
  let c₀ := 2 * Cu^2 + 2 * Cb * Cdom
  let c₁ := 1 + Cdom
  let p₀ := 2 * ku + kb
  have hc₀ : 0 < c₀ := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hp₀ : 0 ≤ p₀ := by dsimp [p₀]; positivity
  refine ⟨Cd * (c₀ + 8*c₁), 2 + p₀, by positivity, by positivity, ?_⟩
  intro D K tag hβD hN hSection i j Ω _ P sample firstRank hsample hmaps hfirst hmapf
  dsimp only
  intro useRankClip hV
  let Q := (P : Measure Ω)
  let ν := freeRanks D.s
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  let E := (D.N : ℝ)^(-precision)
  let R := Real.sqrt (c₀ * L^p₀ / M)
  let V := bandRankProjectionTest D j firstRank useRankClip
  let price := Cd * (c₀ + 8*c₁) * L^((2 : ℝ)+p₀) * (M⁻¹+E)
  have hM : 0 < M := positive_clock hSection
  have hL : 1 ≤ L := logSize_ge_one D.N
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hE : 0 ≤ E := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R^2 = c₀ * L^p₀ / M := Real.sq_sqrt (by positivity)
  have hRu : unaryRadius D Cu ku ≤ R := by
    apply (sq_le_sq₀ (unaryRadius_nonneg D hCu.le) hR).mp
    have hsq : (unaryRadius D Cu ku)^2 = 2 * Cu^2 * L^(2*ku) / M := by
      change (Real.sqrt 2 * Cu * L^ku / Real.sqrt M)^2 = _
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt hM.le, mul_comm (2 : ℝ) ku, Real.rpow_mul hLpos.le, Real.rpow_two]
    rw [hsq, hRsq]
    apply div_le_div_of_nonneg_right _ hM.le
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hL (by dsimp [p₀]; linarith))
      (Real.rpow_nonneg hLpos.le _) hc₀.le
  have hRb : binaryRadius D Cdom Cb kb ≤ R := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hR).mp
    change (Real.sqrt (Cb * L^kb * (2*Cdom) / M))^2 ≤ R^2
    rw [Real.sq_sqrt (by positivity), hRsq]
    apply div_le_div_of_nonneg_right _ hM.le
    rw [show Cb * L^kb * (2*Cdom) = (2*Cb*Cdom) * L^kb by ring]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hL (by dsimp [p₀]; linarith))
      (Real.rpow_nonneg hLpos.le _) hc₀.le
  have hpin : UnaryBandPins D Cu ku := by
    intro b f hf c
    obtain ⟨hself, hclip, _⟩ := (hu D K tag hβD hN hSection).2.2.2 b f hf
    cases c
    · exact hself
    · exact hclip
  have hpinBinary : BinaryBandPins D i Cdom Cb kb Q sample := by
    intro n Λ a Ψ hsupp hocc hΨ A B hA hB
    obtain ⟨Ψ₀, hΨ₀, hbound⟩ := hb D K tag hβD hN hSection i n Λ a Ψ hsupp hocc hΨ
      Ω P sample hsample hmaps A B hA hB
    exact ⟨Ψ₀, hΨ₀, hbound.2.1⟩
  have hrank₀ : RankPinBound D j Q V (unaryRadius D Cu ku) :=
    rank_pin fiber D j Q hfirst hmapf useRankClip hCu.le hM hpin
  have hrank : RankPinBound D j Q V R :=
    ⟨hR, fun n b hm hb => (hrank₀.2 n b hm hb).trans ((sq_le_sq₀ hrank₀.1 hR).2 hRu)⟩
  have finish (I : Type) [MeasurableSpace I] (μ : Measure I) [IsFiniteMeasure μ]
      (S : Set (I × ℝ)) (k : I → ℝ → ℝ) (b₀ : ℝ) (hk : RankCoefficientOn D S k b₀)
      {U U' : I → Ω → ℝ} {Amax a : ℝ} (ha : 0 ≤ a) (hAmax : Amax ≤ 4*a)
      (hMass : μ.real univ ≤ c₁) (hU : BoundedPinFamily Q U' Amax)
      (hEqual : ∀ᵐ l ∂μ, U' l = U l) (hweighted : WeightedPinBound μ Q U' (a*R)) :
      SingleProjectionRankBoundsOn μ ν Q k U V Amax 2 (price*a*b₀) := by
    have hb₀ : 0 ≤ b₀ := by
      obtain ⟨u, v, hu, hv, hsum, _⟩ := hk.2.2.2
      linarith
    have hdepth := hd D j I Ω μ Q S k b₀ U' V Amax 2 (a*R) R hN hk hU.2.1 hV hU.2.2
      (fun w => .of_forall (rank_test_bound D j firstRank useRankClip w))
      (fun w hw x => by simp [V, bandRankProjectionTest, hw]) hweighted hrank
    exact single_bounds_adjust hEqual
      (projection_price_le hc₀.le hc₁.le hM hL hp₀ hE ha hb₀ hU.1 hAmax
        measureReal_nonneg hMass hRsq hCd.le) hdepth
  have hfree : (freeMeasure D).real univ ≤ 1 := by
    have hmass : freeMeasure D univ ≤ 1 := by
      rw [← freeQuantile_map D, Measure.map_apply (freeQuantile_meas D) MeasurableSet.univ, preimage_univ]
      exact freeRanks_le_one D
    simpa only [Measure.real, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hmass
  refine ⟨?_, ?_, ?_⟩
  · intro useClip f a hU hf ha hfa S k b₀ hk
    let μ := (freeMeasure D).restrict (cdfBand D i)
    obtain ⟨g, hg, hga, hgf, hU'⟩ := bounded_weight (Q := Q) hU
      (unary_bound D sample useClip) hf ha hfa
    have hweighted := unary_weighted_pin D i Q hsample hmaps useClip hCu.le hM hpin hg ha
      (.of_forall hga)
    have hMass : μ.real univ ≤ c₁ :=
      ((ENNReal.toReal_mono (measure_ne_top _ _)
        (Measure.restrict_le_self (μ := freeMeasure D) (s := cdfBand D i) univ)).trans
        hfree).trans (by dsimp [c₁]; linarith)
    exact finish Level μ S k b₀ hk ha (by linarith) hMass hU'
      (hgf.mono (fun q hq => by rw [hq]))
      (weightedPin_mono hweighted (mul_le_mul_of_nonneg_left hRu ha))
  · intro useClip μ f a hμ hU hf ha hfa S k b₀ hk
    let : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hμ
    obtain ⟨g, hg, hga, hgf, hU'⟩ := bounded_weight (Q := Q) hU
      (rank_test_bound D i sample useClip) hf ha hfa
    have hweighted := rank_weighted_pin fiber D i Q hsample hmaps useClip hCu.le hM hpin hμ hg ha
      (.of_forall hga)
    have hMass : μ.real univ ≤ c₁ := by
      have h₁ := ENNReal.toReal_mono ENNReal.one_ne_top ((hμ univ).trans (freeRanks_le_one D))
      have h₂ : μ.real univ ≤ 1 := by simpa only [Measure.real, ENNReal.toReal_one] using h₁
      exact h₂.trans (by dsimp [c₁]; linarith)
    exact finish ℝ μ S k b₀ hk ha (by linarith) hMass hU'
      (hgf.mono (fun q hq => by rw [hq]))
      (weightedPin_mono hweighted (mul_le_mul_of_nonneg_left hRu ha))
  · intro Λ A B a Ψ h
    obtain ⟨Ψ₀, σ, hfamily, hweighted⟩ :=
      signed_binary_pin D i Q sample hpinBinary hdom.le hCb.le hM h
    refine ⟨Ψ₀, σ, hfamily, ?_⟩
    intro S k b₀ hk
    have hMass : Λ.totalVariation.real univ ≤ c₁ :=
      (variation_mass hdom.le h.2.1).trans (by dsimp [c₁]; linarith)
    exact finish (Level × Level) Λ.totalVariation S k b₀ hk a.coe_nonneg le_rfl hMass
      hfamily.2.2.2.2 (.of_forall fun _ => rfl)
      (weightedPin_mono hweighted (mul_le_mul_of_nonneg_left hRb a.coe_nonneg))

theorem singleProjectionRanksV2_of_deps : SingleProjectionRanksV2Statement :=
  fun unary localized expansion fiber =>
    singleProjectionRanks_of_jointDepth unary localized expansion.2.2.2 fiber

end SKUpper

namespace SKUpper.W.K_5_6dV2_f2f6ff8ca947

theorem main : SKUpper.SingleProjectionRanksV2Statement :=
  SKUpper.singleProjectionRanksV2_of_deps

end SKUpper.W.K_5_6dV2_f2f6ff8ca947
