module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.II.WeightedPlantedVariance
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Statements.II.MarkedLimit
public import SKUpper.Statements.II.PinnedGradientEnergy
public import SKUpper.Statements.II.UnaryPin

import FRSB.WienerReflection
import QuantitativePaper.VectorMagnetizationGauge
import QuantitativeFollowup.FollowupVariationalSourceFacts
import QuantitativeFollowup.MeanIncrementGeometry
import QuantitativeFollowup.VectorMeanIncrementEndpoints
import QuantitativeFollowup.VectorTerminalOverlap
noncomputable section

set_option maxHeartbeats 600000

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace SKUpper

private theorem trial_floor_mem (D : Trial) : D.s ∈ Icc (0 : ℝ) 1 :=
  ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩

private theorem sectionFive_time_pos {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : SectionFive D K tag) : 0 < D.ρ := by
  have htag := h.2.2
  cases tag with
  | ordinary => exact htag.2.1
  | hard =>
    obtain ⟨_, _, μ, _, _, hp⟩ := htag
    exact hp.1
  | middle =>
    obtain ⟨_, _, _, μ, _, hp⟩ := htag
    exact hp.1

private instance freeMeasure_finite (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  ⟨by rw [freeMeasure, parisiFreeMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

private instance physicalLaw_probability (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability _ _ _ _ _

private theorem bandValue_pos (D : Trial) (i : ℕ) : 0 < bandValue D.s i :=
  mul_pos (pow_pos (by norm_num) _) D.floorRange.1

private theorem cdf_measurable (D : Trial) : Measurable (fun q : Level => cdf D q) :=
  (Paper.parisiCDF_monotone _).measurable.comp measurable_subtype_coe

private theorem cdfBand_measurable (D : Trial) (i : ℕ) :
    MeasurableSet (cdfBand D i) := by
  exact (MeasurableSet.const _).inter
    ((measurableSet_le measurable_const (cdf_measurable D)).inter
      ((measurableSet_lt (cdf_measurable D) measurable_const).union
        ((MeasurableSet.const _).inter
          (measurableSet_eq_fun (cdf_measurable D) measurable_const))))

private theorem cdfBand_measure_le (D : Trial) (i : ℕ) :
    ((freeMeasure D).restrict (cdfBand D i)).real univ ≤ 2 * bandValue D.s i := by
  let v := bandValue D.s i
  have hv : 0 < v := bandValue_pos D i
  have hquant := parisiFreeQuantile_measurable D.profile.val D.s
  have hsub : (freeQuantile D ⁻¹' cdfBand D i) ∩ Ioo (0 : ℝ) (1 - D.s) ⊆
      Icc 0 (2 * v) := by
    intro w hw
    have hc := parisiFreeQuantile_printed_cumulative D.profile.val D.s (trial_floor_mem D) hw.2
    change D.s + w ≤ cdf D (freeQuantile D w) at hc
    have hb : v ≤ 1 ∧ v ≤ cdf D (freeQuantile D w) ∧
        (cdf D (freeQuantile D w) < 2 * v ∨
          (1 < 2 * v ∧ cdf D (freeQuantile D w) = 1)) := hw.1
    have hupper : cdf D (freeQuantile D w) ≤ 2 * v := by
      rcases hb.2.2 with h | ⟨h, he⟩
      · exact h.le
      · rw [he]
        exact h.le
    exact ⟨hw.2.1.le, by linarith [D.floorRange.1]⟩
  rw [Measure.real, Measure.restrict_apply_univ, freeMeasure,
    ← parisiFreeQuantile_printed_open_map, Measure.map_apply hquant (cdfBand_measurable D i),
    Measure.restrict_apply (hquant (cdfBand_measurable D i))]
  change (volume ((freeQuantile D ⁻¹' cdfBand D i) ∩ Ioo 0 (1 - D.s))).toReal ≤ 2 * v
  have hm := measure_mono (μ := volume) hsub
  rw [Real.volume_Icc, sub_zero] at hm
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hm

private theorem clip_lipschitz (b : ℝ) : LipschitzWith 1 (clip b) :=
  (LipschitzWith.id.const_min b).const_max (-b)

private theorem clip_odd {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    clip b (-x) = -clip b x := by
  unfold clip
  rcases le_total x (-b) with h | h
  · rw [min_eq_right (by linarith : x ≤ b), max_eq_left h, min_eq_left (by linarith : b ≤ -x),
      max_eq_right (by linarith : -b ≤ b), neg_neg]
  rcases le_total b x with h' | h'
  · rw [min_eq_left h', max_eq_right (by linarith : -b ≤ b),
      min_eq_right (by linarith : -x ≤ b), max_eq_left (by linarith : -x ≤ -b)]
  · rw [min_eq_right h', max_eq_right h, min_eq_right (by linarith : -x ≤ b),
      max_eq_right (by linarith : -b ≤ -x)]

private theorem centeredPairClip_identity (D : Trial) (q : Level) (z : ForkSample D) :
    centeredPairClip D q z.2.1 z.2.2 =
      clip (endpointWidth D.N) (centeredOverlap D q z) - clipMean D q := rfl

private theorem abs_clip_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |clip b x| ≤ b :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_sub_clip_le (b x y : ℝ) : |clip b x - clip b y| ≤ |x - y| := by
  simpa [Real.dist_eq] using (clip_lipschitz b).dist_le_mul x y

private theorem expectedSelf_continuous (D : Trial) :
    Continuous (expectedSelfOverlap D) := by
  have he := continuous_vectorMeanOverlapReal (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)
  convert he.comp continuous_subtype_val using 1
  funext q
  simp only [Function.comp_apply, vectorMeanOverlapReal, projIcc_of_mem zero_le_one q.property]
  rfl

private theorem centeredSelf_measurable (D : Trial) :
    Measurable (fun u : Level × Sample D => centeredSelf D u.1 u.2) := by
  refine measurable_uncurry_of_continuous_of_measurable (u := centeredSelf D) ?_ ?_
  · intro z
    have hm := continuous_vectorMeasureSpinMean_path D.profile.val D.β (oldTime D)
      (oldTimeBound D) z.1
    exact ((hm.norm.pow 2).div_const _).sub (expectedSelf_continuous D)
  · intro q
    exact (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).sub
      measurable_const

private theorem selfOverlap_mem (D : Trial) (q : Level) (z : Sample D) :
    selfOverlap D q z ∈ Icc (0 : ℝ) 1 :=
  vectorSelfOverlap_bounds D.positiveSize _ _ _ _ _ _

private theorem expectedSelf_mem (D : Trial) (q : Level) : expectedSelfOverlap D q ∈ Icc (0 : ℝ) 1 :=
  vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

private theorem centeredSelf_abs_le (D : Trial) (q : Level) (z : Sample D) :
    |centeredSelf D q z| ≤ 1 := by
  have hs := selfOverlap_mem D q z
  have he := expectedSelf_mem D q
  exact abs_le.mpr ⟨by unfold centeredSelf; linarith [hs.1, he.2],
    by unfold centeredSelf; linarith [hs.2, he.1]⟩

private theorem centeredSelf_integral_zero (D : Trial) (q : Level) :
    ∫ z, centeredSelf D q z ∂ physicalLaw D = 0 := by
  have hi : Integrable (selfOverlap D q) (physicalLaw D) :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_vectorSelfOverlap _ _ _ _ q).aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_of_nonneg (selfOverlap_mem D q z).1]
        exact (selfOverlap_mem D q z).2)
  unfold centeredSelf
  rw [integral_sub hi (integrable_const _)]
  have h := integral_vectorSelfOverlap_eq_mean D.positiveSize D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  change (∫ z, selfOverlap D q z ∂ physicalLaw D) = expectedSelfOverlap D q at h
  rw [h]
  simp

private theorem plantedPinArgument_measurable (D : Trial) :
    Measurable (fun u : Level × Sample D => plantedPinArgument D u.1 u.2) := by
  refine measurable_uncurry_of_continuous_of_measurable (u := plantedPinArgument D) ?_ ?_
  · intro z
    exact ((continuous_vectorMeasureOverlapScore_path D.profile.val D.β (oldTime D)
      (oldTimeBound D) z).const_mul 2).sub (expectedSelf_continuous D)
  · intro q
    exact ((measurable_vectorMeasureOverlapScore D.profile.val D.β (oldTime D)
      (oldTimeBound D) q).const_mul 2).sub measurable_const

private theorem plantedPinArgument_abs_le (D : Trial) (q : Level) (z : Sample D) :
    |plantedPinArgument D q z| ≤ 4 := by
  have hs : |spinScore D q z| ≤ 3 / 2 :=
    vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have he := expectedSelf_mem D q
  exact abs_le.mpr ⟨by unfold plantedPinArgument; linarith [(abs_le.mp hs).1, he.2],
    by unfold plantedPinArgument; linarith [(abs_le.mp hs).2, he.1]⟩

private theorem jointSpinWeight_measurable (D : Trial)
    (h : Measurable (fun p : (Couplings D.N × ℝ) × Level × Field D.N =>
      pinRestartSpin D p.1 p.2.1 p.2.2)) (σ : Configuration D.N) :
    Measurable (fun u : Level × Sample D => jointSpinWeight D u.1 u.2 σ) := by
  let U := Level × Sample D
  let φ : U → ℝ≥0 × VectorDisorderBrownianSample D.N := fun u => ((u.1 : ℝ).toNNReal, u.2.1)
  have hφ : Measurable φ :=
    (((continuous_real_toNNReal.measurable.comp measurable_subtype_coe).comp
      (measurable_fst : Measurable (Prod.fst : U → Level))).prodMk
      (measurable_snd.fst : Measurable (fun u : U => u.2.1)))
  let X : U → Field D.N := fun u =>
    vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (φ u).1 (φ u).2
  have hX : Measurable X :=
    (measurable_uncurry_vectorMeasureState (n := D.N) D.profile.val D.β (oldTime D)
      (oldTimeBound D)).comp hφ
  let ψ : U → (Couplings D.N × ℝ) × Level × Field D.N := fun u => (u.2.1.1, u.1, X u)
  have hg : Measurable (fun u : U => u.2.1.1) :=
    (measurable_snd : Measurable (Prod.snd : U → Sample D)).fst.fst
  have hq : Measurable (fun u : U => u.1) := measurable_fst
  have hψ : Measurable ψ := hg.prodMk (hq.prodMk hX)
  have hS : Measurable (fun m : Measure (Configuration D.N) => (m {σ}).toReal) :=
    (Measure.measurable_coe (measurableSet_singleton σ)).ennreal_toReal
  simpa only [jointSpinWeight, restartSpinWeight, pinRestartSpin, Measure.real, Function.comp_def,
    ψ, X, φ] using hS.comp (h.comp hψ)

private theorem pairClip_measurable (D : Trial)
    (h : Measurable (fun p : (Couplings D.N × ℝ) × Level × Field D.N =>
      pinRestartSpin D p.1 p.2.1 p.2.2)) :
    Measurable (fun u : Level × Sample D => pairClip D u.1 u.2) := by
  unfold pairClip
  refine Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun τ _ => ?_
  exact ((jointSpinWeight_measurable D h σ).mul (jointSpinWeight_measurable D h τ)).mul
    ((clip_lipschitz _).continuous.measurable.comp
      (measurable_const.sub ((expectedSelf_continuous D).measurable.comp measurable_fst)))

private theorem square_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂ μ)^2 ≤ (∫ x, (f x)^2 ∂ μ) * (∫ x, (g x)^2 ∂ μ) := by
  have hTwo : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (hTwo ▸ hf) (hTwo ▸ hg)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs] at h
  have hab : |∫ x, f x * g x ∂ μ| ≤
      Real.sqrt (∫ x, (f x)^2 ∂ μ) * Real.sqrt (∫ x, (g x)^2 ∂ μ) := by
    refine (abs_integral_le_integral_abs.trans ?_)
    simp only [abs_mul]
    simpa [Real.sqrt_eq_rpow, one_div] using h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
  simpa only [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] using hsq

private theorem probability_square_integral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ} (hg : MemLp g 2 μ) :
    (∫ x, g x ∂ μ)^2 ≤ ∫ x, (g x)^2 ∂ μ := by
  simpa using square_integral_mul_le (memLp_const (1 : ℝ) : MemLp _ 2 μ) hg

private theorem kernel_square_clip_le (D : Trial) (q : Level) (z : Sample D) :
    let κ := cavityVectorEndpointFreshKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
    pairClip D q z =
      ∫ p : Configuration D.N × Configuration D.N,
        clip (endpointWidth D.N) (overlap D.N p.1 p.2 - expectedSelfOverlap D q)
          ∂(κ z).prod (κ z) := by
  intro κ
  let A := fun p : Configuration D.N × Configuration D.N =>
    clip (endpointWidth D.N) (overlap D.N p.1 p.2 - expectedSelfOverlap D q)
  have hi : Integrable A ((κ z).prod (κ z)) :=
    (integrable_const (endpointWidth D.N)).mono' (measurable_of_finite A).aestronglyMeasurable
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact abs_clip_le (by unfold endpointWidth; positivity) _)
  rw [integral_fintype hi, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  rw [show ({(σ, τ)} : Set (Configuration D.N × Configuration D.N)) = {σ} ×ˢ {τ} by ext; simp,
    Measure.real, Measure.prod_prod, ENNReal.toReal_mul, smul_eq_mul]
  rfl

private theorem pairClip_abs_le (D : Trial) (q : Level) (z : Sample D) :
    |pairClip D q z| ≤ endpointWidth D.N := by
  let κ := cavityVectorEndpointFreshKernel (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D) q
  let F := fun p : Configuration D.N × Configuration D.N =>
    clip (endpointWidth D.N) (overlap D.N p.1 p.2 - expectedSelfOverlap D q)
  have h : |∫ p, F p ∂ (κ z).prod (κ z)| ≤ endpointWidth D.N := by
    have hF (p : Configuration D.N × Configuration D.N) : ‖F p‖ ≤ endpointWidth D.N :=
      abs_clip_le (by unfold endpointWidth; positivity) _
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := (κ z).prod (κ z)) (.of_forall hF)
  rw [kernel_square_clip_le]
  exact h

private theorem physicalThermalSquare_eq (D : Trial) (q : Level) :
    let κ := cavityVectorEndpointFreshKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
    physicalThermalSquare D q =
      ∫ z, ∫ p : Configuration D.N × Configuration D.N,
        (overlap D.N p.1 p.2 - selfOverlap D q z)^2 ∂(κ z).prod (κ z) ∂ physicalLaw D := by
  intro κ
  have hr : replicaLaw D q = physicalLaw D ⊗ₘ (κ ×ₖ κ) := by
    unfold replicaLaw vectorConditionalReplicaLaw physicalLaw
    apply Measure.compProd_congr
    filter_upwards [vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q] with z hz
    simp [κ, Kernel.prod_apply, hz, cavityVectorEndpointFreshKernel]
  have hP : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability _ _ _ _ _ q
  let A := fun p : ForkSample D => (overlap D.N p.2.1 p.2.2 - selfOverlap D q p.1)^2
  have hM : Measurable A :=
    (((measurable_of_finite fun p : Configuration D.N × Configuration D.N =>
          overlap D.N p.1 p.2).comp measurable_snd).sub
      ((measurable_vectorSelfOverlap _ _ _ _ q).comp measurable_fst)).pow_const 2
  have hI : Integrable A (replicaLaw D q) :=
    (integrable_const (4 : ℝ)).mono' hM.aestronglyMeasurable (.of_forall fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have ho := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize p.2.1 p.2.2)
      have hs := selfOverlap_mem D q p.1
      change (overlap D.N p.2.1 p.2.2 - selfOverlap D q p.1)^2 ≤ _
      nlinarith [hs.1, hs.2, ho.1, ho.2])
  rw [hr] at hI
  unfold physicalThermalSquare
  rw [hr, Measure.integral_compProd hI]
  simp only [Kernel.prod_apply]
  rfl

private theorem fieldGauge_global_flip {n : ℕ} (x : Field n) :
    fieldGauge (fun _ : Fin n => false) x = -x := by
  ext i
  simp [Paper.spinSign, PiLp.neg_apply]

private theorem measureGradient_neg {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ)
    (ht : t ≤ 1) (q : Level) (p : Couplings n × ℝ) (x : Field n) :
    vectorMeasureGradient μ β t q p (-x) = -vectorMeasureGradient μ β t q p x := by
  have hf (j : ℕ) :
      vectorDyadicTailGradient μ β t q j p (-x) = -vectorDyadicTailGradient μ β t q j p x := by
    unfold vectorDyadicTailGradient
    rw [vectorFiniteTailGradient_eq_magnetization, vectorFiniteTailGradient_eq_magnetization]
    let scheme := vectorClampedScheme (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) q q.property
    have hg := vectorMagnetization_gauge scheme (fun _ : Fin n => false) β t p (vectorDyadicIndex j + 1 + 2) x
    rw [completionGauge_global_flip, fieldGauge_global_flip, fieldGauge_global_flip] at hg
    exact hg
  refine tendsto_nhds_unique (tendsto_vectorDyadicTailGradient μ β t ht q p (-x)) ?_
  simpa only [hf] using (tendsto_vectorDyadicTailGradient μ β t ht q p x).neg

private theorem wienerMeasure_neg (n : ℕ) :
    (vectorWienerMeasure n).map (fun w : VectorWienerPath n => -w) = vectorWienerMeasure n := by
  unfold vectorWienerMeasure
  change (Measure.pi (fun _ : Fin n => Paper.canonicalWienerMeasure)).map
    (fun w i => -w i) = Measure.pi (fun _ : Fin n => Paper.canonicalWienerMeasure)
  rw [Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  simp only [FRSB.canonicalWienerMeasure_reflection]

private theorem endpoint_path_neg {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (g : Couplings n × ℝ) (w : VectorWienerPath n) :
    (cavityVectorEndpointAdvance μ β t ht 0 ((g, 0), -w)).2 =
      -(cavityVectorEndpointAdvance μ β t ht 0 ((g, 0), w)).2 := by
  let d := vectorTimeShiftDriftData (vectorMeasureDriftData (n := n) μ β t ht)
    ((↑(0 : Level) : ℝ).toNNReal)
  let vol := Real.sqrt ((1 - t) * β^2)
  let T := vectorRestartHorizon (0 : Level)
  let X := vectorNoiseStatePath d vol T ((g, 0), w)
  have hneg (s : ℝ) : vectorContinuousNoise (-w) s = -vectorContinuousNoise w s := by
    ext i
    simp [vectorContinuousNoise, ContinuousMap.neg_apply, PiLp.toLp_apply, PiLp.neg_apply]
    ring
  have hd (s : ℝ≥0) (x : Field n) : d.drift s g (-x) = -d.drift s g x := by
    change _ • vectorMeasureGradient μ β t _ g (-x) = -(_ • vectorMeasureGradient μ β t _ g x)
    rw [measureGradient_neg μ β t ht, smul_neg]
  have he (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :
      -X r = (0 : Field n) + vol • vectorContinuousNoise (-w) r +
        ∫ s in 0..r, d.drift s.toNNReal g (-X s) := by
    simp_rw [hneg, smul_neg, hd, intervalIntegral.integral_neg, zero_add]
    have hx := vectorNoiseStatePath_equation d vol T ((g, 0), w) r hr
    change X r = (0 : Field n) + vol • vectorContinuousNoise w r +
      ∫ s in 0..r, d.drift s.toNNReal g (X s) at hx
    rw [hx, zero_add, neg_add]
  have h := vectorNoiseStatePath_unique d vol T ((g, 0), -w) (fun r => -X r)
    (continuous_vectorNoiseStatePath d vol T _).neg he 1 (by
      simp [T, vectorRestartHorizon])
  have hzero : ((0 : Level) : ℝ) = 0 := rfl
  simpa only [cavityVectorEndpointAdvance, vectorNoiseRestartStatePath, hzero, sub_zero, X, d, T, vol]
    using h.symm

private theorem terminalMean_singleton {n : ℕ} (E : Configuration n → ℝ) (τ : Configuration n) :
    terminalMean E (({τ} : Set (Configuration n)).indicator (fun _ => 1)) = terminalWeight E τ := by
  classical
  unfold terminalMean
  simp only [Set.indicator_apply, Set.mem_singleton_iff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single τ]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

private theorem endpoint_weight_integral {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ)
    (ht : t ≤ 1) (q : Level) (g : Couplings n × ℝ) (x : Field n) (σ : Configuration n) :
    (cavityVectorEndpointSpinKernel μ β t ht q (g, x)).real {σ} =
      ∫ w, terminalWeight (vectorTerminalExponent n β t g
        (cavityVectorEndpointAdvance μ β t ht q ((g, x), w)).2) σ ∂ vectorWienerMeasure n := by
  let d : Configuration n → ℝ := ({σ} : Set (Configuration n)).indicator (fun _ => 1)
  have h := cavityVectorEndpointSpinKernel_mean μ β t ht q d (g, x)
  have hd : (∫ τ, d τ ∂ cavityVectorEndpointSpinKernel μ β t ht q (g, x)) =
      (cavityVectorEndpointSpinKernel μ β t ht q (g, x)).real {σ} :=
    integral_indicator_one (measurableSet_singleton σ)
  rw [hd] at h
  refine h.trans (integral_congr_ae (.of_forall fun _ => ?_))
  exact terminalMean_singleton _ σ

private theorem terminalWeight_flip {n : ℕ} (β t : ℝ) (g : Couplings n × ℝ)
    (x : Field n) (σ : Configuration n) :
    terminalWeight (vectorTerminalExponent n β t g (-x)) σ =
      terminalWeight (vectorTerminalExponent n β t g x) (spinGauge (fun _ => false) σ) := by
  let F := spinGaugeEquiv (fun _ : Fin n => false)
  have hE (η : Configuration n) :
      vectorTerminalExponent n β t g (-x) η = vectorTerminalExponent n β t g x (F η) := by
    have h := vectorTerminalExponent_gauge (fun _ : Fin n => false) η β t g x
    rw [completionGauge_global_flip, fieldGauge_global_flip] at h
    exact h
  unfold terminalWeight terminalPartition
  simp_rw [hE]
  rw [F.sum_comp (fun η => Real.exp (vectorTerminalExponent n β t g x η))]
  rfl

private theorem integral_wiener_neg {n : ℕ} (f : VectorWienerPath n → ℝ) (hf : Measurable f) :
    (∫ w, f (-w) ∂ vectorWienerMeasure n) = ∫ w, f w ∂ vectorWienerMeasure n := by
  have hn : Measurable (fun w : VectorWienerPath n => -w) := measurable_neg
  have h := integral_map (μ := vectorWienerMeasure n) hn.aemeasurable hf.aestronglyMeasurable
  rw [wienerMeasure_neg] at h
  exact h.symm

private theorem measurable_terminal_weight {n : ℕ} (β t : ℝ) (σ : Configuration n) :
    Measurable (fun p : VectorState n => terminalWeight (vectorTerminalExponent n β t p.1 p.2) σ) := by
  unfold terminalWeight terminalPartition
  have hm (τ : Configuration n) :
      Measurable (fun p : VectorState n => Real.exp (vectorTerminalExponent n β t p.1 p.2 τ)) :=
    Real.measurable_exp.comp (measurable_vectorTerminalExponent_state n β t τ)
  exact (hm σ).div (Finset.measurable_sum _ (fun τ _ => hm τ))

private theorem measurable_endpoint_weight {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ)
    (ht : t ≤ 1) (q : Level) (g : Couplings n × ℝ) (x : Field n) (σ : Configuration n) :
    Measurable (fun w : VectorWienerPath n => terminalWeight (vectorTerminalExponent n β t g
      (cavityVectorEndpointAdvance μ β t ht q ((g, x), w)).2) σ) := by
  let G := fun w : VectorWienerPath n => cavityVectorEndpointAdvance μ β t ht q ((g, x), w)
  have hInput : Measurable (fun w : VectorWienerPath n => ((g, x), w)) :=
    measurable_const.prodMk measurable_id
  have hG : Measurable G := (measurable_cavityVectorEndpointAdvance (n := n) μ β t ht q).comp hInput
  change Measurable ((fun p : VectorState n =>
    terminalWeight (vectorTerminalExponent n β t p.1 p.2) σ) ∘ G)
  exact (measurable_terminal_weight β t σ).comp hG

private theorem endpoint_root_flip {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (g : Couplings n × ℝ) (σ : Configuration n) :
    (cavityVectorEndpointSpinKernel μ β t ht 0 (g, 0)).real {spinGauge (fun _ => false) σ} =
      (cavityVectorEndpointSpinKernel μ β t ht 0 (g, 0)).real {σ} := by
  rw [endpoint_weight_integral, endpoint_weight_integral]
  let X := fun w : VectorWienerPath n => (cavityVectorEndpointAdvance μ β t ht 0 ((g, 0), w)).2
  let W := fun w => terminalWeight (vectorTerminalExponent n β t g (X w)) σ
  calc
    _ = ∫ w, W (-w) ∂ vectorWienerMeasure n := by
      apply integral_congr_ae
      refine .of_forall fun w => ?_
      change _ = terminalWeight (vectorTerminalExponent n β t g (X (-w))) σ
      have hx : X (-w) = -(X w) := endpoint_path_neg μ β t ht g w
      rw [hx, terminalWeight_flip]
    _ = _ := integral_wiener_neg W (measurable_endpoint_weight μ β t ht 0 g 0 σ)

private theorem root_restart_flip (D : Trial) (z : Sample D) (σ : Configuration D.N) :
    jointSpinWeight D 0 z (spinGauge (fun _ => false) σ) = jointSpinWeight D 0 z σ := by
  unfold jointSpinWeight restartSpinWeight
  simp only [show (↑(0 : Level) : ℝ).toNNReal = 0 by simp, vectorMeasureState_zero]
  exact endpoint_root_flip D.profile.val D.β (oldTime D) (oldTimeBound D) z.1.1 σ

private theorem overlap_flip_right {n : ℕ} (σ τ : Configuration n) :
    overlap n σ (spinGauge (fun _ => false) τ) = -overlap n σ τ := by
  unfold overlap
  simp_rw [spinSign_spinGauge, show Paper.spinSign false = (-1 : ℝ) from rfl, neg_one_mul,
    mul_neg, Finset.sum_neg_distrib]
  rw [mul_neg]

private theorem pairClip_root_zero (D : Trial) (h : expectedSelfOverlap D 0 = 0) (z : Sample D) :
    pairClip D 0 z = 0 := by
  classical
  unfold pairClip
  rw [h]
  simp only [sub_zero]
  apply Finset.sum_eq_zero
  intro σ _
  let f := fun τ : Configuration D.N => jointSpinWeight D 0 z σ *
    jointSpinWeight D 0 z τ * clip (endpointWidth D.N) (overlap D.N σ τ)
  let F : Configuration D.N ≃ Configuration D.N := spinGaugeEquiv (fun _ => false)
  have he (τ : Configuration D.N) : f (F τ) = -f τ := by
    simp only [f, F, spinGaugeEquiv, Equiv.coe_fn_mk, root_restart_flip, overlap_flip_right,
      clip_odd (show 0 ≤ endpointWidth D.N from by unfold endpointWidth; positivity), mul_neg]
  have hs := F.sum_comp f
  simp_rw [he, Finset.sum_neg_distrib] at hs
  change ∑ τ, f τ = 0
  linarith

private theorem clip_root_zero (D : Trial) (h : expectedSelfOverlap D 0 = 0) :
    (∀ᵐ z ∂ physicalLaw D, projectedClip D 0 z = 0) ∧ clipMean D 0 = 0 := by
  have hm : clipMean D 0 = 0 := by
    simp [clipMean, pairClip_root_zero D h]
  exact ⟨.of_forall fun z => by simp [projectedClip, pairClip_root_zero D h z, hm], hm⟩

private theorem memLp_of_abs_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ x, |f x| ≤ b) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable b (.of_forall hb)

private theorem square_clip_jensen {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {r : α → ℝ} (hr : Measurable r) {d : ℝ}
    (hd : ∀ x, |r x| ≤ d) {b : ℝ} (hb : 0 ≤ b) (c v : ℝ) :
    ((∫ x, clip b (r x - c) ∂ μ) - clip b (v - c))^2 ≤ ∫ x, (r x - v)^2 ∂ μ := by
  let A := fun x => clip b (r x - c)
  let B := clip b (v - c)
  have ha : Measurable A := (clip_lipschitz b).continuous.measurable.comp (hr.sub measurable_const)
  have hai : Integrable A μ := (memLp_of_abs_bound ha (fun _ => abs_clip_le hb _)).integrable one_le_two
  have hA : MemLp (fun x => A x - B) 2 μ :=
    memLp_of_abs_bound (ha.sub measurable_const)
      (fun _ => (abs_sub _ _).trans (add_le_add (abs_clip_le hb _) (abs_clip_le hb _)))
  have hR : MemLp (fun x => r x - v) 2 μ :=
    memLp_of_abs_bound (hr.sub measurable_const) (fun x => (abs_sub _ _).trans
      (add_le_add (hd x) le_rfl))
  change ((∫ x, A x ∂ μ) - B)^2 ≤ _
  have he : (∫ x, A x - B ∂ μ) = (∫ x, A x ∂ μ) - B := by
    rw [integral_sub hai (integrable_const B)]
    simp
  rw [← he]
  refine (probability_square_integral_le hA).trans
    (integral_mono hA.integrable_sq hR.integrable_sq fun x => ?_)
  have h := clip_sub_clip_le b (r x - c) (v - c)
  rw [show r x - c - (v - c) = r x - v by ring] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem thermal_kernel_integrable (D : Trial) (q : Level) :
    let κ := cavityVectorEndpointFreshKernel (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D) q
    Integrable (fun z => ∫ p : Configuration D.N × Configuration D.N,
      (overlap D.N p.1 p.2 - selfOverlap D q z)^2 ∂ (κ z).prod (κ z)) (physicalLaw D) := by
  intro κ
  let r := fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2
  let R := fun u : Sample D × (Configuration D.N × Configuration D.N) =>
    (r u.2 - selfOverlap D q u.1)^2
  have hS : Measurable (selfOverlap D q) :=
    measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hR : Measurable R :=
    (((measurable_of_finite r).comp measurable_snd).sub (hS.comp measurable_fst)).pow_const 2
  have hRI : Integrable R (physicalLaw D ⊗ₘ (κ ×ₖ κ)) := by
    refine (integrable_const (4 : ℝ)).mono' hR.aestronglyMeasurable (.of_forall fun u => ?_)
    change ‖(r u.2 - selfOverlap D q u.1)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ho := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize u.2.1 u.2.2)
    have hs := selfOverlap_mem D q u.1
    dsimp only [r]
    nlinarith [hs.1, hs.2, ho.1, ho.2]
  simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply, Kernel.prod_apply, R, r] using
    hRI.integral_compProd

private theorem pairClip_pointwise_thermal (D : Trial) (q : Level) (z : Sample D) :
    let κ := cavityVectorEndpointFreshKernel (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D) q
    (pairClip D q z - clip (endpointWidth D.N) (centeredSelf D q z))^2 ≤
      ∫ p : Configuration D.N × Configuration D.N,
        (overlap D.N p.1 p.2 - selfOverlap D q z)^2 ∂ (κ z).prod (κ z) := by
  intro κ
  rw [kernel_square_clip_le]
  have hb : 0 ≤ endpointWidth D.N := by unfold endpointWidth; positivity
  exact square_clip_jensen (μ := (κ z).prod (κ z))
    (measurable_of_finite (fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2))
    (fun p => abs_vectorOverlap_le_one D.positiveSize p.1 p.2) hb
    (expectedSelfOverlap D q) (selfOverlap D q z)

private theorem bounded_product_integrable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {ν : Measure α} {μ : Measure Ω} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {A : α × Ω → ℝ} (hA : Measurable A) {b : ℝ} (hb : ∀ u, |A u| ≤ b)
    {f : α → ℝ} (hf : Integrable f ν) (hm : Measurable f) :
    Integrable (fun u => f u.1 * A u) (ν.prod μ) := by
  have hi : Integrable (fun u : α × Ω => b * |f u.1|) (ν.prod μ) :=
    ((hf.abs.const_mul b).comp_fst μ)
  apply hi.mono' ((hm.comp measurable_fst).mul hA).aestronglyMeasurable
  exact .of_forall fun u => by
    change |f u.1 * A u| ≤ b * |f u.1|
    rw [abs_mul, mul_comm b]
    exact mul_le_mul_of_nonneg_left (hb u) (abs_nonneg _)

private theorem bounded_weighted_memLp {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {ν : Measure α} {μ : Measure Ω} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {A : α × Ω → ℝ} (hA : Measurable A) {b : ℝ} (hb : ∀ u, |A u| ≤ b)
    {f : α → ℝ} (hf : Integrable f ν) (hm : Measurable f) :
    MemLp (fun z => ∫ q, f q * A (q, z) ∂ ν) 2 μ := by
  apply memLp_of_abs_bound
    (((hm.comp measurable_fst).mul hA).stronglyMeasurable.integral_prod_left).measurable
    (b := b * ∫ q, |f q| ∂ ν)
  intro z
  have h := norm_integral_le_of_norm_le (f := fun q => f q * A (q, z))
    (hf.abs.const_mul b) (.of_forall fun q => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm b]
      exact mul_le_mul_of_nonneg_left (hb (q, z)) (abs_nonneg _))
  simpa only [Real.norm_eq_abs, integral_const_mul] using h

private theorem weight_square_error {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {ν : Measure α} {μ : Measure Ω} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {A : α × Ω → ℝ} (hA : Measurable A) {b : ℝ} (hb : ∀ u, |A u| ≤ b)
    {f : α → ℝ} (hf : MemLp f 2 ν) (hm : Measurable f) :
    (∫ z, (∫ q, f q * A (q, z) ∂ ν)^2 ∂ μ) ≤
      (∫ q, (f q)^2 ∂ ν) * ∫ q, ∫ z, (A (q, z))^2 ∂ μ ∂ ν := by
  have hA2 : Integrable (fun u => (A u)^2) (ν.prod μ) :=
    (memLp_of_abs_bound hA hb).integrable_sq
  rw [integral_integral_swap hA2, ← integral_const_mul]
  apply integral_mono (bounded_weighted_memLp hA hb (hf.integrable one_le_two) hm).integrable_sq
    (hA2.integral_prod_right.const_mul _)
  intro z
  exact square_integral_mul_le hf (memLp_of_abs_bound
    (hA.comp (measurable_id.prodMk measurable_const)) (fun q => hb (q, z)))

private theorem weighted_center_identity {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {ν : Measure α} {μ : Measure Ω} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {A : α × Ω → ℝ} (hA : Measurable A) {b : ℝ} (hb : ∀ u, |A u| ≤ b)
    {f : α → ℝ} (hf : Integrable f ν) (hm : Measurable f) (z : Ω) :
    (∫ q, f q * (A (q, z) - ∫ w, A (q, w) ∂ μ) ∂ ν) =
      (∫ q, f q * A (q, z) ∂ ν) - ∫ w, ∫ q, f q * A (q, w) ∂ ν ∂ μ := by
  have hAI : Integrable (fun q => f q * A (q, z)) ν := by
    apply (hf.abs.const_mul b).mono'
      (hm.mul (hA.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    exact .of_forall fun q => by
      change |f q * A (q, z)| ≤ b * |f q|
      rw [abs_mul, mul_comm b]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  have hi := bounded_product_integrable hA hb hf hm (μ := μ)
  have hj := hi.integral_prod_left
  simp_rw [integral_const_mul] at hj
  simp_rw [mul_sub]
  rw [integral_sub hAI hj, ← integral_integral_swap hi]
  simp_rw [integral_const_mul]

private theorem variance_le_two_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    variance X μ ≤ 2 * variance Y μ + 2 * ∫ z, (X z - Y z)^2 ∂ μ := by
  have he := hx.sub hy
  have h := variance_le_expectation_sq (μ := μ) he.aestronglyMeasurable
  rw [variance_eq_integral hx.aemeasurable, variance_eq_integral hy.aemeasurable]
  rw [variance_eq_integral he.aemeasurable] at h
  have hXi := hx.integrable one_le_two
  have hYi := hy.integrable one_le_two
  have h1 : Integrable (fun z => (X z - ∫ w, X w ∂ μ)^2) μ :=
    (hx.sub (memLp_const _)).integrable_sq
  have h2 : Integrable (fun z => (Y z - ∫ w, Y w ∂ μ)^2) μ :=
    (hy.sub (memLp_const _)).integrable_sq
  have h3 : Integrable (fun z => ((X - Y) z - ∫ w, (X - Y) w ∂ μ)^2) μ :=
    (he.sub (memLp_const _)).integrable_sq
  have h4 := integral_mono h1 ((h2.const_mul 2).add (h3.const_mul 2)) (fun z => by
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show (∫ w, X w - Y w ∂ μ) = _ from integral_sub hXi hYi]
    nlinarith [sq_nonneg ((Y z - ∫ w, Y w ∂ μ) -
      (X z - Y z - ((∫ w, X w ∂ μ) - ∫ w, Y w ∂ μ)))])
  simp only [Pi.add_apply] at h4
  rw [integral_add (h2.const_mul 2) (h3.const_mul 2), integral_const_mul,
    integral_const_mul] at h4
  have he2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  exact h4.trans (add_le_add le_rfl he2)

private theorem anchored_lipschitz_abs {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ)
    (h0 : φ 0 = 0) (x : ℝ) : |φ x| ≤ |x| := by
  simpa [Real.dist_eq, h0] using hφ.dist_le_mul x 0

private theorem signed_density_parts {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hm : Measurable f) (hi : Integrable f μ) :
    let Λ : SignedMeasure α := μ.withDensityᵥ f
    Λ.toJordanDecomposition.posPart = μ.withDensity (fun q => ENNReal.ofReal (f q)) ∧
    Λ.toJordanDecomposition.negPart = μ.withDensity (fun q => ENNReal.ofReal (-f q)) ∧
    Λ.totalVariation = μ.withDensity (fun q => ENNReal.ofReal |f q|) := by
  intro Λ
  have hJ := SignedMeasure.toJordanDecomposition_eq_of_eq_add_withDensity
    (s := Λ) (t := (0 : SignedMeasure α)) hm hi
    VectorMeasure.MutuallySingular.zero_left (zero_add Λ).symm
  have hpos : Λ.toJordanDecomposition.posPart = μ.withDensity (fun q => ENNReal.ofReal (f q)) := by
    rw [hJ]
    simp only [SignedMeasure.toJordanDecomposition_zero, JordanDecomposition.zero_posPart, zero_add]
  have hneg : Λ.toJordanDecomposition.negPart = μ.withDensity (fun q => ENNReal.ofReal (-f q)) := by
    rw [hJ]
    simp only [SignedMeasure.toJordanDecomposition_zero, JordanDecomposition.zero_negPart, zero_add]
  refine ⟨hpos, hneg, ?_⟩
  unfold SignedMeasure.totalVariation
  rw [hpos, hneg, ← withDensity_add_left hm.ennreal_ofReal]
  congr 1
  funext q
  rcases le_total 0 (f q) with h | h
  · simp [abs_of_nonneg h, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h)]
  · simp [abs_of_nonpos h, ENNReal.ofReal_eq_zero.mpr h]

private theorem planted_gradient_variance (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (ht : SectionFive D K tag) (hp : PinnedGradientEnergyUnaryGradientPriceStatement)
    {f : Level → ℝ} (hm : Measurable f) (hf : MemLp f 2 (freeMeasure D))
    {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (h0 : φ 0 = 0) :
    variance (fun z => ∫ q, f q * φ (plantedPinArgument D q z) ∂ freeMeasure D) (physicalLaw D) ≤
      (16 / clockMass D.N D.β D.ρ) * ∫ q, (f q)^2 / cdf D q ∂ freeMeasure D := by
  let μ := freeMeasure D
  let P := physicalLaw D
  let Λ : SignedMeasure Level := μ.withDensityᵥ f
  let Φ : Level × (ℝ × ℝ) → ℝ := fun p => φ p.2.1
  let A (q : Level) (z : Sample D) := φ (plantedPinArgument D q z)
  have hA : Measurable (Function.uncurry A) :=
    hφ.continuous.measurable.comp (plantedPinArgument_measurable D)
  have hAb (u : Level × Sample D) : |A u.1 u.2| ≤ 4 :=
    (anchored_lipschitz_abs hφ h0 _).trans (plantedPinArgument_abs_le D _ _)
  have hfi := hf.integrable one_le_two
  obtain ⟨hpos, hneg, hTV⟩ := signed_density_parts hm hfi
  change Λ.toJordanDecomposition.posPart = _ at hpos
  change Λ.toJordanDecomposition.negPart = _ at hneg
  change Λ.totalVariation = _ at hTV
  have habs : Λ.totalVariation ≪ μ := by
    rw [hTV]
    exact withDensity_absolutelyContinuous _ _
  have hRN : (fun q => (Λ.totalVariation.rnDeriv μ q).toReal) =ᵐ[μ] fun q => |f q| := by
    rw [hTV]
    filter_upwards [Measure.rnDeriv_withDensity μ hm.abs.ennreal_ofReal] with q hq
    rw [hq, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hΦ : AnchoredPinTest Λ.totalVariation 1 Φ := by
    refine ⟨fun _ _ => hφ, fun _ x => (LipschitzWith.const (α := ℝ) (φ x)).weaken (by simp), ?_⟩
    intro x y
    change AEMeasurable (fun _ : Level => φ (x : ℝ) - φ 0) Λ.totalVariation
    exact measurable_const.aemeasurable
  have hslot : ∀ (slot : Level → Level), slot ∈ [(id : Level → Level)] →
      Measurable slot ∧ Λ.totalVariation.map slot ≪ μ := by
    intro slot hs
    simp only [List.mem_singleton] at hs
    subst slot
    exact ⟨measurable_id, by simpa only [Measure.map_id] using habs⟩
  have hL : MemLp (fun q => (Λ.totalVariation.rnDeriv μ q).toReal) 2 μ :=
    (memLp_congr_ae hRN.symm).mp hf.abs
  have hh := hp D ht.2.1 (sectionFive_time_pos ht) Λ 1 Φ hΦ hslot
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Measure.map_id] at hh
  obtain ⟨Φ₀, hmΦ₀, _, _, heΦ, hsq, hbound⟩ := hh hL
  simp only [List.head?_cons, List.drop_succ_cons, List.drop_zero, List.head?_nil,
    Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, id_eq] at hsq
  have hΦeq : ∀ᵐ q ∂ Λ.totalVariation, ∀ x y : ℝ, Φ₀ (q, (x, y)) = φ x := by
    filter_upwards [heΦ] with q hq x y
    simpa only [Φ, h0, sub_zero] using hq x y
  have hF (z : Sample D) :
      signedIntegral Λ (fun q => Φ₀ (q, (plantedPinArgument D q z, 0)) -
        ∫ w, Φ₀ (q, (plantedPinArgument D q w, 0)) ∂ P) =
        ∫ q, f q * (A q z - ∫ w, A q w ∂ P) ∂ μ := by
    let B := fun q => A q z - ∫ w, A q w ∂ P
    have hEq : (fun q => Φ₀ (q, (plantedPinArgument D q z, 0)) -
        ∫ w, Φ₀ (q, (plantedPinArgument D q w, 0)) ∂ P) =ᵐ[Λ.totalVariation] B := by
      filter_upwards [hΦeq] with q hq
      simp only [hq, B, A]
    have hpos_le : Λ.toJordanDecomposition.posPart ≤ Λ.totalVariation := by
      unfold SignedMeasure.totalVariation
      exact Measure.le_add_right le_rfl
    have hneg_le : Λ.toJordanDecomposition.negPart ≤ Λ.totalVariation := by
      unfold SignedMeasure.totalVariation
      exact Measure.le_add_left le_rfl
    have hNeg : Measurable (fun q : Level => ENNReal.ofReal (-f q)) := hm.neg.ennreal_ofReal
    unfold signedIntegral
    rw [integral_congr_ae (ae_mono hpos_le hEq), integral_congr_ae (ae_mono hneg_le hEq),
      hpos, hneg, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hNeg
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hBm : Measurable B :=
      (hA.comp (measurable_id.prodMk measurable_const)).sub hA.stronglyMeasurable.integral_prod_right.measurable
    have hBb (q : Level) : |B q| ≤ 8 := by
      have hIn : |∫ w, A q w ∂ P| ≤ 4 := by
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
          norm_integral_le_of_norm_le_const (μ := P) (f := A q) (.of_forall fun w => hAb (q, w))
      exact (abs_sub _ _).trans (by linarith [hAb (q,z)])
    have hI (g : Level → ℝ) (hg : Measurable g) (hg' : ∀ q, |g q| ≤ |f q|) :
        Integrable (fun q => g q * B q) μ :=
      (hfi.abs.const_mul 8).mono' (hg.mul hBm).aestronglyMeasurable (.of_forall fun q => by
        change |g q * B q| ≤ 8 * |f q|
        rw [abs_mul, mul_comm 8]
        exact mul_le_mul (hg' _) (hBb _) (abs_nonneg _) (abs_nonneg _))
    have hl : ∀ (g : Level → ℝ), Measurable g → (∀ q, |g q| ≤ |f q|) →
        Integrable (fun q => g q • B q) μ := by
      simpa only [smul_eq_mul] using hI
    rw [← integral_sub (hl _ hm.ennreal_ofReal.ennreal_toReal (fun q => by
      rw [ENNReal.toReal_ofReal', abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)))
      (hl _ hNeg.ennreal_toReal (fun q => by
        rw [ENNReal.toReal_ofReal', abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _)))]
    apply integral_congr_ae
    refine .of_forall fun q => ?_
    simp only [smul_eq_mul, ENNReal.toReal_ofReal']
    rw [← sub_mul, max_zero_sub_eq_self]
  have hCast (z : Sample D) :
      signedIntegral Λ (fun q => Φ₀ (q, (plantedPinArgument D q z, 0)) -
        ∫ w, Φ₀ (q, (plantedPinArgument D q w, 0)) ∂ P) =
      (∫ q, f q * A q z ∂ μ) - ∫ w, ∫ q, f q * A q w ∂ μ ∂ P :=
    (hF z).trans (weighted_center_identity hA hAb hfi hm z)
  change (∫ z, (signedIntegral Λ (fun q => Φ₀ (q, (plantedPinArgument D q z, 0)) -
    ∫ w, Φ₀ (q, (plantedPinArgument D q w, 0)) ∂ P))^2 ∂ P) ≤ _ at hsq
  simp_rw [hCast] at hsq
  have hY := bounded_weighted_memLp hA hAb hfi hm (μ := P)
  change variance (fun z : Sample D => ∫ q, f q * Function.uncurry A (q, z) ∂ μ) P ≤ _
  rw [variance_eq_integral hY.aemeasurable]
  apply hsq.trans
  have hb := hbound K tag ht
  have hcoef : (∫ q, ((Λ.totalVariation.rnDeriv μ q).toReal)^2 / cdf D q ∂ μ) =
      ∫ q, (f q)^2 / cdf D q ∂ μ := by
    apply integral_congr_ae
    filter_upwards [hRN] with q hq
    rw [hq, sq_abs]
  calc
    _ ≤ (16 / clockMass D.N D.β D.ρ) *
        ∫ q, ((Λ.totalVariation.rnDeriv μ q).toReal)^2 / cdf D q ∂ μ := by
      simpa only [NNReal.coe_one, one_pow, mul_one] using hb
    _ = _ := congrArg (fun t : ℝ => (16 / clockMass D.N D.β D.ρ) * t) hcoef

private theorem freeRanks_finite (s : ℝ) : IsFiniteMeasure (freeRanks s) := by
  unfold freeRanks
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private def rankAbove (Q : ℝ → Level) (x w : ℝ) : ℝ :=
  {w | x < (Q w : ℝ)}.indicator (fun _ => 1) w

private theorem rankAbove_joint {Q : ℝ → Level} (hQ : Measurable Q) :
    Measurable (fun wx : ℝ × ℝ => rankAbove Q wx.2 wx.1) := by
  change Measurable ({wx : ℝ × ℝ | wx.2 < (Q wx.1 : ℝ)}.indicator fun _ => (1 : ℝ))
  exact measurable_const.indicator (measurableSet_lt measurable_snd
    (measurable_subtype_coe.comp (hQ.comp measurable_fst)))

private theorem rankAbove_range (Q : ℝ → Level) (x w : ℝ) : rankAbove Q x w ∈ Icc (0 : ℝ) 1 := by
  by_cases h : x < (Q w : ℝ) <;> simp [rankAbove, h]

private theorem rankAbove_cross (s : ℝ) {Q : ℝ → Level} (hQ : Measurable Q) {C : ℝ → ℝ}
    (hC : Measurable C) (hCb : ∀ w, |C w| ≤ 1) :
    (∫ w, C w * (Q w : ℝ) ∂ freeRanks s) =
      ∫ x in Icc (0 : ℝ) 1, ∫ w, C w * rankAbove Q x w ∂ freeRanks s := by
  let _ := freeRanks_finite s
  let T := volume.restrict (Icc (0 : ℝ) 1)
  have hI : Integrable (fun wx : ℝ × ℝ => C wx.1 * rankAbove Q wx.2 wx.1) ((freeRanks s).prod T) :=
    (integrable_const (1 : ℝ)).mono' ((hC.comp measurable_fst).mul
      (rankAbove_joint hQ)).aestronglyMeasurable
      (.of_forall fun wx => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rankAbove_range Q wx.2 wx.1).1]
        simpa only [mul_one] using mul_le_mul (hCb _) (rankAbove_range Q wx.2 wx.1).2
          (rankAbove_range Q wx.2 wx.1).1 zero_le_one)
  rw [← integral_integral_swap hI]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  change C w * (Q w : ℝ) = ∫ x, C w * rankAbove Q x w ∂ T
  rw [integral_const_mul]
  congr 1
  change (Q w : ℝ) = ∫ x, (Iio (Q w : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) x ∂ T
  rw [integral_indicator_const (1 : ℝ) measurableSet_Iio, smul_eq_mul, mul_one]
  simp only [T, Measure.real, Measure.restrict_apply measurableSet_Iio]
  have he : Iio (Q w : ℝ) ∩ Icc 0 1 = Ico 0 (Q w : ℝ) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans (Q w).property.2⟩⟩
  rw [he, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (Q w).property.1]

private theorem integral_sub_scaled {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (a b : ℝ) :
    (∫ w, f w - a * g w - b * h w ∂ μ) =
      (∫ w, f w ∂ μ) - a * (∫ w, g w ∂ μ) - b * (∫ w, h w ∂ μ) := by
  have hfg : Integrable (fun w => f w - a * g w) μ := hf.sub (hg.const_mul _)
  rw [integral_sub hfg (hh.const_mul _), integral_sub hf (hg.const_mul _),
    integral_const_mul, integral_const_mul]

private theorem rank_mixed_cost (s : ℝ) {Q X Y : ℝ → Level} {C : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hQ : Measurable Q) (hX : Measurable X) (hY : Measurable Y)
    (hC : Measurable C) (hCb : ∀ w, |C w| ≤ 1) (hCn : ∀ w, 0 ≤ C w)
    (hQm : Monotone Q) (hCm : MonotoneOn C (Ioo 0 (1-s)))
    (hLaw : (freeRanks s).map Q =
      ENNReal.ofReal (1 - t) • (freeRanks s).map X + ENNReal.ofReal t • (freeRanks s).map Y) :
    (∫ w, ((Q w : ℝ) - C w)^2 ∂ freeRanks s) ≤
      (1 - t) * (∫ w, ((X w : ℝ) - C w)^2 ∂ freeRanks s) +
        t * (∫ w, ((Y w : ℝ) - C w)^2 ∂ freeRanks s) := by
  let R := freeRanks s
  let _ : IsFiniteMeasure R := freeRanks_finite s
  have mixIntegral {F : Level → ℝ} (hF : Measurable F)
      (hFi : ∀ (Z : ℝ → Level), Measurable Z → Integrable F (R.map Z)) :
      (∫ w, F (Q w) ∂ R) = (1 - t) * (∫ w, F (X w) ∂ R) + t * (∫ w, F (Y w) ∂ R) := by
    rw [← integral_map hQ.aemeasurable hF.aestronglyMeasurable, hLaw,
      integral_add_measure ((hFi X hX).smul_measure ENNReal.ofReal_ne_top)
        ((hFi Y hY).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),
      ENNReal.toReal_ofReal ht.1, smul_eq_mul, smul_eq_mul,
      integral_map hX.aemeasurable hF.aestronglyMeasurable,
      integral_map hY.aemeasurable hF.aestronglyMeasurable]
  have hCross (x : ℝ) :
      (1 - t) * (∫ w, C w * rankAbove X x w ∂ R) +
        t * (∫ w, C w * rankAbove Y x w ∂ R) ≤
          ∫ w, C w * rankAbove Q x w ∂ R := by
    let low := {w ∈ Ioo (0 : ℝ) (1-s) | (Q w : ℝ) ≤ x}
    let c := sSup (C '' low)
    let δ := fun w => rankAbove Q x w - (1 - t) * rankAbove X x w - t * rankAbove Y x w
    have hδ : Measurable δ := by
      have a {Z : ℝ → Level} (hZ : Measurable Z) : Measurable (rankAbove Z x) :=
        (rankAbove_joint hZ).comp (measurable_id.prodMk measurable_const)
      exact ((a hQ).sub ((a hX).const_mul _)).sub ((a hY).const_mul _)
    have hmδ : ∫ w, δ w ∂ R = 0 := by
      let F : Level → ℝ := ({q | x < (q : ℝ)} : Set Level).indicator (fun _ => 1)
      have hF : Measurable F :=
        measurable_const.indicator (measurableSet_lt measurable_const measurable_subtype_coe)
      have hFb (q : Level) : |F q| ≤ 1 := by
        by_cases h : x < (q : ℝ) <;> simp [F, h]
      have hInst (Z : ℝ → Level) (hZ : Measurable Z) : Integrable (fun w => F (Z w)) R :=
        (memLp_of_abs_bound (hF.comp hZ) (fun w => hFb (Z w))).integrable one_le_two
      change ∫ w, F (Q w) - (1 - t) * F (X w) - t * F (Y w) ∂ R = 0
      rw [integral_sub_scaled (hInst Q hQ) (hInst X hX) (hInst Y hY), mixIntegral hF (fun Z hZ => (memLp_of_abs_bound hF hFb :
          MemLp F 2 (R.map Z)).integrable one_le_two)]
      ring
    have hδb (w : ℝ) : |δ w| ≤ 2 := by
      have hx := rankAbove_range X x w
      have hy := rankAbove_range Y x w
      have hq := rankAbove_range Q x w
      exact abs_le.mpr ⟨by dsimp [δ]; nlinarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left hy.2 ht.1, hq.1],
        by dsimp [δ]; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hx.1, mul_nonneg ht.1 hy.1, hq.2]⟩
    have hδI : Integrable δ R := (memLp_of_abs_bound hδ hδb).integrable one_le_two
    have hCδ : Integrable (fun w => C w * δ w) R :=
      (memLp_of_abs_bound (hC.mul hδ) (b := 2) (fun w => by
        change |C w * δ w| ≤ 2
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul (hCb w) (hδb w) (abs_nonneg (δ w)) zero_le_one)).integrable one_le_two
    have hn : 0 ≤ ∫ w, (C w - c) * δ w ∂ R := by
      apply integral_nonneg_of_ae
      have hR : ∀ᵐ w ∂ R, w ∈ Ioo (0 : ℝ) (1-s) := ae_restrict_mem measurableSet_Ioo
      filter_upwards [hR] with w hw
      by_cases hp : x < (Q w : ℝ)
      · have hc : c ≤ C w := by
          rcases (C '' low).eq_empty_or_nonempty with he | he
          · simp only [c, he, Real.sSup_empty]
            exact hCn w
          · apply csSup_le he
            rintro _ ⟨z, hz, rfl⟩
            have hz' : z ≤ w := by
              apply le_of_not_gt
              intro hl
              have h' : (Q w : ℝ) ≤ (Q z : ℝ) := hQm hl.le
              exact hp.not_ge (h'.trans hz.2)
            exact hCm hz.1 hw hz'
        have hdx : rankAbove Q x w = 1 := by simp [rankAbove, hp]
        apply mul_nonneg (sub_nonneg.mpr hc)
        have hwtX := mul_le_mul_of_nonneg_left (rankAbove_range X x w).2 (sub_nonneg.mpr ht.2)
        have hwtY := mul_le_mul_of_nonneg_left (rankAbove_range Y x w).2 ht.1
        dsimp [δ]
        linarith
      · have hB : BddAbove (C '' low) := ⟨1, by
          rintro _ ⟨y, _, rfl⟩
          exact (le_abs_self _).trans (hCb y)⟩
        have hc : C w ≤ c := le_csSup hB ⟨w, ⟨hw, le_of_not_gt hp⟩, rfl⟩
        have hdx : rankAbove Q x w = 0 := by simp [rankAbove, hp]
        apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc)
        dsimp [δ]
        linarith [mul_nonneg (sub_nonneg.mpr ht.2) (rankAbove_range X x w).1,
          mul_nonneg ht.1 (rankAbove_range Y x w).1]
    simp_rw [sub_mul] at hn
    rw [integral_sub hCδ (hδI.const_mul _), integral_const_mul, hmδ, mul_zero, sub_zero] at hn
    have hi (Z : ℝ → Level) (hZ : Measurable Z) :
        Integrable (fun w => C w * rankAbove Z x w) R := by
      refine (memLp_of_abs_bound (hC.mul ((rankAbove_joint hZ).comp
        (measurable_id.prodMk measurable_const))) (b := 1) ?_).integrable one_le_two
      intro w
      change |C w * rankAbove Z x w| ≤ 1
      rw [abs_mul, abs_of_nonneg (rankAbove_range Z x w).1]
      simpa only [mul_one] using
        mul_le_mul (hCb w) (rankAbove_range Z x w).2 (rankAbove_range Z x w).1 zero_le_one
    have hfactor (w : ℝ) : C w * δ w =
        C w * rankAbove Q x w - (1-t) * (C w * rankAbove X x w) -
          t * (C w * rankAbove Y x w) := by dsimp [δ]; ring
    simp_rw [hfactor] at hn
    rw [integral_sub_scaled (hi Q hQ) (hi X hX) (hi Y hY)] at hn
    linarith
  have hcross' :
      (1 - t) * (∫ w, C w * (X w : ℝ) ∂ R) +
        t * (∫ w, C w * (Y w : ℝ) ∂ R) ≤ ∫ w, C w * (Q w : ℝ) ∂ R := by
    rw [rankAbove_cross s hX hC hCb, rankAbove_cross s hY hC hCb, rankAbove_cross s hQ hC hCb]
    let T := volume.restrict (Icc (0 : ℝ) 1)
    have hi {Z : ℝ → Level} (hz : Measurable Z) :
        Integrable (fun x => ∫ w, C w * rankAbove Z x w ∂ R) T := by
      apply (integrable_const (R.real univ)).mono'
        (((hC.comp measurable_fst).mul (rankAbove_joint hz)).stronglyMeasurable.integral_prod_left).aestronglyMeasurable
      refine .of_forall fun x => ?_
      have hb := norm_integral_le_of_norm_le (f := fun w => C w * rankAbove Z x w)
        (integrable_const (1 : ℝ) : Integrable _ R) (.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rankAbove_range Z x w).1]
          simpa only [mul_one] using
            mul_le_mul (hCb w) (rankAbove_range Z x w).2 (rankAbove_range Z x w).1 zero_le_one)
      simpa using hb
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi hX).const_mul _)
      ((hi hY).const_mul _)]
    exact integral_mono (((hi hX).const_mul _).add ((hi hY).const_mul _)) (hi hQ) hCross
  have hmSq {Z : ℝ → Level} (hZ : Measurable Z) : Integrable (fun w => (Z w : ℝ)^2) R :=
    (memLp_of_abs_bound ((measurable_subtype_coe.comp hZ).pow_const 2) (b := 1) fun w => by
      change |(Z w : ℝ)^2| ≤ 1
      rw [abs_of_nonneg (sq_nonneg _), ← one_pow 2]
      exact (sq_le_sq₀ (Z w).property.1 zero_le_one).mpr (Z w).property.2).integrable one_le_two
  have hCSq : Integrable (fun w => (C w)^2) R := (memLp_of_abs_bound hC hCb).integrable_sq
  have hCP {Z : ℝ → Level} (hZ : Measurable Z) : Integrable (fun w => C w * (Z w : ℝ)) R :=
    (memLp_of_abs_bound (hC.mul (measurable_subtype_coe.comp hZ)) (b := 1) (fun w => by
      change |C w * (Z w : ℝ)| ≤ 1
      rw [abs_mul, abs_of_nonneg (Z w).property.1]
      simpa only [mul_one] using
        mul_le_mul (hCb w) (Z w).property.2 (Z w).property.1 zero_le_one)).integrable one_le_two
  have hCost {Z : ℝ → Level} (hZ : Measurable Z) :
      (∫ w, ((Z w : ℝ) - C w)^2 ∂ R) =
        (∫ w, (Z w : ℝ)^2 ∂ R) - 2 * (∫ w, C w * (Z w : ℝ) ∂ R) +
          ∫ w, (C w)^2 ∂ R := by
    simp_rw [show ∀ a b : ℝ, (a - b)^2 = a^2 - 2 * (b*a) + b^2 from fun a b => by ring]
    have hsub : Integrable (fun w => (Z w : ℝ)^2 - 2 * (C w * (Z w : ℝ))) R :=
      (hmSq hZ).sub ((hCP hZ).const_mul _)
    rw [integral_add hsub hCSq, integral_sub (hmSq hZ) ((hCP hZ).const_mul _), integral_const_mul]
  have hSq := mixIntegral (F := fun q => (q : ℝ)^2) (measurable_subtype_coe.pow_const 2)
    (fun Z _ => (memLp_of_abs_bound (measurable_subtype_coe.pow_const 2) (b := 1)
      (fun q => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [q.property.1, q.property.2]) :
      MemLp _ 2 (R.map Z)).integrable one_le_two)
  change (∫ w, ((Q w : ℝ) - C w)^2 ∂ R) ≤
    (1 - t) * (∫ w, ((X w : ℝ) - C w)^2 ∂ R) + t * (∫ w, ((Y w : ℝ) - C w)^2 ∂ R)
  rw [hCost hQ, hCost hX, hCost hY, hSq]
  linarith

private theorem penalized_rank_variation (D : Trial) {C : ℝ → ℝ} (hP : Penalized D C)
    (hCb : ∀ w, |C w| ≤ 1) (hCn : ∀ w, 0 ≤ C w) {Y : ℝ → Level} (hY : Measurable Y) :
    let G := fun q : Level => vectorOverlapDeficit (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
    0 ≤ (∫ w, G (Y w) ∂ freeRanks D.s) - (∫ w, G (freeQuantile D w) ∂ freeRanks D.s) +
      ((∫ w, ((Y w : ℝ) - C w)^2 ∂ freeRanks D.s) -
        ∫ w, ((freeQuantile D w : ℝ) - C w)^2 ∂ freeRanks D.s) / 2 := by
  intro G
  let R := freeRanks D.s
  let _ : IsFiniteMeasure R := freeRanks_finite D.s
  let Q := freeQuantile D
  let η := R.map Y
  have hR : R univ = ENNReal.ofReal (1 - D.s) := by simp [R, freeRanks, Real.volume_Ioo]
  have hη : η univ = ENNReal.ofReal (1 - D.s) := by
    rw [Measure.map_apply hY MeasurableSet.univ, preimage_univ, hR]
  let hs := trial_floor_mem D
  let μ := D.profile.val
  let ν := profileOfFreeMeasure D.s η hs hη
  let F := fun θ => fieldFunctional D.N D.β D.ρ D.s (Paper.parisiMix μ ν θ)
  let pX := ∫ w, ((Q w : ℝ) - C w)^2 ∂ R
  let pY := ∫ w, ((Y w : ℝ) - C w)^2 ∂ R
  let c := fieldSpeed D.β D.ρ
  have hc : 0 < c := mul_pos (sq_pos_of_pos D.positiveBeta) hP.1
  have hG : Continuous G := (continuous_vectorOverlapDeficit (n := D.N)
    μ D.β (oldTime D) D.s (oldTimeBound D)).comp continuous_subtype_val
  have hQ : Measurable Q := parisiFreeQuantile_measurable μ D.s
  have hμ : R.map Q = parisiFreeMeasure μ D.s :=
    parisiFreeQuantile_printed_open_map μ D.s
  have hν : parisiFreeMeasure ν D.s = η := profileOfFreeMeasure_free D.s η hs hη
  have hfloorν : ν ∈ scalarFloor D.s := profileOfFreeMeasure_mem_floor D.s η hs hη
  have hco (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      ∃ profile : Profile D.s, profile.val = Paper.parisiMix μ ν θ ∧
        parisiFreeMeasure profile.val D.s =
          ENNReal.ofReal (1-θ) • R.map Q + ENNReal.ofReal θ • R.map Y := by
    let κ := ENNReal.ofReal (1-θ) • R.map Q + ENNReal.ofReal θ • R.map Y
    have hadd : ENNReal.ofReal (1-θ) + ENNReal.ofReal θ = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hθ.2) hθ.1]
      simp
    have hκ : κ univ = ENNReal.ofReal (1-D.s) := by
      simp only [κ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply hQ MeasurableSet.univ, Measure.map_apply hY MeasurableSet.univ,
        preimage_univ, hR, ← add_mul, hadd, one_mul]
    refine ⟨⟨profileOfFreeMeasure D.s κ hs hκ, profileOfFreeMeasure_mem_floor D.s κ hs hκ⟩,
      ?_, profileOfFreeMeasure_free D.s κ hs hκ⟩
    apply Subtype.ext
    change ((profileOfFreeMeasure D.s κ hs hκ : Paper.ParisiMeasure) : Measure Level) =
      (Paper.parisiMix μ ν θ : Measure Level)
    rw [profileOfFreeMeasure_coe, Paper.parisiMix_measure _ _ _ hθ,
      ← root_add_parisiFreeMeasure μ D.s hs D.profile.property]
    dsimp only [ν]
    rw [profileOfFreeMeasure_coe, smul_add, smul_add]
    dsimp only [κ, η]
    rw [hμ]
    calc
      _ = (ENNReal.ofReal (1-θ) + ENNReal.ofReal θ) •
          (ENNReal.ofReal D.s • Measure.dirac zeroOverlap) +
          (ENNReal.ofReal (1-θ) • parisiFreeMeasure μ D.s + ENNReal.ofReal θ • R.map Y) := by
        rw [hadd, one_smul]
      _ = _ := by rw [add_smul, add_add_add_comm]
  have hslope (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
      -(c / 4) * (pY - pX) ≤ slope F 0 θ := by
    obtain ⟨profile, hprofile, hprofile_free⟩ := hco θ ⟨hθ.1.le, hθ.2.le⟩
    have hp := rank_mixed_cost D.s ⟨hθ.1.le, hθ.2.le⟩
      (parisiFreeQuantile_measurable profile.val D.s) hQ hY hP.2.1.1 hCb hCn
      (parisiFreeQuantile_monotone profile.val D.s) hP.2.1.2.1
      ((parisiFreeQuantile_printed_open_map profile.val D.s).trans hprofile_free)
    have hmin := hP.2.2 profile
    change fieldFunctional D.N D.β D.ρ D.s μ + c / 4 * pX ≤
      fieldFunctional D.N D.β D.ρ D.s profile.val +
      c / 4 * (∫ w, ((parisiFreeQuantile profile.val D.s w : ℝ) - C w)^2 ∂ R) at hmin
    have hF0 : F 0 = fieldFunctional D.N D.β D.ρ D.s μ := by
      dsimp only [F]
      rw [Paper.parisiMix_zero]
    rw [← hF0, hprofile] at hmin
    change F 0 + c / 4 * pX ≤ F θ + _ at hmin
    rw [slope_def_field, sub_zero]
    apply (le_div_iff₀ hθ.1).mpr
    have hprod := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ c/4)
    rw [hprofile] at hprod
    change c / 4 * (∫ w, ((parisiFreeQuantile (Paper.parisiMix μ ν θ) D.s w : ℝ) - C w)^2 ∂ R)
      ≤ c/4 * ((1-θ) * pX + θ * pY) at hprod
    nlinarith only [hmin, hprod]
  have ht : oldTime D < 1 := by unfold oldTime; linarith [hP.1]
  have hD := hasDerivWithinAt_vectorMeasureFunctional_mix_deficit D.positiveSize μ ν D.β
    (oldTime D) D.s D.positiveBeta.ne' ht
  rw [integral_root_add_free ν D.s hs hfloorν G hG,
    integral_root_add_free μ D.s hs D.profile.property G hG, hν, ← hμ,
    integral_map hY.aemeasurable hG.aestronglyMeasurable,
    integral_map hQ.aemeasurable hG.aestronglyMeasurable] at hD
  have hDeriv : HasDerivWithinAt F
      (c / 2 * ((∫ w, G (Y w) ∂ R) - ∫ w, G (Q w) ∂ R)) (Icc 0 1) 0 := by
    convert hD using 1 <;> first | rfl | (simp only [c, fieldSpeed, oldTime]; ring)
  let S := Ioo (0 : ℝ) 1
  have hcl : (0 : ℝ) ∈ closure S := by
    dsimp [S]
    rw [closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
    exact ⟨le_rfl, zero_le_one⟩
  let _ : (𝓝[S] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (s := S)
    (show (0 : ℝ) ∉ S by simp [S])).mp (hDeriv.mono Ioo_subset_Icc_self)
  have hS : ∀ᶠ θ in 𝓝[S] (0 : ℝ), θ ∈ S := self_mem_nhdsWithin
  have hl := ge_of_tendsto hlim (hS.mono hslope)
  have hFinal : 0 ≤ c / 2 *
      ((∫ w, G (Y w) ∂ R) - (∫ w, G (Q w) ∂ R) + (pY - pX) / 2) := by
    linarith only [hl]
  exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < c / 2)).mp hFinal

private theorem penalized_rank_minimizes (D : Trial) {C : ℝ → ℝ} (hP : Penalized D C)
    (hCb : ∀ w, |C w| ≤ 1) (hCn : ∀ w, 0 ≤ C w) :
    let G := fun q : Level => vectorOverlapDeficit (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
    ∀ᵐ w ∂ freeRanks D.s, ∀ y : Level,
      G (freeQuantile D w) + ((freeQuantile D w : ℝ) - C w)^2 / 2 ≤
        G y + ((y : ℝ) - C w)^2 / 2 := by
  intro G
  classical
  let R := freeRanks D.s
  let _ : IsFiniteMeasure R := freeRanks_finite D.s
  let Q := freeQuantile D
  let Cost := fun w (q : Level) => G q + ((q : ℝ) - C w)^2 / 2
  have hG : Continuous G := (continuous_vectorOverlapDeficit (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).comp continuous_subtype_val
  have hQ : Measurable Q := parisiFreeQuantile_measurable D.profile.val D.s
  have hCost (Z : ℝ → Level) (hZ : Measurable Z) : Measurable (fun w => Cost w (Z w)) :=
    (hG.measurable.comp hZ).add (((measurable_subtype_coe.comp hZ).sub hP.2.1.1).pow_const 2 |>.div_const 2)
  have hSq {Z : ℝ → Level} (hZ : Measurable Z) :
      Integrable (fun w => ((Z w : ℝ) - C w)^2) R := by
    apply (memLp_of_abs_bound ((measurable_subtype_coe.comp hZ).sub hP.2.1.1) (b := 2) ?_).integrable_sq
    intro w
    change |(Z w : ℝ) - C w| ≤ 2
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (Z w).property.1]; linarith [(Z w).property.2, hCb w])
  have hGint {Z : ℝ → Level} (hZ : Measurable Z) :
      Integrable (fun w => G (Z w)) R := by
    have hI : Integrable G (R.map Z) := by
      simpa only [IntegrableOn, Measure.restrict_univ] using
        hG.continuousOn.integrableOn_compact (μ := R.map Z) isCompact_univ
    exact hI.comp_measurable hZ
  have hYI {Z : ℝ → Level} (hZ : Measurable Z) :
      Integrable (fun w => Cost w (Z w)) R := (hGint hZ).add ((hSq hZ).div_const _)
  have hone (y : Level) : ∀ᵐ w ∂ R, Cost w (Q w) ≤ Cost w y := by
    let test := {w | Cost w y < Cost w (Q w)}
    have hm : MeasurableSet test := measurableSet_lt (hCost _ measurable_const) (hCost _ hQ)
    let Y := test.piecewise (fun _ => y) Q
    have hY : Measurable Y := measurable_const.piecewise hm hQ
    have hvar := penalized_rank_variation D hP hCb hCn hY
    change 0 ≤ (∫ w, G (Y w) ∂ R) - (∫ w, G (Q w) ∂ R) +
      ((∫ w, ((Y w : ℝ) - C w)^2 ∂ R) - ∫ w, ((Q w : ℝ) - C w)^2 ∂ R) / 2 at hvar
    have hs (w : ℝ) : Cost w (Y w) ≤ Cost w (Q w) := by
      by_cases ht : w ∈ test
      · change Cost w (test.piecewise (fun _ => y) Q w) ≤ Cost w (Q w)
        rw [Set.piecewise_eq_of_mem test _ _ ht]
        exact ht.le
      · change Cost w (test.piecewise (fun _ => y) Q w) ≤ Cost w (Q w)
        rw [Set.piecewise_eq_of_notMem test _ _ ht]
    let B := fun w => Cost w (Q w) - Cost w (Y w)
    have hBi : Integrable B R := (hYI hQ).sub (hYI hY)
    have hBn : ∀ᵐ w ∂ R, 0 ≤ B w := .of_forall fun w => sub_nonneg.mpr (hs w)
    have hB : (∫ w, B w ∂ R) = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae hBn)
      dsimp [B, Cost]
      rw [integral_sub (hYI hQ) (hYI hY), integral_add (hGint hQ) ((hSq hQ).div_const _),
        integral_add (hGint hY) ((hSq hY).div_const _), integral_div, integral_div]
      linarith
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hBn hBi).mp hB] with w hw
    by_contra! ht
    have hv : w ∈ test := ht
    have hYY : Y w = y := Set.piecewise_eq_of_mem _ _ _ hv
    change Cost w (Q w) - Cost w (Y w) = 0 at hw
    rw [hYY] at hw
    linarith
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense Level
  have : Countable S := hS.to_subtype
  filter_upwards [ae_all_iff.mpr (fun y : S => hone y.1)] with w hw y
  have hclosed : IsClosed {y : Level | Cost w (Q w) ≤ Cost w y} :=
    isClosed_le continuous_const (hG.add (((continuous_subtype_val.sub continuous_const).pow 2).div_const 2))
  apply (hclosed.closure_subset_iff.mpr (fun x hx => hw ⟨x, hx⟩))
  rw [hd.closure_eq]
  trivial

private theorem penalized_support_slope (D : Trial) {C : ℝ → ℝ} (hP : Penalized D C) :
    ∀ q ∈ freeSupport D, ∀ z : Level,
      |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤ 4 * |(z : ℝ) - q| := by
  let R := freeRanks D.s
  let B := fun w => max 0 (min 1 (C w))
  have hB (w : ℝ) : B w ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hBa : B =ᵐ[R] C := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo (0 : ℝ) (1-D.s))] with w hw
    have hc := hP.2.1.2.2 w hw
    simp only [B, min_eq_right hc.2, max_eq_right hc.1]
  have hObj (μ : Profile D.s) : centerObjective D B μ = centerObjective D C μ := by
    unfold centerObjective
    refine congrArg (fun x => fieldFunctional D.N D.β D.ρ D.s μ.val +
      fieldSpeed D.β D.ρ / 4 * x) (integral_congr_ae ?_)
    filter_upwards [hBa] with w hw
    rw [hw]
  have hP' : Penalized D B := by
    refine ⟨hP.1, ⟨measurable_const.max (measurable_const.min hP.2.1.1), ?_, fun w _ => hB w⟩, ?_⟩
    · intro x hx y hy hxy
      exact max_le_max le_rfl (min_le_min le_rfl (hP.2.1.2.1 hx hy hxy))
    · intro μ
      rw [hObj, hObj]
      exact hP.2.2 μ
  have hmin := penalized_rank_minimizes D hP' (fun w => by
    rw [abs_of_nonneg (hB w).1]; exact (hB w).2) (fun w => (hB w).1)
  let S := vectorMeanOverlapReal (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let E := {q : Level | ∀ z : Level, |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤
      4 * |(z : ℝ) - q|}
  have hE : IsClosed E := by
    have he : E = ⋂ z : Level, {q : Level | |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤
      4 * |(z : ℝ) - q|} := by ext q; simp [E]
    rw [he]
    exact isClosed_iInter fun z => isClosed_le
      ((continuous_const.sub (expectedSelf_continuous D)).abs)
      (((continuous_const.sub continuous_subtype_val).abs).const_mul 4)
  have hmap := parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hAE : ∀ᵐ q ∂ freeMeasure D, q ∈ E := by
    rw [freeMeasure, ← hmap]
    apply (ae_map_iff (parisiFreeQuantile_measurable D.profile.val D.s).aemeasurable hE.measurableSet).mpr
    filter_upwards [hmin] with w hw
    let q := freeQuantile D w
    let A := fun x : ℝ => (S x + B w)/2
    have hS : Continuous S := continuous_vectorMeanOverlapReal _ _ _ _ _
    have hA : Continuous A := (hS.add continuous_const).div_const 2
    have ht : oldTime D < 1 := by unfold oldTime; linarith [hP.1]
    have hmono : MonotoneOn A (Icc 0 1) := by
      intro x hx y hy hxy
      have hs := vectorMeanOverlapReal_monotoneOn (n := D.N) D.profile.val D.β (oldTime D) D.s
        D.positiveBeta.ne' ht hx hy hxy
      dsimp [A]
      linarith
    have hunit (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ A x ∧ A x ≤ 1 := by
      have hs := vectorMeanOverlapReal_nonneg_le_one (n := D.N) D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) x
      dsimp [A]
      constructor <;> linarith [hs.1, hs.2, (hB w).1, (hB w).2]
    have h1 : A 1 < 1 := by
      have hS1 := vectorMeanOverlap_one_lt_one D.positiveSize D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D)
      change expectedSelfOverlap D 1 < 1 at hS1
      have hs : S 1 = expectedSelfOverlap D 1 := by
        unfold S vectorMeanOverlapReal expectedSelfOverlap
        rw [projIcc_of_mem zero_le_one (show (1:ℝ) ∈ Icc 0 1 by norm_num)]
        rfl
      dsimp [A]
      rw [hs]
      linarith [(hB w).2]
    have hrel (x : ℝ) :
        transportDeficit S x + (x - B w)^2 / 2 =
          2 * transportDeficit A x + (1 - B w)^2 / 2 := by
      unfold transportDeficit
      have he (r : ℝ) : S r - r = 2 * (A r - r) - (B w - r) := by dsimp [A]; ring
      simp_rw [he]
      have hi : IntervalIntegrable (fun p : ℝ => 2 * (A p - p)) volume x 1 := by
        simpa only [Pi.sub_apply, id_eq] using ((hA.sub continuous_id).const_mul 2).intervalIntegrable x 1
      have hconst : Continuous (fun p : ℝ => B w - p) := by fun_prop
      have hj := hconst.intervalIntegrable (μ := volume) x 1
      rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul, integral_const_sub_id]
      ring
    have hAt : ∀ y ∈ Icc (0:ℝ) 1, transportDeficit A q ≤ transportDeficit A y := by
      intro y hy
      have h := hw ⟨y, hy⟩
      change transportDeficit S q + ((q:ℝ) - B w)^2 / 2 ≤
        transportDeficit S y + (y - B w)^2 / 2 at h
      rw [hrel, hrel] at h
      linarith
    have hcontact := (transportDeficit_argmin_contact A hA
      (hunit 0 (by norm_num)).1 h1 q (fun y => hAt y y.property)).2
    intro z
    have hl := mean_increment_towards_deficit_minimum A hA hmono hunit
      q z q.property z.property hcontact hAt
    have he (p : Level) : S p = expectedSelfOverlap D p := by
      unfold S vectorMeanOverlapReal expectedSelfOverlap
      rw [projIcc_of_mem zero_le_one p.property]
    have hd : A z - A q = (expectedSelfOverlap D z - expectedSelfOverlap D q) / 2 := by
      simp only [A, he]
      ring
    rw [hd, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hl
    change |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤ 4 * |(z : ℝ) - q|
    linarith only [hl]
  exact fun q hq => Measure.support_subset_of_isClosed hE hAE hq

private theorem momentTrial_of_sectionFive (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (ht : SectionFive D K tag) : MomentTrial D := by
  have hρ := sectionFive_time_pos ht
  refine ⟨ht.2.1, ht.1, hρ, ?_⟩
  have htag := ht.2.2
  cases tag with
  | ordinary =>
    intro q hq z
    have hσ := trial_floor_mem D
    have h := vector_mean_increment_towards_support_full D.positiveSize D.profile.val D.s hσ
      D.profile.property D.β (oldTime D) D.s D.positiveBeta.ne'
      (by unfold oldTime; linarith) D.floorRange.1.le
      (fun ν hν => htag.1 ⟨ν, hν⟩) q hq z
    exact h.trans (by linarith [abs_nonneg ((z : ℝ) - q)])
  | hard =>
    obtain ⟨_, _, μ, _, _, hp⟩ := htag
    exact penalized_support_slope D hp
  | middle =>
    obtain ⟨_, _, _, μ, _, hp⟩ := htag
    exact penalized_support_slope D hp

private theorem clockMass_pos_of_time (D : Trial) (hρ : 0 < D.ρ) :
    0 < clockMass D.N D.β D.ρ :=
  mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)

private theorem logSize_ge_one (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  linarith [Real.log_nonneg (show 1 ≤ 2 + (N : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) N])]

private theorem band_lower_ae (D : Trial) (i : ℕ) :
    ∀ᵐ (q : Level) ∂ (freeMeasure D).restrict (cdfBand D i), bandValue D.s i ≤ cdf D q :=
  (ae_restrict_mem (μ := freeMeasure D) (s := cdfBand D i)
    (cdfBand_measurable D i)).mono fun _ hq => hq.2.1

private theorem gradient_variance_on_band (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (ht : SectionFive D K tag) (hp : PinnedGradientEnergyUnaryGradientPriceStatement) (i : ℕ)
    {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (h0 : φ 0 = 0)
    {f : Level → ℝ} (hm : Measurable f) (hf : MemLp f 2 ((freeMeasure D).restrict (cdfBand D i))) :
    let ν := (freeMeasure D).restrict (cdfBand D i)
    variance (fun z => ∫ q, f q * φ (plantedPinArgument D q z) ∂ ν) (physicalLaw D) ≤
      16 / (clockMass D.N D.β D.ρ * bandValue D.s i) * ∫ q, (f q)^2 ∂ ν := by
  intro ν
  let v := bandValue D.s i
  let g := (cdfBand D i).indicator f
  have hv : 0 < v := bandValue_pos D i
  have hB := cdfBand_measurable D i
  have hg : MemLp g 2 (freeMeasure D) := (memLp_indicator_iff_restrict hB).mpr hf
  have h := planted_gradient_variance D K tag ht hp (hm.indicator hB) hg hφ h0
  have h1 (z : Sample D) : (∫ q, g q * φ (plantedPinArgument D q z) ∂ freeMeasure D) =
      ∫ q, f q * φ (plantedPinArgument D q z) ∂ ν := by
    rw [← integral_indicator hB]
    congr 1
    funext q
    by_cases hq : q ∈ cdfBand D i <;> simp [g, hq]
  have h2 : (∫ q, (g q)^2 / cdf D q ∂ freeMeasure D) = ∫ q, (f q)^2 / cdf D q ∂ ν := by
    rw [← integral_indicator hB]
    congr 1
    funext q
    by_cases hq : q ∈ cdfBand D i <;> simp [g, hq]
  rw [show (fun z => ∫ q, g q * φ (plantedPinArgument D q z) ∂ freeMeasure D) = _ from
    funext h1, h2] at h
  have hpos := clockMass_pos_of_time D (sectionFive_time_pos ht)
  have hs (q : Level) : D.s ≤ cdf D q :=
    scalarFloor_cdf_lower D.profile.property q.property.1
  have hi : Integrable (fun q => (f q)^2 / cdf D q) ν := by
    apply (hf.integrable_sq.div_const D.s).mono'
      ((hm.pow_const 2).div (cdf_measurable D)).aestronglyMeasurable
    refine .of_forall fun q => ?_
    change ‖(f q)^2 / cdf D q‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (D.floorRange.1.le.trans (hs q)))]
    exact div_le_div_of_nonneg_left (sq_nonneg _) D.floorRange.1 (hs q)
  have hle := integral_mono_ae hi (hf.integrable_sq.div_const v) <| (band_lower_ae D i).mono
    fun q hq => div_le_div_of_nonneg_left (sq_nonneg _) hv hq
  calc
    _ ≤ (16 / clockMass D.N D.β D.ρ) * ∫ q, (f q)^2 / cdf D q ∂ ν := h
    _ ≤ (16 / clockMass D.N D.β D.ρ) * ((∫ q, (f q)^2 ∂ ν) / v) := by
      rw [← integral_div]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by ring

private theorem self_plant_difference (D : Trial) (q : Level) (z : Sample D) :
    plantedPinArgument D q z - centeredSelf D q z = 2 * centeredScore D q z := by
  unfold plantedPinArgument centeredSelf centeredScore
  ring

private theorem centeredScore_memLp (D : Trial) (q : Level) :
    MemLp (centeredScore D q) 2 (physicalLaw D) := by
  have hm : Measurable (spinScore D q) :=
    measurable_vectorMeasureOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hs : Measurable (selfOverlap D q) :=
    measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have h : Measurable (centeredScore D q) := hm.sub (hs.div_const 2)
  refine memLp_of_abs_bound h (b := 2) fun z => ?_
  have hb : |spinScore D q z| ≤ 3/2 :=
    vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have hx := selfOverlap_mem D q z
  unfold centeredScore
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (div_nonneg hx.1 (by norm_num))]
  linarith [hx.2]

private theorem two_error_squares {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B C S R : Ω → ℝ} (hR : Integrable R μ)
    (hS : Integrable (fun z => (S z)^2) μ) (hAB : ∀ z, (A z - B z)^2 ≤ R z)
    (hBC : ∀ z, |C z - B z| ≤ 2 * |S z|) :
    (∫ z, (A z - C z)^2 ∂ μ) ≤
      8 * ((∫ z, (S z)^2 ∂ μ) + ∫ z, R z ∂ μ) := by
  have hpoint (z : Ω) : (A z - C z)^2 ≤ 8 * ((S z)^2 + R z) := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hBC z) 2
    rw [sq_abs, mul_pow, sq_abs] at hs
    have hr := (sq_nonneg _).trans (hAB z)
    nlinarith only [hs, hr, hAB z, sq_nonneg (A z - B z - (B z - C z))]
  calc
    _ ≤ ∫ z, 8 * ((S z)^2 + R z) ∂ μ :=
      integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
        ((hS.add hR).const_mul 8) (.of_forall hpoint)
    _ = _ := by rw [integral_const_mul, integral_add hS hR]

private theorem clip_plant_difference (D : Trial) (q : Level) (z : Sample D) :
    |clip (endpointWidth D.N) (plantedPinArgument D q z) -
      clip (endpointWidth D.N) (centeredSelf D q z)| ≤ 2 * |centeredScore D q z| := by
  have h := clip_sub_clip_le (endpointWidth D.N) (plantedPinArgument D q z) (centeredSelf D q z)
  rw [self_plant_difference, abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ))] at h
  exact h

private theorem clip_plant_second (D : Trial) (q : Level) :
    (∫ z, (pairClip D q z - clip (endpointWidth D.N) (plantedPinArgument D q z))^2
      ∂ physicalLaw D) ≤ 8 * (longitudinal D q + physicalThermalSquare D q) := by
  rw [physicalThermalSquare_eq]
  exact two_error_squares (thermal_kernel_integrable D q) (centeredScore_memLp D q).integrable_sq
    (pairClip_pointwise_thermal D q) (clip_plant_difference D q)

private theorem self_plant_second (D : Trial) (q : Level) :
    (∫ z, (centeredSelf D q z - id (plantedPinArgument D q z))^2 ∂ physicalLaw D) ≤
      8 * (longitudinal D q + physicalThermalSquare D q) := by
  have he (z : Sample D) : (centeredSelf D q z - plantedPinArgument D q z)^2 =
      4 * (centeredScore D q z)^2 := by
    rw [← neg_sub, self_plant_difference]
    ring
  simp_rw [id_eq, he, integral_const_mul]
  have hℓ : 0 ≤ longitudinal D q := integral_nonneg fun _ => sq_nonneg _
  have hT : 0 ≤ physicalThermalSquare D q := integral_nonneg fun _ => sq_nonneg _
  change 4 * longitudinal D q ≤ 8 * (longitudinal D q + physicalThermalSquare D q)
  linarith

private theorem band_centered_square (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (ht : SectionFive D K tag) (hp : PinnedGradientEnergyUnaryGradientPriceStatement)
    (b : ℝ) (hb : 0 < b)
    (hTrace : ∀ q ∈ freeSupport D, longitudinal D q + physicalThermalSquare D q ≤
      b * logSize D.N ^ b / (clockMass D.N D.β D.ρ * cdf D q ^ 2))
    (i : ℕ) {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (h0 : φ 0 = 0)
    {A : Level × Sample D → ℝ} (hmA : Measurable A) {d : ℝ} (hd : ∀ u, |A u| ≤ d)
    (hΔ : ∀ q, (∫ z, (A (q, z) - φ (plantedPinArgument D q z))^2 ∂ physicalLaw D) ≤
      8 * (longitudinal D q + physicalThermalSquare D q))
    {f : Level → ℝ} (hm : Measurable f) (hf : MemLp f 2 ((freeMeasure D).restrict (cdfBand D i))) :
    let ν := (freeMeasure D).restrict (cdfBand D i)
    (∫ z, (∫ q, f q * (A (q, z) - ∫ w, A (q, w) ∂ physicalLaw D) ∂ ν)^2 ∂ physicalLaw D) ≤
      (32 + 32 * b * logSize D.N ^ b) / (clockMass D.N D.β D.ρ * bandValue D.s i) *
        ∫ q, (f q)^2 ∂ ν := by
  intro ν
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let L := b * logSize D.N ^ b
  let P := physicalLaw D
  let B : Level × Sample D → ℝ := fun u => φ (plantedPinArgument D u.1 u.2)
  let E : Level × Sample D → ℝ := fun u => A u - B u
  have hv : 0 < v := bandValue_pos D i
  have hM : 0 < M := clockMass_pos_of_time D (sectionFive_time_pos ht)
  have hL : 0 ≤ L := mul_nonneg hb.le (Real.rpow_nonneg (by linarith [logSize_ge_one D.N]) _)
  have hBm : Measurable B := hφ.continuous.measurable.comp (plantedPinArgument_measurable D)
  have hBb (u : Level × Sample D) : |B u| ≤ 4 :=
    (anchored_lipschitz_abs hφ h0 _).trans (plantedPinArgument_abs_le D _ _)
  have he : Measurable E := hmA.sub hBm
  have heb (u : Level × Sample D) : |E u| ≤ d + 4 :=
    (abs_sub _ _).trans (add_le_add (hd u) (hBb u))
  let X := fun z => ∫ q, f q * A (q, z) ∂ ν
  let Y := fun z => ∫ q, f q * B (q, z) ∂ ν
  have hfi := hf.integrable one_le_two
  have hX : MemLp X 2 P := bounded_weighted_memLp hmA hd hfi hm
  have hY : MemLp Y 2 P := bounded_weighted_memLp hBm hBb hfi hm
  have h := variance_le_two_add hX hY
  have hgrad := gradient_variance_on_band D K tag ht hp i hφ h0 hm hf
  change variance Y P ≤ 16 / (M*v) * ∫ q, (f q)^2 ∂ ν at hgrad
  have hΔW := weight_square_error he heb hf hm (μ := P)
  have hse : ∀ᵐ q ∂ ν, q ∈ freeSupport D :=
    ae_mono Measure.restrict_le_self (Measure.support_mem_ae (μ := freeMeasure D))
  have hErrI : Integrable (fun q => ∫ z, (E (q, z))^2 ∂ P) ν :=
    ((memLp_of_abs_bound (μ := ν.prod P) he heb).integrable_sq).integral_prod_left
  have hErr : (∫ q, ∫ z, (E (q, z))^2 ∂ P ∂ ν) ≤ 16 * L / (M*v) := by
    have hp' : ∀ᵐ q ∂ ν, (∫ z, (E (q, z))^2 ∂ P) ≤ 8 * L / (M*v^2) := by
      filter_upwards [hse, band_lower_ae D i] with q hq hvq
      change v ≤ cdf D q at hvq
      calc
        _ ≤ 8 * (longitudinal D q + physicalThermalSquare D q) := hΔ q
        _ ≤ 8 * (L / (M * (cdf D q)^2)) :=
          mul_le_mul_of_nonneg_left (hTrace q hq) (by norm_num)
        _ ≤ 8 * L / (M*v^2) := by
          rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvq 2) hM.le
    calc
      _ ≤ ∫ _q, 8 * L / (M*v^2) ∂ ν := integral_mono_ae hErrI (integrable_const _) hp'
      _ = ν.real univ * (8 * L / (M*v^2)) := by rw [integral_const, smul_eq_mul]
      _ ≤ (2*v) * (8 * L / (M*v^2)) :=
        mul_le_mul_of_nonneg_right (cdfBand_measure_le D i) (by positivity)
      _ = _ := by field_simp [hM.ne', hv.ne']; ring
  have hXY (z : Sample D) : X z - Y z = ∫ q, f q * E (q, z) ∂ ν := by
    have hi {O : Level × Sample D → ℝ} (hO : Measurable O) {k : ℝ} (hOb : ∀ u, |O u| ≤ k) :
        Integrable (fun q => f q * O (q, z)) ν :=
      hfi.mul_bdd ((hO.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (.of_forall fun q => hOb (q, z))
    unfold X Y
    rw [← integral_sub (hi hmA hd) (hi hBm hBb)]
    apply integral_congr_ae
    exact .of_forall fun q => by
      change f q * A (q, z) - f q * B (q, z) = f q * (A (q, z) - B (q, z))
      ring
  have hErrorWeighted : (∫ z, (X z - Y z)^2 ∂ P) ≤
      (∫ q, (f q)^2 ∂ ν) * (16 * L / (M*v)) := by
    simp_rw [hXY]
    exact hΔW.trans (mul_le_mul_of_nonneg_left hErr (integral_nonneg fun _ => sq_nonneg _))
  have hCent (z : Sample D) :
      (∫ q, f q * (A (q, z) - ∫ w, A (q, w) ∂ P) ∂ ν) =
        X z - ∫ w, X w ∂ P :=
    weighted_center_identity (μ := P) hmA hd hfi hm z
  change (∫ z, (∫ q, f q * (A (q, z) - ∫ w, A (q, w) ∂ P) ∂ ν)^2 ∂ P) ≤ _
  calc
    _ = (∫ z, (X z - ∫ w, X w ∂ P)^2 ∂ P) :=
      integral_congr_ae (.of_forall fun z => congrArg (fun t : ℝ => t^2) (hCent z))
    _ = variance X P := (variance_eq_integral hX.aemeasurable).symm
    _ ≤ 2 * variance Y P + 2 * ∫ z, (X z - Y z)^2 ∂ P := h
    _ ≤ 2 * (16 / (M*v) * ∫ q, (f q)^2 ∂ ν) +
      2 * ((∫ q, (f q)^2 ∂ ν) * (16 * L / (M*v))) := by gcongr
    _ = _ := by dsimp [L, M, v]; ring

private theorem pinScale_squared (D : Trial) {v C k : ℝ} (hM : 0 < clockMass D.N D.β D.ρ)
    (hv : 0 < v) :
    (pinScale D v C k)^2 = (C * logSize D.N ^ k)^2 / (clockMass D.N D.β D.ρ * v) := by
  rw [pinScale, div_pow, Real.sq_sqrt (mul_pos hM hv).le]

public theorem unaryPin_of_deps :
    SpinMomentsBracketsStatement → WeightedPlantedVarianceStatement → BandThermalTraceStatement →
    MarkedLimitStatement → PinnedGradientEnergyStatement → UnaryPinStatement := by
  intro hSpin _ hThermal hMarked hPin β hβ
  obtain ⟨b, hb, hThermal⟩ := hThermal.2 β (by linarith)
  let C := Real.sqrt (32 + 32 * b)
  have hC : 0 < C := Real.sqrt_pos.mpr (by linarith)
  refine ⟨C, b, hC, hb.le, ?_⟩
  intro D K tag hDβ hN ht
  have hρ := sectionFive_time_pos ht
  have hM := clockMass_pos_of_time D hρ
  have hroot := (hSpin.2.2.1 D hN hρ).2.2.1
  obtain ⟨hproj, hmean⟩ := clip_root_zero D hroot
  have hmeas := (hMarked.2.1.2 D hN hρ).2.2.1
  have hmClip := pairClip_measurable D hmeas
  have hPoint := (hThermal D hDβ (momentTrial_of_sectionFive D K tag ht)).1
  refine ⟨fun q => .of_forall (centeredPairClip_identity D q), hproj, hmean, ?_⟩
  intro i ν f hf
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[ν] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hf.aestronglyMeasurable.measurable_mk
  have hg : MemLp g 2 ν := (memLp_congr_ae hfg).mp hf
  have hfi : (∫ q, (f q)^2 ∂ ν) = ∫ q, (g q)^2 ∂ ν :=
    integral_congr_ae (hfg.mono fun q hq => congrArg (fun x : ℝ => x^2) hq)
  have he (S : Level → Sample D → ℝ) (z : Sample D) :
      (∫ q, f q * S q z ∂ ν) = ∫ q, g q * S q z ∂ ν :=
    integral_congr_ae (hfg.mono fun q hq => congrArg (fun x : ℝ => x * S q z) hq)
  have hv := bandValue_pos D i
  have hlog : 1 ≤ logSize D.N ^ b := Real.one_le_rpow (logSize_ge_one _) hb.le
  have hlog₀ : 0 ≤ logSize D.N ^ b := zero_le_one.trans hlog
  have hcoeff : 32 + 32 * b * logSize D.N ^ b ≤ (C * logSize D.N ^ b)^2 := by
    dsimp only [C]
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ 32 + 32 * b by linarith)]
    have hp : logSize D.N ^ b ≤ (logSize D.N ^ b)^2 := by nlinarith [mul_nonneg hlog₀ (sub_nonneg.mpr hlog)]
    nlinarith [hlog.trans hp, mul_le_mul_of_nonneg_left hp hb.le]
  have hSelf := band_centered_square D K tag ht hPin.1 b hb hPoint i LipschitzWith.id rfl
    (centeredSelf_measurable D) (fun u => centeredSelf_abs_le D u.1 u.2)
    (self_plant_second D) hgm hg
  simp only [centeredSelf_integral_zero, sub_zero] at hSelf
  have hClip := band_centered_square D K tag ht hPin.1 b hb hPoint i (clip_lipschitz (endpointWidth D.N))
    (by
      have hw : 0 ≤ endpointWidth D.N := by unfold endpointWidth; positivity
      simp only [clip, min_eq_right hw, max_eq_right (neg_nonpos.mpr hw)])
    hmClip (fun u => pairClip_abs_le D u.1 u.2) (clip_plant_second D) hgm hg
  have hprice (S : Level → Sample D → ℝ)
      (hS : (∫ z, (∫ q, g q * S q z ∂ ν)^2 ∂ physicalLaw D) ≤
        (32 + 32 * b * logSize D.N ^ b) / (clockMass D.N D.β D.ρ * bandValue D.s i) *
          ∫ q, (g q)^2 ∂ ν) :
      Real.sqrt (∫ z, (∫ q, f q * S q z ∂ ν)^2 ∂ physicalLaw D) ≤
        pinScale D (bandValue D.s i) C b * Real.sqrt (∫ q, (f q)^2 ∂ ν) := by
    have hi : 0 ≤ ∫ q, (f q)^2 ∂ ν := integral_nonneg fun _ => sq_nonneg _
    have hp : 0 ≤ pinScale D (bandValue D.s i) C b := by
      unfold pinScale
      exact div_nonneg (mul_nonneg hC.le ((by linarith : 0 ≤ logSize D.N ^ b))) (Real.sqrt_nonneg _)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hp (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), mul_pow, Real.sq_sqrt hi,
      pinScale_squared D hM hv, hfi]
    simp_rw [he S]
    exact hS.trans <| mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcoeff (mul_nonneg hM.le hv.le)) (integral_nonneg fun _ => sq_nonneg _)
  have hs := hprice (centeredSelf D) hSelf
  have hc := hprice (projectedClip D) hClip
  refine ⟨hs, hc, ?_⟩
  intro fBound hfBound hfb
  have hfb2 : ∀ᵐ q ∂ ν, (f q)^2 ≤ fBound^2 := hfb.mono fun q hq => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hq 2
  have hmass : (∫ q, (f q)^2 ∂ ν) ≤ (2 * bandValue D.s i) * fBound^2 := by
    calc
      _ ≤ ∫ _q, fBound^2 ∂ ν := integral_mono_ae hf.integrable_sq (integrable_const _) hfb2
      _ = ν.real univ * fBound^2 := by rw [integral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (cdfBand_measure_le D i) (sq_nonneg _)
  have hpriceBound :
      pinScale D (bandValue D.s i) C b * Real.sqrt (∫ q, (f q)^2 ∂ ν) ≤
        Real.sqrt 2 * C * (logSize D.N)^b * fBound /
          Real.sqrt (clockMass D.N D.β D.ρ) := by
    have hleft : 0 ≤ pinScale D (bandValue D.s i) C b *
        Real.sqrt (∫ q, (f q)^2 ∂ ν) := by
      unfold pinScale
      positivity
    have hright : 0 ≤ Real.sqrt 2 * C * (logSize D.N)^b * fBound /
        Real.sqrt (clockMass D.N D.β D.ρ) := by positivity
    apply (sq_le_sq₀ hleft hright).mp
    rw [mul_pow, pinScale_squared D hM hv, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simp only [div_pow, mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), Real.sq_sqrt hM.le]
    refine (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq ?_
    field_simp [hM.ne', hv.ne']
  exact ⟨hs.trans hpriceBound, hc.trans hpriceBound⟩

end SKUpper
