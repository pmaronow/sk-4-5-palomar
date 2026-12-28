module
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Statements.II.UnaryPin
public import SKUpper.Statements.II.PinnedGradientEnergy
public import SKUpper.Statements.II.LocalizedPin
import QuantitativeFollowup.VectorMeanIncrementEndpoints

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped ENNReal NNReal BigOperators Topology
namespace SKUpper

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1000

private local instance (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  parisiFreeMeasure_finite D.profile.val D.s

private local instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private local instance (D : Trial) (q : Level) : IsMarkovKernel (terminalKernel D q) :=
  vectorConditionalTerminalSpinKernel_markov D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

private local instance (D : Trial) (q : Level) : IsProbabilityMeasure (replicaLaw D q) :=
  vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

private local instance (s : ℝ) : IsFiniteMeasure (freeRanks s) := by
  constructor
  simp [freeRanks, Real.volume_Ioo]

private theorem integrableBound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {c : ℝ} (hb : ∀ x, |f x| ≤ c) :
    Integrable f μ :=
  (integrable_const c).mono' hf.aestronglyMeasurable
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

private theorem measurableBoundPow {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    {c : ℝ} (hb : ∀ x, |f x| ≤ c) :
    ∀ x, |f x ^ 2| ≤ c ^ 2 := fun x => by
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2

private theorem floorIcc (D : Trial) : D.s ∈ Icc (0 : ℝ) 1 :=
  ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩

private theorem rhoPositive {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : SectionFive D K tag) : 0 < D.ρ := by
  have hh : 0 < hardStart D.N := by
    have hN : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
    unfold hardStart endpointWidth
    positivity
  cases tag with
  | ordinary => exact h.2.2.2.1
  | hard => exact hh.trans_le h.2.2.2.1.1
  | middle => exact (hh.trans h.2.2.1.2.2.2.1).trans_le h.2.2.2.1.1

private theorem cdfBand_measurable (D : Trial) (i : ℕ) : MeasurableSet (cdfBand D i) := by
  have hc : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  have he : cdfBand D i = {q : Level | bandValue D.s i ≤ 1 ∧
      bandValue D.s i ≤ cdf D q ∧ cdf D q < 2 * bandValue D.s i} := by
    ext1 q
    change (_ ∧ _ ∧ (_ ∨ (_ ∧ _))) ↔ (_ ∧ _ ∧ _)
    constructor
    · rintro ⟨h₁, h₂, h₃ | ⟨h₃, h₄⟩⟩
      · exact ⟨h₁, h₂, h₃⟩
      · exact ⟨h₁, h₂, h₄ ▸ h₃⟩
    · exact fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, Or.inl h₃⟩
  rw [he]
  exact (MeasurableSet.const _).inter
    ((measurableSet_le measurable_const hc).inter (measurableSet_lt hc measurable_const))

private theorem cdfBand_mass (D : Trial) (i : ℕ) :
    (freeMeasure D).restrict (cdfBand D i) univ ≤ ENNReal.ofReal (2 * bandValue D.s i) := by
  have hQ := parisiFreeQuantile_measurable D.profile.val D.s
  have hband := cdfBand_measurable D i
  rw [Measure.restrict_apply_univ, freeMeasure, ← parisiFreeQuantile_printed_open_map,
    Measure.map_apply hQ hband, Measure.restrict_apply (hband.preimage hQ),
    ← sub_zero (2 * bandValue D.s i), ← Real.volume_Ioo (a := (0 : ℝ))]
  apply measure_mono
  intro w hw
  have hc := parisiFreeQuantile_printed_cumulative D.profile.val D.s (floorIcc D) hw.2
  rcases (show freeQuantile D w ∈ cdfBand D i from hw.1).2.2 with h | ⟨h, h'⟩
  · exact ⟨hw.2.1, by simpa only [cdf, freeQuantile] using
      (show w < 2 * bandValue D.s i by
        change D.s + w ≤ cdf D (freeQuantile D w) at hc
        linarith [D.floorRange.1])⟩
  · change D.s + w ≤ cdf D (freeQuantile D w) at hc
    exact ⟨hw.2.1, by linarith [D.floorRange.1]⟩

private theorem bandDensity {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S : Set X} (hS : MeasurableSet S)
    {C : ℝ} (hC : 0 ≤ C) (h : μ ≤ ENNReal.ofReal C • ν.restrict S) :
    μ ≪ ν ∧ ∀ᵐ q ∂ν, 0 ≤ (μ.rnDeriv ν q).toReal ∧
      (μ.rnDeriv ν q).toReal ≤ C ∧ (q ∉ S → (μ.rnDeriv ν q).toReal = 0) := by
  have hle : μ.rnDeriv ν ≤ᵐ[ν] S.indicator (fun _ => ENNReal.ofReal C) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν)
    intro t ht _
    apply (Measure.setLIntegral_rnDeriv_le t).trans
    rw [lintegral_indicator hS, setLIntegral_const, Measure.restrict_apply' ht, inter_comm S t]
    simpa only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply ht] using h t
  refine ⟨?_, ?_⟩
  · intro t ht
    have ht' : ν.restrict S t = 0 := le_antisymm ((Measure.restrict_le_self (s := S) t).trans ht.le) bot_le
    exact le_antisymm ((h t).trans (by simp [Measure.smul_apply, ht'])) bot_le
  · filter_upwards [hle] with q hq
    refine ⟨ENNReal.toReal_nonneg, ?_, ?_⟩
    · apply (ENNReal.toReal_le_of_le_ofReal hC)
      exact hq.trans (indicator_le_self' (fun _ _ => zero_le) _)
    · intro hqS
      rw [indicator_of_notMem hqS] at hq
      rw [le_antisymm hq bot_le, ENNReal.toReal_zero]

private theorem clip_lipschitz (b : ℝ) : LipschitzWith 1 (clip b) := by
  have h (c : ℝ) : LipschitzWith 1 (fun _ : ℝ => c) := (LipschitzWith.const c).weaken (by norm_num)
  have hi : LipschitzWith 1 (fun x : ℝ => x) := LipschitzWith.id
  change LipschitzWith 1 (fun x : ℝ => max (-b) (min b x))
  simpa only [max_self] using (h (-b)).max ((h b).min hi)

private theorem clip_sq_le (b x y : ℝ) : (clip b x - clip b y)^2 ≤ (x-y)^2 := by
  have h := (clip_lipschitz b).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem clip_bound {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |clip b x| ≤ b := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem measurable_mean (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable

private theorem mean_bounds (D : Trial) (q : Level) :
    0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
  vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

private theorem self_bounds (D : Trial) (q : Level) (z : Sample D) :
    0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1 :=
  vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D) (oldTimeBound D) q z

private theorem score_measurable (D : Trial) :
    Measurable (fun p : Level × Sample D => spinScore D p.1 p.2) :=
  measurable_uncurry_vectorMeasureOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D)

private theorem plant_measurable (D : Trial) :
    Measurable (fun p : Level × Sample D => plantedPinArgument D p.1 p.2) :=
  (measurable_const.mul (score_measurable D)).sub ((measurable_mean D).comp measurable_fst)

private theorem plant_bound (D : Trial) (q : Level) (z : Sample D) :
    |plantedPinArgument D q z| ≤ 4 := by
  have hs := abs_le.mp (vectorMeasureOverlapScore_bound D.profile.val D.β
    (oldTime D) (oldTimeBound D) q z)
  change -(3/2 : ℝ) ≤ spinScore D q z ∧ spinScore D q z ≤ 3/2 at hs
  rw [plantedPinArgument, abs_le]
  constructor <;> linarith [(mean_bounds D q).1, (mean_bounds D q).2]

private theorem measure_swap_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X × Y → ℝ} (hm : Measurable f) {c : ℝ} (hb : ∀ p, |f p| ≤ c) :
    (∫ x, ∫ y, f (x,y) ∂ν ∂μ) = ∫ y, ∫ x, f (x,y) ∂μ ∂ν :=
  integral_integral_swap (integrableBound hm hb)

private theorem replica_fst (D : Trial) (q : Level) :
    (replicaLaw D q).map Prod.fst = physicalLaw D :=
  Measure.fst_compProd (physicalLaw D) (terminalKernel D q ×ₖ terminalKernel D q)

private theorem endpoint_bound (D : Trial) : 0 ≤ endpointWidth D.N ∧ endpointWidth D.N ≤ 1 := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  refine ⟨by unfold endpointWidth; positivity, ?_⟩
  unfold endpointWidth
  exact Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)

private theorem raw_clip_bound (D : Trial) (q : Level)
    (σ τ : Configuration D.N) :
    |clip (endpointWidth D.N) (overlap D.N σ τ - expectedSelfOverlap D q)| ≤ 1 :=
  (clip_bound (endpoint_bound D).1 _).trans (endpoint_bound D).2

private theorem restart_joint {n : ℕ} (d : VectorAdditiveDriftData n) (σ : ℝ) :
    Measurable (fun p : Level × VectorNoiseInitialData n =>
      vectorNoiseRestartStatePath d σ p.1 p.2 (1 - (p.1 : ℝ))) := by
  let e := fun q : Level => vectorTimeShiftDriftData d (q : ℝ).toNNReal
  let f := fun (p : Level × VectorNoiseInitialData n) =>
    vectorContinuousNoiseDrift (e p.1) σ p.2
  have hm : Measurable (fun p : (ℝ × Field n) × (Level × VectorNoiseInitialData n) =>
      f p.2 p.1.1 p.1.2) := by
    simp only [f, e, vectorContinuousNoiseDrift, vectorTimeShiftDriftData]
    let X := (ℝ × Field n) × (Level × VectorNoiseInitialData n)
    have ht : Measurable (fun p : X => (p.2.1 : ℝ).toNNReal + p.1.1.toNNReal) :=
      (continuous_real_toNNReal.measurable.comp (measurable_subtype_coe.comp measurable_snd.fst)).add
        (continuous_real_toNNReal.measurable.comp measurable_fst.fst)
    have hn : Measurable (fun p : X => vectorContinuousNoise p.2.2.2 p.1.1) :=
      continuous_vectorContinuousNoise.measurable.comp (measurable_fst.fst.prodMk measurable_snd.snd.snd)
    have hz : Measurable (fun p : X => p.2.2.1.2 + p.1.2 + σ • vectorContinuousNoise p.2.2.2 p.1.1) :=
      (measurable_snd.snd.fst.snd.add measurable_fst.snd).add (hn.const_smul σ)
    exact d.measurable.comp (ht.prodMk (measurable_snd.snd.fst.fst.prodMk hz))
  have h := VectorIntegralPicard.measurable_uncurry_solution_compProj
    (T := (1 : ℝ)) zero_le_one (0 : Field n) f
    (fun p => bounded_vectorContinuousNoiseDrift (e p.1) σ p.2) hm
  have hstate : Measurable (fun p : Level × VectorNoiseInitialData n =>
      vectorNoiseStatePath (e p.1) σ 1 p.2 (1 - (p.1 : ℝ))) := by
    unfold vectorNoiseStatePath
    have hr : Measurable (fun p : Level × VectorNoiseInitialData n => 1 - (p.1 : ℝ)) :=
      measurable_const.sub (measurable_subtype_coe.comp measurable_fst)
    exact (measurable_snd.fst.snd.add (h.comp (hr.prodMk measurable_id))).add
      ((continuous_vectorContinuousNoise.measurable.comp (hr.prodMk measurable_snd.snd)).const_smul σ)
  have he : (fun p : Level × VectorNoiseInitialData n =>
      vectorNoiseStatePath (e p.1) σ 1 p.2 (1 - (p.1 : ℝ))) =
      (fun p : Level × VectorNoiseInitialData n =>
        vectorNoiseRestartStatePath d σ p.1 p.2 (1 - (p.1 : ℝ))) := by
    funext p
    unfold vectorNoiseRestartStatePath
    have hH : ((vectorRestartHorizon p.1 : ℝ≥0) : ℝ) = 1 - (p.1 : ℝ) :=
      Real.coe_toNNReal _ (sub_nonneg.mpr p.1.property.2)
    apply vectorNoiseStatePath_unique (e p.1) σ (vectorRestartHorizon p.1) p.2
      (vectorNoiseStatePath (e p.1) σ 1 p.2) (continuous_vectorNoiseStatePath _ _ _ _)
    · intro r hr
      exact vectorNoiseStatePath_equation (e p.1) σ 1 p.2 r
        ⟨hr.1, by
          rw [NNReal.coe_one]
          exact hr.2.trans (hH.le.trans (sub_le_self _ p.1.property.1))⟩
    · exact ⟨sub_nonneg.mpr p.1.property.2, hH.ge⟩
  rw [← he]
  exact hstate

private theorem restart_weight_measurable (D : Trial) (σ : Configuration D.N) :
    Measurable (fun p : Level × Sample D => restartSpinWeight D p.1 p.2.1 σ) := by
  classical
  let b : Configuration D.N → ℝ := ({σ} : Set (Configuration D.N)).indicator (fun _ => 1)
  let s : Level × Sample D → VectorState D.N := fun p =>
    (p.2.1.1, vectorMeasureState (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) (p.1 : ℝ).toNNReal p.2.1)
  have ht : Measurable (fun p : Level × Sample D => (p.1 : ℝ).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (measurable_subtype_coe.comp measurable_fst)
  have harg : Measurable (fun p : Level × Sample D =>
      ((p.1 : ℝ).toNNReal, p.2.1)) := ht.prodMk measurable_snd.fst
  have hJState := (measurable_uncurry_vectorMeasureState (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D)).comp harg
  have hstate : Measurable (fun p : Level × Sample D =>
      vectorMeasureState (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
        (p.1 : ℝ).toNNReal p.2.1) := by
    simpa only [Function.comp_def, Function.uncurry] using hJState
  have hcoord : Measurable (fun p : Level × Sample D => p.2.1.1) :=
    measurable_snd.fst.fst
  have hs : Measurable s := by
    simpa only [s] using hcoord.prodMk hstate
  let X := (Level × Sample D) × VectorWienerPath D.N
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let t := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  let J := fun p : X => vectorNoiseRestartStatePath d t p.1.1 (s p.1, p.2) (1 - (p.1.1 : ℝ))
  have hinput : Measurable (fun p : X => (p.1.1, (s p.1, p.2))) :=
    measurable_fst.fst.prodMk ((hs.comp measurable_fst).prodMk measurable_snd)
  have hJ' := (restart_joint d t).comp hinput
  have hJ : Measurable J := by
    simpa only [J, Function.comp_def] using hJ'
  have hparam : Measurable (fun p : X => (s p.1).1) :=
    hcoord.comp measurable_fst
  have hp : Measurable (fun p : X => ((s p.1).1, J p)) := hparam.prodMk hJ
  let F := fun p : X => terminalMean (vectorTerminalExponent D.N D.β (oldTime D) (s p.1).1 (J p)) b
  have hF := (continuous_vectorTerminalMean_joint D.β (oldTime D) b).measurable.comp hp
  have hm : Measurable F := by
    simpa only [F, Function.comp_def] using hF
  have hInt : Measurable (fun p : Level × Sample D =>
      ∫ W, F (p,W) ∂vectorWienerMeasure D.N) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := vectorWienerMeasure D.N)).measurable
  have he : (fun p : Level × Sample D => ∫ W, F (p,W) ∂vectorWienerMeasure D.N) =
      (fun p : Level × Sample D => restartSpinWeight D p.1 p.2.1 σ) := by
    funext p
    let κ := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) p.1 (s p)
    calc
      _ = ∫ x, b x ∂κ := by
        have h := (cavityVectorEndpointSpinKernel_mean D.profile.val D.β (oldTime D)
          (oldTimeBound D) p.1 b (s p)).symm
        simpa only [F, J, d, t, κ] using h
      _ = _ := by
        have hr := integral_indicator_const (μ := κ) (1 : ℝ) (measurableSet_singleton σ)
        change (∫ x, b x ∂κ) = κ.real {σ}
        simpa only [b, smul_eq_mul, mul_one] using hr
  rw [← he]
  exact hInt

private theorem pairClip_measurable (D : Trial) :
    Measurable (fun p : Level × Sample D => pairClip D p.1 p.2) := by
  unfold pairClip jointSpinWeight
  apply Finset.measurable_sum _ (fun σ _ => Finset.measurable_sum _ (fun τ _ => ?_))
  have h : Measurable (fun p : Level × Sample D => overlap D.N σ τ - expectedSelfOverlap D p.1) :=
    measurable_const.sub ((measurable_mean D).comp measurable_fst)
  exact ((restart_weight_measurable D σ).mul (restart_weight_measurable D τ)).mul
    ((clip_lipschitz (endpointWidth D.N)).continuous.measurable.comp h)

private theorem clipMean_measurable (D : Trial) : Measurable (clipMean D) :=
  ((pairClip_measurable D).stronglyMeasurable.integral_prod_right'
    (ν := physicalLaw D)).measurable

private theorem prefix_clip_integral (D : Trial) (q : Level) :
    ∀ᵐ z ∂physicalLaw D, pairClip D q z =
      ∫ t : Configuration D.N × Configuration D.N,
        clip (endpointWidth D.N) (overlap D.N t.1 t.2 - expectedSelfOverlap D q)
        ∂(terminalKernel D q ×ₖ terminalKernel D q) z := by
  classical
  have h := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  filter_upwards [h] with z hz
  change terminalKernel D q z = _ at hz
  rw [Kernel.prod_apply, integral_fintype (integrableBound (measurable_of_finite _)
    (fun t : Configuration D.N × Configuration D.N => raw_clip_bound D q t.1 t.2))]
  simp only [pairClip, jointSpinWeight, Fintype.sum_prod_type, Measure.real, smul_eq_mul,
    ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul, hz, restartSpinWeight]

private theorem pairClip_bound (D : Trial) (q : Level) (z : Sample D) :
    |pairClip D q z| ≤ 1 := by
  classical
  let μ := cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
    (z.1.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1)
  let f := fun t : Configuration D.N × Configuration D.N =>
    clip (endpointWidth D.N) (overlap D.N t.1 t.2 - expectedSelfOverlap D q)
  have hi : Integrable f (μ.prod μ) := integrableBound (measurable_of_finite _) (fun t =>
    raw_clip_bound D q t.1 t.2)
  have he : pairClip D q z = ∫ t, f t ∂μ.prod μ := by
    rw [integral_fintype hi]
    simp only [f, pairClip, jointSpinWeight, Fintype.sum_prod_type, Measure.real, smul_eq_mul,
      ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul, restartSpinWeight, μ]
  rw [he]
  have hb : (∫ t, |f t| ∂μ.prod μ) ≤ 1 := by
    simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono hi.abs (integrable_const (1 : ℝ)) (fun t => raw_clip_bound D q t.1 t.2))
  exact (abs_integral_le_integral_abs (f := f)).trans hb

private theorem clipMean_bound (D : Trial) (q : Level) : |clipMean D q| ≤ 1 := by
  have ha : Measurable (fun z : Sample D => (q,z)) :=
    measurable_const.prodMk measurable_id
  have hf : Measurable (pairClip D q) := by
    simpa only [Function.comp_def] using (pairClip_measurable D).comp ha
  have hi : Integrable (pairClip D q) (physicalLaw D) :=
    integrableBound hf (pairClip_bound D q)
  have hb : (∫ z, |pairClip D q z| ∂physicalLaw D) ≤ 1 := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hi.abs (integrable_const (1 : ℝ)) (pairClip_bound D q)
  exact (abs_integral_le_integral_abs (f := pairClip D q)).trans hb

private def slotTransform {D : Trial} {Ω : Type} (A : BinaryPinInput D Ω)
    (q : Level) (x : ℝ) : ℝ :=
  match A with
  | .self => x
  | _ => clip (endpointWidth D.N) x - clipMean D q

private theorem slotTransform_measurable {D : Trial} {Ω : Type} (A : BinaryPinInput D Ω) :
    Measurable (fun p : Level × ℝ => slotTransform A p.1 p.2) := by
  cases A
  · exact measurable_snd
  all_goals
    exact (((clip_lipschitz _).continuous.measurable).comp measurable_snd).sub
      ((clipMean_measurable D).comp measurable_fst)

private theorem slotTransform_lip {D : Trial} {Ω : Type} (A : BinaryPinInput D Ω) (q : Level) :
    LipschitzWith 1 (slotTransform A q) := by
  cases A
  · exact LipschitzWith.id
  all_goals
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [slotTransform, dist_sub_right] using (clip_lipschitz (endpointWidth D.N)).dist_le_mul x y

private theorem slotTransform_bound {D : Trial} {Ω : Type} (A : BinaryPinInput D Ω)
    (q : Level) (z : Sample D) :
    |slotTransform A q (plantedPinArgument D q z)| ≤ 4 := by
  have h : |clip (endpointWidth D.N) (plantedPinArgument D q z) - clipMean D q| ≤ 4 :=
    (abs_sub _ _).trans (by linarith [(clip_bound (endpoint_bound D).1
      (plantedPinArgument D q z)).trans (endpoint_bound D).2, clipMean_bound D q])
  cases A
  · exact plant_bound D q z
  all_goals exact h

private theorem input_bound {D : Trial} {Ω : Type} (A : BinaryPinInput D Ω)
    (sample : Ω → Sample D) (p : Level × Ω) : |A.value sample p| ≤ 4 := by
  cases A with
  | self =>
    change |selfOverlap D p.1 (sample p.2) - expectedSelfOverlap D p.1| ≤ 4
    rw [abs_le]
    constructor <;> linarith [(self_bounds D p.1 (sample p.2)).1,
      (self_bounds D p.1 (sample p.2)).2, (mean_bounds D p.1).1, (mean_bounds D p.1).2]
  | prefixClip =>
    exact (abs_sub _ _).trans (by linarith [pairClip_bound D p.1 (sample p.2), clipMean_bound D p.1])
  | rawClip pair =>
    apply (abs_sub _ _).trans
    linarith [raw_clip_bound D p.1 (pair p).1 (pair p).2, clipMean_bound D p.1]

private theorem self_measurable (D : Trial) (q : Level) : Measurable (selfOverlap D q) :=
  measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q

private theorem centeredScore_measurable (D : Trial) (q : Level) :
    Measurable (centeredScore D q) :=
  ((score_measurable D).comp (measurable_const.prodMk measurable_id)).sub
    ((self_measurable D q).div_const 2)

private theorem centeredScore_bound (D : Trial) (q : Level) (z : Sample D) :
    |centeredScore D q z| ≤ 2 := by
  have hs : |spinScore D q z| ≤ 3/2 :=
    vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  rw [centeredScore, abs_le]
  constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2,
    (self_bounds D q z).1, (self_bounds D q z).2]

private def replicaClipError (D : Trial) (q : Level) (z : ForkSample D) : ℝ :=
  clip (endpointWidth D.N) (centeredOverlap D q z) -
    clip (endpointWidth D.N) (plantedPinArgument D q z.1)

private theorem planted_measurable_level (D : Trial) (q : Level) :
    Measurable (plantedPinArgument D q) := by
  unfold plantedPinArgument spinScore
  exact (measurable_const.mul (measurable_vectorMeasureOverlapScore (n := D.N) D.profile.val
    D.β (oldTime D) (oldTimeBound D) q)).sub_const _

private theorem replicaClipError_measurable (D : Trial) (q : Level) :
    Measurable (replicaClipError D q) := by
  let f := fun t : Configuration D.N × Configuration D.N =>
    overlap D.N t.1 t.2 - expectedSelfOverlap D q
  have hf : Measurable f := measurable_of_finite _
  have hc : Measurable (clip (endpointWidth D.N)) := (clip_lipschitz _).continuous.measurable
  have hfst : Measurable (Prod.fst : ForkSample D → Sample D) := measurable_fst
  have hg : Measurable (fun z : ForkSample D => plantedPinArgument D q z.1) := by
    simpa only [Function.comp_def] using (planted_measurable_level D q).comp hfst
  have hl : Measurable (fun z : ForkSample D => clip (endpointWidth D.N) (f z.2)) :=
    hc.comp (hf.comp measurable_snd)
  have hr : Measurable (fun z : ForkSample D => clip (endpointWidth D.N) (plantedPinArgument D q z.1)) :=
    hc.comp hg
  unfold replicaClipError centeredOverlap
  exact hl.sub hr

private theorem replicaClipError_bound (D : Trial) (q : Level) (z : ForkSample D) :
    |replicaClipError D q z| ≤ 2 := by
  change |clip (endpointWidth D.N) (overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q) -
    clip (endpointWidth D.N) (plantedPinArgument D q z.1)| ≤ 2
  apply (abs_sub _ _).trans
  linarith [raw_clip_bound D q z.2.1 z.2.2, (clip_bound (endpoint_bound D).1
    (plantedPinArgument D q z.1)).trans (endpoint_bound D).2]

private theorem replicaClipError_sq (D : Trial) (q : Level) :
    (∫ z, replicaClipError D q z ^ 2 ∂replicaLaw D q) ≤
      8 * (longitudinal D q + physicalThermalSquare D q) := by
  let T := fun z : ForkSample D => overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1
  let L := fun z : ForkSample D => centeredScore D q z.1
  have hT : Measurable T :=
    ((measurable_of_finite (fun t : Configuration D.N × Configuration D.N =>
      overlap D.N t.1 t.2)).comp measurable_snd).sub ((self_measurable D q).comp measurable_fst)
  have hTb (z : ForkSample D) : |T z| ≤ 2 := by
    apply (abs_sub _ _).trans
    have hs := self_bounds D q z.1
    rw [abs_of_nonneg hs.1]
    linarith [abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2]
  have hTi : Integrable (fun z => T z ^ 2) (replicaLaw D q) :=
    integrableBound (hT.pow_const _) (measurableBoundPow hTb)
  have hLz := centeredScore_measurable D q
  have hLi : Integrable (fun z => L z ^ 2) (replicaLaw D q) :=
    integrableBound ((hLz.comp measurable_fst).pow_const _)
      (measurableBoundPow (fun z : ForkSample D => centeredScore_bound D q z.1))
  have hLm : (∫ z, L z ^ 2 ∂replicaLaw D q) = longitudinal D q := by
    rw [longitudinal, ← replica_fst D q, integral_map measurable_fst.aemeasurable (hLz.pow_const _).aestronglyMeasurable]
  have hTL : (∫ z, (2 * T z ^ 2 + 8 * L z ^ 2) ∂replicaLaw D q) =
      2 * physicalThermalSquare D q + 8 * longitudinal D q := by
    rw [integral_add (hTi.const_mul 2) (hLi.const_mul 8), integral_const_mul, integral_const_mul, hLm]
    rfl
  calc
    _ ≤ ∫ z, (2 * T z ^ 2 + 8 * L z ^ 2) ∂replicaLaw D q := by
      apply integral_mono (integrableBound ((replicaClipError_measurable D q).pow_const _)
        (measurableBoundPow (replicaClipError_bound D q))) ((hTi.const_mul 2).add (hLi.const_mul 8))
      intro z
      apply (clip_sq_le _ _ _).trans
      have he : centeredOverlap D q z - plantedPinArgument D q z.1 = T z - 2 * L z := by
        dsimp [centeredOverlap, plantedPinArgument, T, L, centeredScore]
        ring
      rw [he]
      change (T z - 2 * L z)^2 ≤ 2*T z^2 + 8*L z^2
      nlinarith only [sq_nonneg (T z + 2 * L z)]
    _ ≤ _ := by
      rw [hTL]
      have hT0 : 0 ≤ physicalThermalSquare D q := integral_nonneg (fun _ => sq_nonneg _)
      linarith only [hT0]

private theorem projectedClipError_sq (D : Trial) (q : Level) :
    (∫ z, (projectedClip D q z -
      (clip (endpointWidth D.N) (plantedPinArgument D q z) - clipMean D q)) ^ 2 ∂physicalLaw D) ≤
      8 * (longitudinal D q + physicalThermalSquare D q) := by
  let K := terminalKernel D q ×ₖ terminalKernel D q
  let E := replicaClipError D q
  have hE := replicaClipError_measurable D q
  have hB := replicaClipError_bound D q
  have hI : Integrable (fun z => E z ^ 2) (replicaLaw D q) :=
    integrableBound (hE.pow_const _) (measurableBoundPow hB)
  have hEq : ∀ᵐ z ∂physicalLaw D, projectedClip D q z -
      (clip (endpointWidth D.N) (plantedPinArgument D q z) - clipMean D q) =
        ∫ t, E (z,t) ∂K z := by
    filter_upwards [prefix_clip_integral D q] with z hz
    have hb := integrableBound (μ := K z)
      (measurable_of_finite (fun t : Configuration D.N × Configuration D.N =>
        clip (endpointWidth D.N) (overlap D.N t.1 t.2 - expectedSelfOverlap D q)))
      (fun t => raw_clip_bound D q t.1 t.2)
    rw [show (∫ t, E (z,t) ∂K z) =
      ∫ t, (clip (endpointWidth D.N) (overlap D.N t.1 t.2 - expectedSelfOverlap D q) -
        clip (endpointWidth D.N) (plantedPinArgument D q z)) ∂K z from rfl,
      integral_sub hb (integrable_const _), integral_const]
    rw [projectedClip, hz]
    simp only [probReal_univ, one_smul]
    ring
  have hJi : Integrable (fun z => ∫ t, E (z,t) ^ 2 ∂K z) (physicalLaw D) :=
    by
      have h := ((Measure.integrable_compProd_iff (μ := physicalLaw D) (κ := K)
        hI.aestronglyMeasurable).mp hI).2
      simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using h
  have hmi : Measurable (fun z : Sample D => (projectedClip D q z -
      (clip (endpointWidth D.N) (plantedPinArgument D q z) - clipMean D q))) :=
    (((pairClip_measurable D).comp (measurable_const.prodMk measurable_id)).sub_const _).sub
      (((clip_lipschitz _).continuous.measurable.comp
        ((plant_measurable D).comp (measurable_const.prodMk measurable_id))).sub_const _)
  have hbi (z : Sample D) : |projectedClip D q z -
      (clip (endpointWidth D.N) (plantedPinArgument D q z) - clipMean D q)| ≤ 2 := by
    have he : projectedClip D q z -
        (clip (endpointWidth D.N) (plantedPinArgument D q z) - clipMean D q) =
          pairClip D q z - clip (endpointWidth D.N) (plantedPinArgument D q z) := by
      unfold projectedClip
      ring
    rw [he]
    apply (abs_sub _ _).trans
    linarith [pairClip_bound D q z,
      (clip_bound (endpoint_bound D).1 (plantedPinArgument D q z)).trans (endpoint_bound D).2]
  calc
    _ ≤ ∫ z, ∫ t, E (z,t) ^ 2 ∂K z ∂physicalLaw D := by
      apply integral_mono_ae (integrableBound (hmi.pow_const _) (measurableBoundPow hbi)) hJi
      filter_upwards [hEq] with z hz
      rw [hz]
      have heLp : MemLp (fun t => E (z,t)) 2 (K z) :=
        MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 2
          (.of_forall fun t => by simpa only [Real.norm_eq_abs] using hB (z,t))
      simpa only [probReal_univ, one_mul] using integral_sq_le_mass_mul_integral_sq _ heLp
    _ = ∫ z, E z ^ 2 ∂replicaLaw D q := (Measure.integral_compProd (μ := physicalLaw D) (κ := K) hI).symm
    _ ≤ _ := replicaClipError_sq D q

private theorem slot_error {Ω : Type} [MeasurableSpace Ω] {D : Trial}
    {P : Measure Ω} {sample : Ω → Sample D} (hs : Measurable sample)
    (hlaw : P.map sample = physicalLaw D) {marks : Measure Level}
    (A : BinaryPinInput D Ω) (hA : A.IsGenuine P sample marks) :
    ∀ᵐ q ∂marks, (∫ ω, (A.value sample (q,ω) -
      slotTransform A q (plantedPinArgument D q (sample ω))) ^ 2 ∂P) ≤
        8 * (longitudinal D q + physicalThermalSquare D q) := by
  cases A with
  | self =>
    refine .of_forall fun q => ?_
    have he (z : Sample D) : centeredSelf D q z - plantedPinArgument D q z =
        -2 * centeredScore D q z := by
      unfold centeredSelf plantedPinArgument centeredScore
      ring
    change (∫ ω, (centeredSelf D q (sample ω) -
        plantedPinArgument D q (sample ω)) ^ 2 ∂P) ≤ _
    simp_rw [he, mul_pow]
    rw [integral_const_mul, ← integral_map hs.aemeasurable
      ((centeredScore_measurable D q).pow_const 2).aestronglyMeasurable, hlaw]
    have hL : 0 ≤ longitudinal D q := integral_nonneg (fun _ => sq_nonneg _)
    have hT : 0 ≤ physicalThermalSquare D q := integral_nonneg (fun _ => sq_nonneg _)
    change (-2 : ℝ) ^ 2 * longitudinal D q ≤ _
    nlinarith
  | prefixClip =>
    refine .of_forall fun q => ?_
    have hf : Measurable (fun z => (projectedClip D q z -
        (clip (endpointWidth D.N) (plantedPinArgument D q z) - clipMean D q)) ^ 2) :=
      ((((pairClip_measurable D).comp (measurable_const.prodMk measurable_id)).sub_const _).sub
        (((clip_lipschitz _).continuous.measurable.comp
          ((plant_measurable D).comp (measurable_const.prodMk measurable_id))).sub_const _)).pow_const _
    rw [show (∫ ω, (BinaryPinInput.value .prefixClip sample (q,ω) -
        slotTransform .prefixClip q (plantedPinArgument D q (sample ω))) ^ 2 ∂P) =
        ∫ ω, (projectedClip D q (sample ω) -
          (clip (endpointWidth D.N) (plantedPinArgument D q (sample ω)) - clipMean D q)) ^ 2 ∂P from rfl,
      ← integral_map hs.aemeasurable hf.aestronglyMeasurable, hlaw]
    exact projectedClipError_sq D q
  | rawClip pair =>
    have hp := hA.2
    filter_upwards [hp.2] with q hq
    let f := fun ω => (sample ω, pair (q,ω))
    have hm : Measurable f := hs.prodMk (hp.1.comp (measurable_const.prodMk measurable_id))
    have he (ω : Ω) : ((BinaryPinInput.rawClip pair).value sample (q,ω) -
        slotTransform (.rawClip pair) q (plantedPinArgument D q (sample ω))) =
        replicaClipError D q (f ω) := by
      unfold BinaryPinInput.value slotTransform centeredPairClip replicaClipError centeredOverlap f
      ring
    simp_rw [he]
    rw [← integral_map hm.aemeasurable ((replicaClipError_measurable D q).pow_const 2).aestronglyMeasurable, hq]
    exact replicaClipError_sq D q

private theorem anchored_lip {L : Type} [MeasurableSpace L] {μ : Measure L}
    {a : ℝ≥0} {Ψ : L × (ℝ × ℝ) → ℝ} (h : AnchoredPinTest μ a Ψ)
    (p : L) (x y x' y' : ℝ) :
    |Ψ (p,(x,y)) - Ψ (p,(x',y'))| ≤ (a : ℝ) * (|x-x'| + |y-y'|) := by
  have hx := (h.1 p y).dist_le_mul x x'
  have hy := (h.2.1 p x').dist_le_mul y y'
  simpa only [Real.dist_eq, mul_add] using
    (dist_triangle (Ψ (p,(x,y))) (Ψ (p,(x',y))) (Ψ (p,(x',y')))).trans
      (add_le_add hx hy)

private theorem measurable_anchored {L : Type} [MeasurableSpace L] {μ : Measure L}
    {a : ℝ≥0} {Ψ : L × (ℝ × ℝ) → ℝ} (hm : Measurable Ψ)
    (h₁ : ∀ p y, LipschitzWith a (fun x : ℝ => Ψ (p,(x,y))))
    (h₂ : ∀ p x, LipschitzWith a (fun y : ℝ => Ψ (p,(x,y)))) :
    AnchoredPinTest μ a Ψ := by
  refine ⟨h₁, h₂, ?_⟩
  intro x y
  have hxy : Measurable (fun p : L => Ψ (p, ((x : ℝ), (y : ℝ)))) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have hzero : Measurable (fun p : L => Ψ (p, (0,0))) :=
    hm.comp (measurable_id.prodMk measurable_const)
  exact (hxy.sub hzero).aemeasurable

private def centerEval {L Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (F : L × Ω → ℝ) (p : L) (ω : Ω) : ℝ :=
  F (p,ω) - ∫ u, F (p,u) ∂P

private theorem centerEval_measurable {L Ω : Type} [MeasurableSpace L] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : L × Ω → ℝ} (hF : Measurable F) :
    Measurable (fun p : L × Ω => centerEval P F p.1 p.2) :=
  hF.sub ((hF.stronglyMeasurable.integral_prod_right' (ν := P)).measurable.comp measurable_fst)

private theorem centerEval_bound {L Ω : Type} [MeasurableSpace L] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : L × Ω → ℝ}
    (hF : Measurable F) {c : ℝ} (hB : ∀ p, |F p| ≤ c) (p : L) (ω : Ω) :
    |centerEval P F p ω| ≤ 2*c := by
  have hI := integrableBound (μ := P) (hF.comp (measurable_const.prodMk measurable_id))
    (fun u => hB (p,u))
  have h : |∫ u, F (p,u) ∂P| ≤ c := abs_integral_le_integral_abs.trans (by
    simpa using integral_mono hI.abs (integrable_const c) (fun u => hB (p,u)))
  exact (abs_sub _ _).trans (by linarith [hB (p,ω)])

private theorem signedCongr {L : Type} [MeasurableSpace L]
    (Λ : SignedMeasure L) {f g : L → ℝ} (h : f =ᵐ[Λ.totalVariation] g) :
    signedIntegral Λ f = signedIntegral Λ g := by
  have hpos : Λ.toJordanDecomposition.posPart ≤ Λ.totalVariation := fun s => by
    rw [SignedMeasure.totalVariation, Measure.add_apply]
    exact le_self_add
  have hneg : Λ.toJordanDecomposition.negPart ≤ Λ.totalVariation := fun s => by
    rw [SignedMeasure.totalVariation, Measure.add_apply]
    exact le_add_self
  unfold signedIntegral
  rw [integral_congr_ae ((Measure.absolutelyContinuous_of_le hpos).ae_eq h),
    integral_congr_ae ((Measure.absolutelyContinuous_of_le hneg).ae_eq h)]

private theorem signed_sq_le {L : Type} [MeasurableSpace L]
    (Λ : SignedMeasure L) {f : L → ℝ} (hf : Measurable f) {c : ℝ} (hb : ∀ p, |f p| ≤ c) :
    (signedIntegral Λ f)^2 ≤ Λ.totalVariation.real univ * (∫ p, f p ^ 2 ∂Λ.totalVariation) := by
  have hpos := integrableBound (μ := Λ.toJordanDecomposition.posPart) hf hb
  have hneg := integrableBound (μ := Λ.toJordanDecomposition.negPart) hf hb
  have h : |signedIntegral Λ f| ≤ ∫ p, |f p| ∂Λ.totalVariation := by
    rw [SignedMeasure.totalVariation, integral_add_measure hpos.abs hneg.abs]
    exact (abs_sub _ _).trans (add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs)
  have hp : MemLp (fun p => |f p|) 2 Λ.totalVariation :=
    MemLp.of_bound hf.abs.aestronglyMeasurable c (.of_forall fun p => by
      simpa only [Real.norm_eq_abs, abs_abs] using hb p)
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [sq_abs] using hs.trans (integral_sq_le_mass_mul_integral_sq _ hp)

private theorem transfer_square {L Ω : Type} [MeasurableSpace L] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Λ : SignedMeasure L)
    {F G : L × Ω → ℝ} (hF : Measurable F) (hG : Measurable G)
    {c : ℝ} (hFb : ∀ p, |F p| ≤ c) (hGb : ∀ p, |G p| ≤ c)
    {Q : ℝ} (hQ : ∀ᵐ p ∂Λ.totalVariation, (∫ ω, (F (p,ω)-G (p,ω))^2 ∂P) ≤ Q) :
    (∫ ω, (signedIntegral Λ (fun p => centerEval P F p ω)) ^ 2 ∂P) ≤
      2 * (∫ ω, (signedIntegral Λ (fun p => centerEval P G p ω)) ^ 2 ∂P) +
        2 * (Λ.totalVariation.real univ)^2 * Q := by
  let E := fun p => F p - G p
  have hE : Measurable E := hF.sub hG
  have hEb (p : L × Ω) : |E p| ≤ 2*c := (abs_sub _ _).trans (by linarith [hFb p, hGb p])
  have hC (p : L) :
      (∫ ω, (centerEval P E p ω)^2 ∂P) ≤ ∫ ω, (E (p,ω))^2 ∂P := by
    have hm := (hE.comp (measurable_const.prodMk measurable_id) : Measurable (fun ω : Ω => E (p,ω)))
    simpa only [variance_eq_integral hm.aemeasurable, centerEval, Function.comp_apply, Pi.pow_apply] using
      (variance_le_expectation_sq (μ := P) hm.aestronglyMeasurable)
  let m := Λ.totalVariation.real univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let W := fun ω => ∫ p, (centerEval P E p ω)^2 ∂Λ.totalVariation
  have hW : (∫ ω, W ω ∂P) ≤ m * Q := by
    have hmE := centerEval_measurable (P := P) hE
    have hEb2 := fun p : L × Ω => centerEval_bound (P := P) hE hEb p.1 p.2
    rw [show (∫ ω, W ω ∂P) = ∫ p, ∫ ω, (centerEval P E p ω)^2 ∂P ∂Λ.totalVariation from
      (measure_swap_integral (hmE.pow_const _) (measurableBoundPow hEb2)).symm]
    have hI : Integrable (fun p => ∫ ω, (centerEval P E p ω)^2 ∂P) Λ.totalVariation :=
      (integrableBound (μ := Λ.totalVariation.prod P) (hmE.pow_const _) (measurableBoundPow hEb2)).integral_prod_left
    have h := integral_mono_ae hI (integrable_const Q)
      (hQ.mono (fun p hp => (hC p).trans hp))
    simpa only [integral_const, smul_eq_mul, m] using h
  have hsplit (ω : Ω) : signedIntegral Λ (fun p => centerEval P F p ω) =
      signedIntegral Λ (fun p => centerEval P G p ω) +
        signedIntegral Λ (fun p => centerEval P E p ω) := by
    have hp (p : L) : centerEval P F p ω = centerEval P G p ω + centerEval P E p ω := by
      unfold centerEval
      have hFi : Integrable (fun u => F (p,u)) P :=
        integrableBound (hF.comp (measurable_const.prodMk measurable_id)) (fun u => hFb (p,u))
      have hGi : Integrable (fun u => G (p,u)) P :=
        integrableBound (hG.comp (measurable_const.prodMk measurable_id)) (fun u => hGb (p,u))
      simp only [E]
      rw [integral_sub hFi hGi]
      ring
    simp_rw [hp, signedIntegral]
    have hi (μ : Measure L) [IsFiniteMeasure μ] :
        Integrable (fun p => centerEval P G p ω) μ ∧
          Integrable (fun p => centerEval P E p ω) μ :=
      ⟨integrableBound ((centerEval_measurable hG).comp (measurable_id.prodMk measurable_const))
        (fun p => centerEval_bound (P := P) hG hGb p ω),
        integrableBound ((centerEval_measurable hE).comp (measurable_id.prodMk measurable_const))
          (fun p => centerEval_bound (P := P) hE hEb p ω)⟩
    have hpos := hi Λ.toJordanDecomposition.posPart
    have hneg := hi Λ.toJordanDecomposition.negPart
    rw [integral_add hpos.1 hpos.2, integral_add hneg.1 hneg.2]
    ring
  have hIsq {J : L × Ω → ℝ} (hJ : Measurable J) {d : ℝ} (hJb : ∀ p, |J p| ≤ d) :
      Integrable (fun ω => (signedIntegral Λ (fun p => centerEval P J p ω))^2) P := by
    have hj := centerEval_measurable (P := P) hJ
    have hB := fun p : L × Ω => centerEval_bound (P := P) hJ hJb p.1 p.2
    have hh (μ : Measure L) [IsFiniteMeasure μ] :
        Measurable (fun ω => ∫ p, centerEval P J p ω ∂μ) ∧
          ∀ ω, |∫ p, centerEval P J p ω ∂μ| ≤ μ.real univ * (2*d) := by
      refine ⟨(hj.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable, fun ω => ?_⟩
      have hi : Integrable (fun p => centerEval P J p ω) μ :=
        integrableBound (hj.comp (measurable_id.prodMk measurable_const)) (fun p => hB (p,ω))
      exact abs_integral_le_integral_abs.trans (by
        simpa only [integral_const, smul_eq_mul] using
          integral_mono hi.abs (integrable_const (2*d)) (fun p => hB (p,ω)))
    have hpos := hh Λ.toJordanDecomposition.posPart
    have hneg := hh Λ.toJordanDecomposition.negPart
    apply integrableBound ((hpos.1.sub hneg.1).pow_const _)
    exact measurableBoundPow (fun ω => (abs_sub _ _).trans (add_le_add (hpos.2 ω) (hneg.2 ω)))
  have hIE := hIsq hE hEb
  have hIG := hIsq hG hGb
  have hIW : Integrable W P :=
    (integrableBound (μ := Λ.totalVariation.prod P) ((centerEval_measurable (P := P) hE).pow_const _)
      (measurableBoundPow fun p : L × Ω => centerEval_bound (P := P) hE hEb p.1 p.2)).integral_prod_right
  have hS : (∫ ω, (signedIntegral Λ (fun p => centerEval P E p ω))^2 ∂P) ≤ m^2 * Q := by
    have h := integral_mono hIE (hIW.const_mul m) (fun ω =>
      signed_sq_le Λ ((centerEval_measurable hE).comp (measurable_id.prodMk measurable_const))
        (fun p => centerEval_bound (P := P) hE hEb p ω))
    rw [integral_const_mul] at h
    exact h.trans (by simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left hW hm)
  calc
    _ ≤ ∫ ω, (2 * (signedIntegral Λ (fun p => centerEval P G p ω))^2 +
      2 * (signedIntegral Λ (fun p => centerEval P E p ω))^2) ∂P := by
        apply integral_mono (hIsq hF hFb) ((hIG.const_mul 2).add (hIE.const_mul 2))
        intro ω
        dsimp only [Pi.add_apply]
        rw [hsplit]
        nlinarith [sq_nonneg (signedIntegral Λ (fun p => centerEval P G p ω) -
          signedIntegral Λ (fun p => centerEval P E p ω))]
    _ ≤ _ := by
      rw [integral_add (hIG.const_mul 2) (hIE.const_mul 2), integral_const_mul, integral_const_mul]
      linarith only [hS]

private theorem gradient_band (hgrad : PinnedGradientEnergyTwoSlotGradientPriceStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hK : SectionFive D K tag)
    (i : ℕ) (C : ℝ) (hC : 0 ≤ C) (Λ : SignedMeasure (Level × Level)) (a : ℝ≥0)
    (Ψ : (Level × Level) × (ℝ × ℝ) → ℝ) (hΨ : AnchoredBinaryTest Λ a Ψ)
    (h₁ : Λ.totalVariation.map Prod.fst ≤ ENNReal.ofReal C • (freeMeasure D).restrict (cdfBand D i))
    (h₂ : Λ.totalVariation.map Prod.snd ≤ ENNReal.ofReal C • (freeMeasure D).restrict (cdfBand D i)) :
    ∃ Ψ₀ : (Level × Level) × (ℝ × ℝ) → ℝ,
      Measurable Ψ₀ ∧ AnchoredBinaryTest Λ a Ψ₀ ∧ (∀ p, Ψ₀ (p,(0,0)) = 0) ∧
      (∀ᵐ p ∂Λ.totalVariation, ∀ x y : ℝ, Ψ₀ (p,(x,y)) = Ψ (p,(x,y)) - Ψ (p,(0,0))) ∧
      (∫ z, (signedIntegral Λ (fun p => centerEval (physicalLaw D)
        (fun u => Ψ₀ (u.1, (plantedPinArgument D u.1.1 u.2, plantedPinArgument D u.1.2 u.2))) p z))^2
        ∂physicalLaw D) ≤
        64 * C * (a : ℝ)^2 * Λ.totalVariation.real univ /
          (clockMass D.N D.β D.ρ * bandValue D.s i) := by
  let μ := freeMeasure D
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  have hv : 0 < v := by unfold v bandValue; exact mul_pos (by positivity) D.floorRange.1
  have hρ := rhoPositive hK
  have hM : 0 < M := by
    have hN : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
    unfold M clockMass fieldSpeed
    exact mul_pos hN (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)
  let r₁ := fun q => ((Λ.totalVariation.map Prod.fst).rnDeriv μ q).toReal
  let r₂ := fun q => ((Λ.totalVariation.map Prod.snd).rnDeriv μ q).toReal
  let r := fun q => r₁ q + r₂ q
  obtain ⟨hac₁, hr₁⟩ := bandDensity (cdfBand_measurable D i) hC h₁
  obtain ⟨hac₂, hr₂⟩ := bandDensity (cdfBand_measurable D i) hC h₂
  have hm : Measurable r :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal).add ((Measure.measurable_rnDeriv _ _).ennreal_toReal)
  have hr : ∀ᵐ q ∂μ, 0 ≤ r q ∧ r q ≤ 2*C ∧ (q ∉ cdfBand D i → r q = 0) := by
    filter_upwards [hr₁, hr₂] with q hq₁ hq₂
    exact ⟨add_nonneg hq₁.1 hq₂.1, by linarith only [hq₁.2.1, hq₂.2.1],
      fun hq => by change r₁ q + r₂ q = 0; rw [show r₁ q = 0 from hq₁.2.2 hq, show r₂ q = 0 from hq₂.2.2 hq, add_zero]⟩
  have hlp : MemLp r 2 μ :=
    MemLp.of_bound hm.aestronglyMeasurable (2*C)
      (hr.mono (fun q hq => by simpa only [Real.norm_eq_abs, abs_of_nonneg hq.1] using hq.2.1))
  have hslots : ∀ slot ∈ [Prod.fst, Prod.snd],
      Measurable (slot : Level × Level → Level) ∧ Λ.totalVariation.map slot ≪ μ := by
    intro slot hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨measurable_fst, hac₁⟩
    · exact ⟨measurable_snd, hac₂⟩
  have hspl : (fun q => ([Prod.fst, Prod.snd].map (fun slot : Level × Level → Level =>
        ((Λ.totalVariation.map slot).rnDeriv μ q).toReal)).sum) = r := by
    funext q
    simp [r, r₁, r₂]
  have hLp : MemLp (fun q => ([Prod.fst, Prod.snd].map (fun slot : Level × Level → Level =>
        ((Λ.totalVariation.map slot).rnDeriv μ q).toReal)).sum) 2 μ := hspl.symm ▸ hlp
  have hg : PlantedGradientPriceStatement (Level × Level) [Prod.fst, Prod.snd] := hgrad
  obtain ⟨Ψ₀, hm₀, hΨ₀, hz₀, he₀, hsq, hprice⟩ := hg D hK.2.1 hρ Λ a Ψ hΨ hslots hLp
  refine ⟨Ψ₀, hm₀, hΨ₀, hz₀, he₀, ?_⟩
  have hrI : (∫ q, r q ∂μ) = 2 * Λ.totalVariation.real univ := by
    have hi₁ : Integrable r₁ μ := Measure.integrable_toReal_rnDeriv
    have hi₂ : Integrable r₂ μ := Measure.integrable_toReal_rnDeriv
    rw [show (∫ q, r q ∂μ) = ∫ q, r₁ q + r₂ q ∂μ from rfl, integral_add hi₁ hi₂]
    rw [show (∫ q, r₁ q ∂μ) = (Λ.totalVariation.map Prod.fst).real univ from Measure.integral_toReal_rnDeriv hac₁,
      show (∫ q, r₂ q ∂μ) = (Λ.totalVariation.map Prod.snd).real univ from Measure.integral_toReal_rnDeriv hac₂]
    simp only [Measure.real, Measure.map_apply measurable_fst MeasurableSet.univ,
      Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, two_mul]
  have hfa : ∀ᵐ q ∂μ, 0 ≤ r q ^ 2 / cdf D q ∧ r q ^ 2 / cdf D q ≤ (2*C / v) * r q := by
    filter_upwards [hr] with q hq
    by_cases hqb : q ∈ cdfBand D i
    · have hc := hqb.2.1
      refine ⟨div_nonneg (sq_nonneg _) (hv.le.trans hc), ?_⟩
      calc
        _ ≤ r q ^ 2 / v := div_le_div_of_nonneg_left (sq_nonneg _) hv hc
        _ ≤ (2*C*r q)/v := div_le_div_of_nonneg_right
          (by nlinarith only [mul_le_mul_of_nonneg_left hq.2.1 hq.1]) hv.le
        _ = _ := by ring
    · simp [hq.2.2 hqb]
  have hfi : Integrable (fun q => r q ^ 2 / cdf D q) μ := by
    have hcdf : Measurable (fun q : Level => cdf D q) :=
      (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
    apply ((hlp.integrable (by norm_num)).const_mul (2*C/v)).mono'
      ((hm.pow_const 2).div hcdf).aestronglyMeasurable
    filter_upwards [hfa] with q hq
    change ‖r q ^ 2 / cdf D q‖ ≤ (2*C/v)*r q
    rw [Real.norm_eq_abs, abs_of_nonneg hq.1]
    exact hq.2
  have hbound : (∫ q, r q ^ 2 / cdf D q ∂μ) ≤ (2*C/v) * (2 * Λ.totalVariation.real univ) := by
    have hi := integral_mono_ae hfi ((hlp.integrable (by norm_num)).const_mul (2*C/v)) (hfa.mono (fun _ hq => hq.2))
    rwa [integral_const_mul, hrI] at hi
  specialize hprice K tag hK
  have hp := hsq.trans hprice
  change (∫ z, (signedIntegral Λ (fun p => centerEval (physicalLaw D)
    (fun u => Ψ₀ (u.1, (plantedPinArgument D u.1.1 u.2, plantedPinArgument D u.1.2 u.2))) p z))^2
    ∂physicalLaw D) ≤ (16*(a : ℝ)^2/M) *
      (∫ q, (([Prod.fst, Prod.snd].map (fun slot : Level × Level → Level =>
        ((Λ.totalVariation.map slot).rnDeriv μ q).toReal)).sum)^2 / cdf D q ∂μ) at hp
  simp_rw [show ∀ q, ([Prod.fst, Prod.snd].map (fun slot : Level × Level → Level =>
        ((Λ.totalVariation.map slot).rnDeriv μ q).toReal)).sum = r q from congrFun hspl] at hp
  refine hp.trans ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_)
  change (16 * (a : ℝ)^2 / M) * (2 * C / v * (2 * Λ.totalVariation.real univ)) =
    64 * C * (a : ℝ)^2 * Λ.totalVariation.real univ / (M * v)
  ring

private theorem occurrence_sum {n : ℕ} (Λ : Fin n → SignedMeasure (Level × Level)) :
    occurrenceVariation (List.ofFn Λ) = ∑ j, (Λ j).totalVariation := by
  simp [occurrenceVariation, List.map_ofFn, List.sum_ofFn]

private theorem occurrence_part {n : ℕ} (Λ : Fin n → SignedMeasure (Level × Level)) (j : Fin n) :
    (Λ j).totalVariation ≤ occurrenceVariation (List.ofFn Λ) := by
  rw [occurrence_sum]
  exact Finset.single_le_sum (f := fun k : Fin n => (Λ k).totalVariation) (fun k _ => bot_le) (Finset.mem_univ j)

private theorem occurrence_mass_sum {n : ℕ} (Λ : Fin n → SignedMeasure (Level × Level)) :
    (occurrenceVariation (List.ofFn Λ)).real univ = ∑ j, (Λ j).totalVariation.real univ := by
  rw [occurrence_sum, Measure.real, Measure.finsetSum_apply]
  rw [ENNReal.toReal_sum (fun j _ => measure_ne_top (Λ j).totalVariation univ)]
  rfl

private theorem occurrence_mass_le {D : Trial} {i n : ℕ} {C : ℝ}
    (hC : 0 ≤ C) {Λ : Fin n → SignedMeasure (Level × Level)}
    (hdom : OccurrenceBounds D i C (List.ofFn Λ)) :
    (occurrenceVariation (List.ofFn Λ)).real univ ≤ 2 * C * bandValue D.s i := by
  have h := hdom.1 univ
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, Measure.smul_apply] at h
  have hle := cdfBand_mass D i
  have hm : ENNReal.ofReal C * (freeMeasure D).restrict (cdfBand D i) univ ≤
      ENNReal.ofReal C * ENNReal.ofReal (2 * bandValue D.s i) := by gcongr
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (h.trans hm)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (show 0 ≤ 2 * bandValue D.s i from
      mul_nonneg (by norm_num) (mul_nonneg (by positivity) D.floorRange.1.le))]
  ring

private theorem anchored_bound {L : Type} [MeasurableSpace L] {μ : Measure L}
    {a : ℝ≥0} {Ψ : L × (ℝ × ℝ) → ℝ} (h : AnchoredPinTest μ a Ψ)
    (h₀ : ∀ p, Ψ (p,(0,0)) = 0) (p : L) (x y : ℝ) (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    |Ψ (p,(x,y))| ≤ 8*(a : ℝ) := by
  have hh := anchored_lip h p x y 0 0
  simp only [h₀ p, sub_zero] at hh
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left (add_le_add hx hy) a.coe_nonneg])

private theorem two_slot_error {L Ω : Type} [MeasurableSpace L] [MeasurableSpace Ω]
    {μ : Measure L} {P : Measure Ω} [IsFiniteMeasure P] {a : ℝ≥0}
    {Ψ : L × (ℝ × ℝ) → ℝ} (h : AnchoredPinTest μ a Ψ) (hΨ : Measurable Ψ)
    (p : L) {x y x' y' : Ω → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hx' : Measurable x') (hy' : Measurable y')
    (hxb : ∀ ω, |x ω| ≤ 4) (hyb : ∀ ω, |y ω| ≤ 4)
    (hxb' : ∀ ω, |x' ω| ≤ 4) (hyb' : ∀ ω, |y' ω| ≤ 4) :
    (∫ ω, (Ψ (p,(x ω,y ω))-Ψ (p,(x' ω,y' ω)))^2 ∂P) ≤
      2 * (a : ℝ)^2 * ((∫ ω, (x ω-x' ω)^2 ∂P) + ∫ ω, (y ω-y' ω)^2 ∂P) := by
  let X := fun ω => x ω - x' ω
  let Y := fun ω => y ω - y' ω
  let F := fun ω => Ψ (p,(x ω,y ω)) - Ψ (p,(x' ω,y' ω))
  have hXm : Measurable X := hx.sub hx'
  have hYm : Measurable Y := hy.sub hy'
  have hFm : Measurable F := (hΨ.comp (measurable_const.prodMk (hx.prodMk hy))).sub
    (hΨ.comp (measurable_const.prodMk (hx'.prodMk hy')))
  have hX (ω : Ω) : |X ω| ≤ 8 := (abs_sub _ _).trans (by linarith [hxb ω, hxb' ω])
  have hY (ω : Ω) : |Y ω| ≤ 8 := (abs_sub _ _).trans (by linarith [hyb ω, hyb' ω])
  have hLip (ω : Ω) : |F ω| ≤ (a : ℝ) * (|X ω| + |Y ω|) := anchored_lip h _ _ _ _ _
  have hFb (ω : Ω) : |F ω| ≤ 16 * (a : ℝ) := (hLip ω).trans (by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add (hX ω) (hY ω)) a.coe_nonneg])
  have hXi : Integrable (fun ω => X ω ^ 2) P :=
    integrableBound (hXm.pow_const _) (measurableBoundPow hX)
  have hYi : Integrable (fun ω => Y ω ^ 2) P :=
    integrableBound (hYm.pow_const _) (measurableBoundPow hY)
  change (∫ ω, F ω ^ 2 ∂P) ≤ 2*(a : ℝ)^2*((∫ ω, X ω ^ 2 ∂P) + ∫ ω, Y ω ^ 2 ∂P)
  rw [← integral_add hXi hYi, ← integral_const_mul]
  apply integral_mono (integrableBound (hFm.pow_const _) (measurableBoundPow hFb))
    ((hXi.add hYi).const_mul _)
  intro ω
  change F ω ^ 2 ≤ 2*(a : ℝ)^2*(X ω ^ 2 + Y ω ^ 2)
  calc
    _ ≤ ((a : ℝ) * (|X ω| + |Y ω|))^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hLip ω) 2
    _ ≤ _ := by
      have hsq : (|X ω|+|Y ω|)^2 ≤ 2*(X ω ^ 2+Y ω ^ 2) := by
        nlinarith only [sq_nonneg (|X ω|-|Y ω|), sq_abs (X ω), sq_abs (Y ω)]
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by ring)

private theorem square_pushforward {L Ω Z : Type} [MeasurableSpace L] [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsFiniteMeasure μ]
    (Λ : SignedMeasure L) {sample : Ω → Z} (hs : Measurable sample) (hlaw : P.map sample = μ)
    {G : L × Ω → ℝ} {V : L × Z → ℝ} (hG : Measurable G) (hV : Measurable V)
    {c : ℝ} (hGb : ∀ u, |G u| ≤ c) (offset : L → ℝ)
    (he : ∀ᵐ p ∂Λ.totalVariation, ∀ ω, V (p,sample ω) = G (p,ω) - offset p) :
    (∫ ω, (signedIntegral Λ (fun p => centerEval P G p ω))^2 ∂P) =
      ∫ z, (signedIntegral Λ (fun p => centerEval μ V p z))^2 ∂μ := by
  have hcenter (ω : Ω) : signedIntegral Λ (fun p => centerEval P G p ω) =
      signedIntegral Λ (fun p => centerEval μ V p (sample ω)) := by
    apply signedCongr
    filter_upwards [he] with p hp
    have hI : Integrable (fun u => G (p,u)) P :=
      integrableBound (hG.comp (measurable_const.prodMk measurable_id)) (fun u => hGb (p,u))
    have hM : Measurable (fun z => V (p,z)) := hV.comp (measurable_const.prodMk measurable_id)
    unfold centerEval
    rw [← hlaw, integral_map hs.aemeasurable hM.aestronglyMeasurable]
    simp_rw [hp]
    rw [integral_sub hI (integrable_const _), integral_const, probReal_univ, one_smul]
    ring
  have hf (ν : Measure L) [IsFiniteMeasure ν] :
      Measurable (fun z => ∫ p, centerEval μ V p z ∂ν) :=
    ((centerEval_measurable hV).stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
  let W := fun z => (signedIntegral Λ (fun p => centerEval μ V p z))^2
  have hm : Measurable W :=
    ((hf Λ.toJordanDecomposition.posPart).sub (hf Λ.toJordanDecomposition.negPart)).pow_const _
  simp_rw [hcenter]
  exact (integral_map hs.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by rw [hlaw])

private theorem pinEval_measurable {Z : Type} [MeasurableSpace Z]
    {Ψ : (Level × Level) × (ℝ × ℝ) → ℝ} (hΨ : Measurable Ψ)
    {X Y : Level × Z → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun u : (Level × Level) × Z => Ψ (u.1, (X (u.1.1,u.2), Y (u.1.2,u.2)))) := by
  have h₁ : Measurable (fun u : (Level × Level) × Z => (u.1.1,u.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have h₂ : Measurable (fun u : (Level × Level) × Z => (u.1.2,u.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  exact hΨ.comp (measurable_fst.prodMk ((hX.comp h₁).prodMk (hY.comp h₂)))

private theorem localized_occurrence
    (hgrad : PinnedGradientEnergyTwoSlotGradientPriceStatement)
    {D : Trial} (K : Constants D.β) (tag : TrialClass) (hK : SectionFive D K tag)
    (i : ℕ) {C Q : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ q ∈ freeSupport D, q ∈ cdfBand D i →
      longitudinal D q + physicalThermalSquare D q ≤ Q)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {sample : Ω → Sample D} (hs : Measurable sample) (hlaw : P.map sample = physicalLaw D)
    (A B : BinaryPinInput D Ω) (Λ : SignedMeasure (Level × Level)) (a : ℝ≥0)
    (Ψ : (Level × Level) × (ℝ × ℝ) → ℝ) (hΨ : AnchoredBinaryTest Λ a Ψ)
    (h₁ : Λ.totalVariation.map Prod.fst ≤ ENNReal.ofReal C • (freeMeasure D).restrict (cdfBand D i))
    (h₂ : Λ.totalVariation.map Prod.snd ≤ ENNReal.ofReal C • (freeMeasure D).restrict (cdfBand D i))
    (hA : A.IsGenuine P sample (Λ.totalVariation.map Prod.fst))
    (hB : B.IsGenuine P sample (Λ.totalVariation.map Prod.snd)) :
    ∃ Ψ₀ : (Level × Level) × (ℝ × ℝ) → ℝ,
      (Measurable Ψ₀ ∧ AnchoredBinaryTest Λ a Ψ₀ ∧ (∀ p, Ψ₀ (p,(0,0)) = 0) ∧
        (∀ᵐ p ∂Λ.totalVariation, ∀ x y : ℝ, Ψ₀ (p,(x,y)) = Ψ (p,(x,y)) - Ψ (p,(0,0)))) ∧
      (∫ ω, (signedIntegral Λ (fun p => centeredBinaryPinTest P (A.value sample)
        (B.value sample) Ψ₀ p ω))^2 ∂P) ≤
      2 * (64 * C * (a : ℝ)^2 * Λ.totalVariation.real univ /
        (clockMass D.N D.β D.ρ * bandValue D.s i)) +
        2 * (Λ.totalVariation.real univ)^2 * (32*(a : ℝ)^2*Q) := by
  obtain ⟨Ψ₀, hΨm, hΨa, hΨz, hΨeq, _⟩ := gradient_band hgrad D K tag hK i C hC Λ a Ψ hΨ h₁ h₂
  refine ⟨Ψ₀, ⟨hΨm, hΨa, hΨz, hΨeq⟩, ?_⟩
  let Φ := fun u : (Level × Level) × (ℝ × ℝ) => Ψ₀
    (u.1, (slotTransform A u.1.1 u.2.1, slotTransform B u.1.2 u.2.2))
  have hΦm : Measurable Φ := hΨm.comp (measurable_fst.prodMk
    (((slotTransform_measurable A).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
     ((slotTransform_measurable B).comp (measurable_fst.snd.prodMk measurable_snd.snd))))
  have hΦ : AnchoredBinaryTest Λ a Φ := by
    apply measurable_anchored hΦm
    · intro p y
      simpa only [Φ, mul_one, Function.comp_def] using
        (hΨa.1 p (slotTransform B p.2 y)).comp (slotTransform_lip A p.1)
    · intro p x
      simpa only [Φ, mul_one, Function.comp_def] using
        (hΨa.2.1 p (slotTransform A p.1 x)).comp (slotTransform_lip B p.2)
  obtain ⟨Φ₀, hm₀, ha₀, hz₀, he₀, hgrad₀⟩ := gradient_band hgrad D K tag hK i C hC Λ a Φ hΦ h₁ h₂
  let F := fun u : (Level × Level) × Ω =>
    Ψ₀ (u.1,(A.value sample (u.1.1,u.2), B.value sample (u.1.2,u.2)))
  let H := fun (p : Level) (ω : Ω) => plantedPinArgument D p (sample ω)
  let G := fun u : (Level × Level) × Ω => Φ (u.1,(H u.1.1 u.2, H u.1.2 u.2))
  let V := fun u : (Level × Level) × Sample D => Φ₀
    (u.1,(plantedPinArgument D u.1.1 u.2, plantedPinArgument D u.1.2 u.2))
  have hV : Measurable V := by
    dsimp only [V]
    exact pinEval_measurable hm₀ (plant_measurable D) (plant_measurable D)
  have hF : Measurable F := by
    dsimp only [F]
    exact pinEval_measurable hΨm hA.1 hB.1
  have hPair : Measurable (fun u : Level × Ω => (u.1,sample u.2)) :=
    measurable_fst.prodMk (hs.comp measurable_snd)
  have hH : Measurable (fun u : Level × Ω => H u.1 u.2) := by
    simpa only [H, Function.comp_def] using (plant_measurable D).comp hPair
  have hG : Measurable G := by
    dsimp only [G]
    exact pinEval_measurable hΦm hH hH
  have hFb (u : (Level × Level) × Ω) : |F u| ≤ 8*(a : ℝ) :=
    anchored_bound hΨa hΨz _ _ _ (input_bound A sample _) (input_bound B sample _)
  have hGb (u : (Level × Level) × Ω) : |G u| ≤ 8*(a : ℝ) :=
    anchored_bound hΨa hΨz _ _ _ (slotTransform_bound A _ _) (slotTransform_bound B _ _)
  have hgPrice :
      (∫ ω, (signedIntegral Λ (fun p => centerEval P G p ω))^2 ∂P) ≤
        64 * C * (a : ℝ)^2 * Λ.totalVariation.real univ /
          (clockMass D.N D.β D.ρ * bandValue D.s i) := by
    rw [square_pushforward Λ hs hlaw hG hV hGb (fun p => Φ (p,(0,0)))
      (he₀.mono (fun p hp ω => hp _ _))]
    exact hgrad₀
  have haS := slot_error hs hlaw A hA
  have hbS := slot_error hs hlaw B hB
  have hadom (slot : Level × Level → Level)
      (hle : Λ.totalVariation.map slot ≤ ENNReal.ofReal C • (freeMeasure D).restrict (cdfBand D i)) :
      ∀ᵐ q ∂(Λ.totalVariation.map slot), q ∈ freeSupport D ∧ q ∈ cdfBand D i := by
    have hac : Λ.totalVariation.map slot ≪ (freeMeasure D).restrict (cdfBand D i) := by
      intro s h
      exact le_antisymm ((hle s).trans_eq (by simp [Measure.smul_apply, h])) bot_le
    apply hac.ae_le
    have hband : ∀ᵐ q ∂(freeMeasure D).restrict (cdfBand D i), q ∈ cdfBand D i :=
      ae_restrict_mem (cdfBand_measurable D i)
    have hsupp : ∀ᵐ q ∂(freeMeasure D).restrict (cdfBand D i), q ∈ freeSupport D :=
      ae_restrict_of_ae (Measure.support_mem_ae (μ := freeMeasure D))
    exact hsupp.and hband
  have haP := (measurable_fst.measurePreserving Λ.totalVariation).quasiMeasurePreserving.ae
    (haS.and (hadom Prod.fst h₁))
  have hbP := (measurable_snd.measurePreserving Λ.totalVariation).quasiMeasurePreserving.ae
    (hbS.and (hadom Prod.snd h₂))
  have hdiff : ∀ᵐ p ∂Λ.totalVariation, (∫ ω, (F (p,ω)-G (p,ω))^2 ∂P) ≤ 32*(a : ℝ)^2*Q := by
    filter_upwards [haP, hbP] with p hAp hBp
    let XA := fun ω => A.value sample (p.1,ω)
    let XB := fun ω => B.value sample (p.2,ω)
    let YA := fun ω => slotTransform A p.1 (H p.1 ω)
    let YB := fun ω => slotTransform B p.2 (H p.2 ω)
    have hXA : Measurable XA := hA.1.comp (measurable_const.prodMk measurable_id)
    have hXB : Measurable XB := hB.1.comp (measurable_const.prodMk measurable_id)
    have hYA : Measurable YA := (slotTransform_measurable A).comp (measurable_const.prodMk
        (hH.comp (measurable_const.prodMk measurable_id)))
    have hYB : Measurable YB := (slotTransform_measurable B).comp (measurable_const.prodMk
        (hH.comp (measurable_const.prodMk measurable_id)))
    have hEaQ : (∫ ω, (XA ω - YA ω) ^ 2 ∂P) ≤ 8*Q :=
      hAp.1.trans (mul_le_mul_of_nonneg_left (hQ _ hAp.2.1 hAp.2.2) (by norm_num))
    have hEbQ : (∫ ω, (XB ω - YB ω) ^ 2 ∂P) ≤ 8*Q :=
      hBp.1.trans (mul_le_mul_of_nonneg_left (hQ _ hBp.2.1 hBp.2.2) (by norm_num))
    exact (two_slot_error (P := P) hΨa hΨm p hXA hXB hYA hYB
      (fun _ => input_bound A sample _) (fun _ => input_bound B sample _)
      (fun _ => slotTransform_bound A _ _) (fun _ => slotTransform_bound B _ _)).trans
        ((mul_le_mul_of_nonneg_left (add_le_add hEaQ hEbQ) (by positivity)).trans_eq (by ring))
  exact (transfer_square Λ hF hG hFb hGb hdiff).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hgPrice (by norm_num)) _)

private theorem genuine_mono {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {sample : Ω → Sample D} {A : BinaryPinInput D Ω}
    {μ ν : Measure Level} (h : μ ≤ ν) (hA : A.IsGenuine P sample ν) :
    A.IsGenuine P sample μ := by
  refine ⟨hA.1, ?_⟩
  cases A with
  | self => trivial
  | prefixClip => trivial
  | rawClip pair =>
    exact ⟨hA.2.1, ae_mono h hA.2.2⟩

private theorem localized_from_moment
    (hmoment : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      SectionFive D K tag → MomentTrial D)
    (ht : BandThermalTraceStatement) (hg : PinnedGradientEnergyStatement) : LocalizedPinStatement := by
  classical
  intro β hβ Cdom hdom
  obtain ⟨Bth, hBth, hTh⟩ := ht.2 β (by linarith)
  refine ⟨128*Cdom*(1+Bth), Bth, by positivity, hBth.le, ?_⟩
  intro D K tag hD _ hK i n Λ a Ψ _ hΛ hΨ Ω _ P sample hs hlaw A B hA hB
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let Lg := logSize D.N ^ Bth
  let Q := Bth*Lg/(M*v^2)
  let b := (occurrenceVariation (List.ofFn Λ)).real univ
  let bj := fun j => (Λ j).totalVariation.real univ
  have hv : 0 < v := mul_pos (by positivity) D.floorRange.1
  have hM : 0 < M := by
    have hN : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
    unfold M clockMass fieldSpeed
    exact mul_pos hN (mul_pos (sq_pos_of_pos D.positiveBeta) (rhoPositive hK))
  have hLog : 1 ≤ Lg := Real.one_le_rpow
    (by
      unfold logSize
      have hN : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by linarith)]) hBth.le
  have hTb : ∀ q ∈ freeSupport D, q ∈ cdfBand D i →
      longitudinal D q + physicalThermalSquare D q ≤ Q := by
    intro q hq hqb
    have hh := (hTh D hD (hmoment D K tag hK)).1 q hq
    exact hh.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hqb.2.1 2) hM.le))
  have hb : b ≤ 2 * Cdom * v := occurrence_mass_le hdom.le hΛ
  have hbj (j : Fin n) : bj j ≤ 2 * Cdom * v := by
    have hle := occurrence_part Λ j univ
    apply (ENNReal.toReal_mono ?_ hle).trans hb
    rw [occurrence_sum]
    exact measure_ne_top _ _
  have hper (j : Fin n) := by
    have h₁ := Measure.map_mono (occurrence_part Λ j) (measurable_fst : Measurable (Prod.fst : Level × Level → Level))
    have h₂ := Measure.map_mono (occurrence_part Λ j) (measurable_snd : Measurable (Prod.snd : Level × Level → Level))
    exact localized_occurrence hg.2 K tag hK i hdom.le hTb hs hlaw A B (Λ j) a (Ψ j) (hΨ j)
      (h₁.trans hΛ.1) (h₂.trans hΛ.2)
      (genuine_mono h₁ hA) (genuine_mono h₂ hB)
  choose Ψ₀ hrep hj using hper
  refine ⟨Ψ₀, hrep, ?_⟩
  let price := 128*Cdom*(1+Bth)*Lg*(a : ℝ)^2
  change (∑ j, _) ≤ price*b/(M*v) ∧ (∑ j, _) ≤ price*(2*Cdom)/M ∧
    ∀ Θ : ℝ, 0 ≤ Θ → b ≤ Cdom*v*Θ → (∑ j, _) ≤ price*Cdom*Θ/M
  have hmass : (∑ j, bj j) = b := (occurrence_mass_sum Λ).symm
  have hp : 0 ≤ price := by positivity
  have hOne : (∑ j : Fin n, ∫ ω, (signedIntegral (Λ j)
      (fun p => centeredBinaryPinTest (P : Measure Ω) (A.value sample) (B.value sample) (Ψ₀ j) p ω))^2
      ∂(P : Measure Ω)) ≤ price*b/(M*v) := by
    rw [← hmass, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    have hmj : 0 ≤ bj j := ENNReal.toReal_nonneg
    have hcoeff : 0 ≤ 64*(a : ℝ)^2*bj j*Bth*Lg/(M*v^2) := by positivity
    have hErr : 2*(bj j)^2*(32*(a : ℝ)^2*Q) ≤
        128*Cdom*Bth*Lg*(a : ℝ)^2*bj j/(M*v) := by
      calc
        _ = (64*(a : ℝ)^2*bj j*Bth*Lg/(M*v^2))*bj j := by unfold Q; ring
        _ ≤ (64*(a : ℝ)^2*bj j*Bth*Lg/(M*v^2))*(2*Cdom*v) :=
          mul_le_mul_of_nonneg_left (hbj j) hcoeff
        _ = _ := by
          field_simp [hM.ne', hv.ne']
          ring
    have hscale : 128*Cdom * (a : ℝ)^2 * bj j/(M*v) ≤
        128*Cdom * Lg * (a : ℝ)^2 * bj j/(M*v) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := mul_le_mul_of_nonneg_right hLog (show 0 ≤ 128*Cdom*(a : ℝ)^2*bj j by positivity)
      nlinarith only [h]
    have hcost : 2 * (64 * Cdom * (a : ℝ)^2 * bj j / (M*v)) +
        2*(bj j)^2*(32*(a : ℝ)^2*Q) ≤ price*bj j/(M*v) := by
      calc
        _ ≤ 128*Cdom*(a : ℝ)^2*bj j/(M*v) +
          128*Cdom*Bth*Lg*(a : ℝ)^2*bj j/(M*v) := by
            convert add_le_add_left hErr (128*Cdom*(a : ℝ)^2*bj j/(M*v)) using 1 <;> ring
        _ ≤ _ := (add_le_add_left hscale _).trans_eq (by unfold price; ring)
    exact (hj j).trans hcost
  refine ⟨hOne, hOne.trans ?_, fun Θ _ hΘ => hOne.trans ?_⟩
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp) (by positivity)).trans_eq
      (by field_simp [hM.ne', hv.ne'])
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΘ hp) (by positivity)).trans_eq
      (by field_simp [hM.ne', hv.ne'])

private def rankCost (s : ℝ) (C : ℝ → ℝ) (f : ℝ → Level) : ℝ :=
  ∫ w, ((f w : ℝ) - C w)^2 ∂freeRanks s

private theorem rankCostI {s : ℝ} {C : ℝ → ℝ} (hC : Measurable C)
    (hCb : ∀ w, C w ∈ Icc (0 : ℝ) 1) {f : ℝ → Level} (hf : Measurable f) :
    Integrable (fun w => ((f w : ℝ) - C w)^2) (freeRanks s) :=
  integrableBound (((measurable_subtype_coe.comp hf).sub hC).pow_const _)
    (measurableBoundPow (c := 1) (fun w => by
      rw [abs_le]
      exact ⟨by linarith [(f w).property.1, (hCb w).2], by linarith [(f w).property.2, (hCb w).1]⟩))

private theorem quantile_threshold (μ : Paper.ParisiMeasure) {s w x : ℝ} (hs : 0 ≤ s)
    (hw : w ∈ Ioo 0 (1-s)) (hx : x ∈ Icc (0 : ℝ) 1) :
    (parisiFreeQuantile μ s w : ℝ) ≤ x ↔ w ≤ Paper.parisiCDF μ x-s := by
  have hu : s+w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  change (parisiOverlapQuantile μ (s+w) : ℝ) ≤ x ↔ _
  rw [show (parisiOverlapQuantile μ (s+w) : ℝ) ≤ x ↔
      quantileLevel (s+w) ≤ Paper.parisiCDF μ x from parisiQuantile_le_iff μ _ _ hx,
    quantileLevel_eq hu]
  constructor <;> intro h <;> linarith

private theorem rankCost_mix_le (μ : Paper.ParisiMeasure) {s : ℝ} (hs : 0 ≤ s)
    (C : ℝ → ℝ) (hC : Monotone C) (hCb : ∀ w, C w ∈ Icc (0 : ℝ) 1)
    (f g : ℝ → Level) (hf : Measurable f) (hg : Measurable g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hmap : parisiFreeMeasure μ s =
      ENNReal.ofReal (1-t) • (freeRanks s).map f + ENNReal.ofReal t • (freeRanks s).map g) :
    rankCost s C (parisiFreeQuantile μ s) ≤ (1-t)*rankCost s C f + t*rankCost s C g := by
  let ν := freeRanks s
  let Q := parisiFreeQuantile μ s
  let d := fun x => C (Paper.parisiCDF μ x - s)
  have hQ : Measurable Q := parisiFreeQuantile_measurable μ s
  have hd : Measurable d := hC.measurable.comp ((Paper.parisiCDF_measurable μ).sub_const s)
  have hi (a b : ℝ) : IntervalIntegrable d volume a b := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hd.aestronglyMeasurable (.of_forall fun x => ?_)
    change ‖d x‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (hCb _).1]
    exact (hCb _).2
  let H := fun x : ℝ => ∫ y in (0 : ℝ)..x, d y
  have hH : Continuous H := intervalIntegral.continuous_primitive hi 0
  have hsupport {w : ℝ} (hw : w ∈ Ioo 0 (1-s)) (z : Level) :
      C w * ((z : ℝ) - (Q w : ℝ)) ≤ H z - H (Q w : ℝ) := by
    have he : H z - H (Q w : ℝ) = ∫ x in (Q w : ℝ)..(z : ℝ), d x := by
      have h := intervalIntegral.integral_add_adjacent_intervals (hi 0 (Q w)) (hi (Q w) z)
      change H (Q w : ℝ) + _ = H z at h
      linarith only [h]
    rw [he]
    by_cases h : (Q w : ℝ) ≤ z
    · have hh := intervalIntegral.integral_mono_on h
        (intervalIntegrable_const (c := C w)) (hi (Q w) z)
        (fun x hx => hC ((quantile_threshold μ hs hw
          ⟨(Q w).property.1.trans hx.1, hx.2.trans z.property.2⟩).mp hx.1))
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hh
    · have hz : (z : ℝ) ≤ Q w := (le_of_not_ge h)
      have hh := intervalIntegral.integral_mono_on_of_le_Ioo hz (hi z (Q w))
        (intervalIntegrable_const (c := C w)) (by
          intro x hx
          have hx' : x ∈ Icc (0 : ℝ) 1 :=
            ⟨z.property.1.trans hx.1.le, hx.2.le.trans (Q w).property.2⟩
          have hk : Paper.parisiCDF μ x - s < w :=
            lt_of_not_ge (fun h => hx.2.not_ge ((quantile_threshold μ hs hw hx').mpr h))
          exact hC hk.le)
      rw [intervalIntegral.integral_symm (z : ℝ) (Q w : ℝ)]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hh
      linarith only [hh, show ((Q w : ℝ) - (z : ℝ)) * C w =
        -(C w * ((z : ℝ) - (Q w : ℝ))) by ring]
  let J := fun q : Level => (q : ℝ)^2 - 2 * H q
  have hJ : Continuous J := (continuous_subtype_val.pow 2).sub
    (continuous_const.mul (hH.comp continuous_subtype_val))
  have hint (μ₀ : Measure Level) [IsFiniteMeasure μ₀] : Integrable J μ₀ := by
    simpa using hJ.continuousOn.integrableOn_compact (μ := μ₀) isCompact_univ
  have hIm {r : ℝ → Level} (hr : Measurable r) : Integrable (fun w => J (r w)) ν :=
    (hint (ν.map r)).comp_measurable hr
  have hcost {r : ℝ → Level} (hr : Measurable r) :
      rankCost s C Q + (∫ w, J (r w) ∂ν) ≤ rankCost s C r + ∫ w, J (Q w) ∂ν := by
    unfold rankCost
    rw [← integral_add (rankCostI hC.measurable hCb hQ) (hIm hr),
      ← integral_add (rankCostI hC.measurable hCb hr) (hIm hQ)]
    apply integral_mono_ae ((rankCostI hC.measurable hCb hQ).add (hIm hr))
      ((rankCostI hC.measurable hCb hr).add (hIm hQ))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1-s))] with w hw
    dsimp only [Pi.add_apply, J]
    nlinarith only [hsupport hw (r w)]
  have hJmix : (∫ w, J (Q w) ∂ν) =
      (1-t)*(∫ w, J (f w) ∂ν) + t*(∫ w, J (g w) ∂ν) := by
    have hmapQ : ν.map Q = parisiFreeMeasure μ s := parisiFreeQuantile_printed_open_map μ s
    rw [← integral_map hQ.aemeasurable hJ.measurable.aestronglyMeasurable, hmapQ, hmap,
      integral_add_measure ((hint (ν.map f)).smul_measure ENNReal.ofReal_ne_top)
        ((hint (ν.map g)).smul_measure ENNReal.ofReal_ne_top)]
    rw [integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1,
      integral_map hf.aemeasurable hJ.measurable.aestronglyMeasurable,
      integral_map hg.aemeasurable hJ.measurable.aestronglyMeasurable]
    rfl
  nlinarith only [mul_le_mul_of_nonneg_left (hcost hf) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (hcost hg) ht.1, hJmix]

private theorem rankMass (D : Trial) : freeRanks D.s univ = ENNReal.ofReal (1-D.s) := by
  simp [freeRanks, Real.volume_Ioo]

private def rankProfile (D : Trial) (f : ℝ → Level) (hf : Measurable f) : Profile D.s := by
  let root : Measure Level := ENNReal.ofReal D.s • Measure.dirac QuantitativePaper.zeroOverlap
  let μ := root + (freeRanks D.s).map f
  have hp : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, root, Measure.add_apply, Measure.map_apply hf MeasurableSet.univ,
      preimage_univ, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _),
      mul_one, rankMass D]
    rw [← ENNReal.ofReal_add D.floorRange.1.le (sub_nonneg.mpr (floorIcc D).2)]
    norm_num
  refine ⟨⟨μ, hp⟩, ?_⟩
  change ENNReal.ofReal D.s ≤ μ {QuantitativePaper.zeroOverlap}
  simp [μ, root]

private theorem free_rankProfile (D : Trial) (f : ℝ → Level) (hf : Measurable f) :
    parisiFreeMeasure (rankProfile D f hf).val D.s = (freeRanks D.s).map f := by
  rw [parisiFreeMeasure_eq_sub _ _ (floorIcc D) (rankProfile D f hf).property]
  change ENNReal.ofReal D.s • Measure.dirac QuantitativePaper.zeroOverlap + (freeRanks D.s).map f -
    ENNReal.ofReal D.s • Measure.dirac QuantitativePaper.zeroOverlap = _
  have : IsFiniteMeasure (ENNReal.ofReal D.s • Measure.dirac QuantitativePaper.zeroOverlap) :=
    ⟨by simp [Measure.smul_apply, ENNReal.ofReal_lt_top]⟩
  rw [add_comm, Measure.add_sub_cancel]

private theorem free_mix (D : Trial) (μ : Profile D.s) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    parisiFreeMeasure (Paper.parisiMix D.profile.val μ.val t) D.s =
      ENNReal.ofReal (1-t) • freeMeasure D + ENNReal.ofReal t • parisiFreeMeasure μ.val D.s := by
  let R : Measure Level := ENNReal.ofReal D.s • Measure.dirac QuantitativePaper.zeroOverlap
  have : IsFiniteMeasure R := ⟨by simp [R, Measure.smul_apply, ENNReal.ofReal_lt_top]⟩
  have hR (ν : Profile D.s) : (ν.val : Measure Level) = R + parisiFreeMeasure ν.val D.s :=
    (root_add_parisiFreeMeasure ν.val _ (floorIcc D) ν.property).symm
  rw [parisiFreeMeasure_eq_sub _ _ (floorIcc D)
      (parisiMix_mem_scalarFloor D.profile.property μ.property ht),
    Paper.parisiMix_measure _ _ _ ht, hR D.profile, hR μ]
  change (_ + _ - R) = _
  rw [smul_add, smul_add]
  have hsum : ENNReal.ofReal (1-t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1]
    norm_num
  rw [add_add_add_comm, ← add_smul, hsum, one_smul, add_comm R, Measure.add_sub_cancel]
  rfl

private theorem penalized_rank_variation (D : Trial)
    (C : ℝ → ℝ) (hC : Monotone C) (hCb : ∀ w, C w ∈ Icc (0 : ℝ) 1)
    (hpen : Penalized D C) (f : ℝ → Level) (hf : Measurable f) :
    let Φ := fun q : Level => vectorOverlapDeficit (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
    let Q := freeQuantile D
    (∫ w, (Φ (Q w) + ((Q w : ℝ)-C w)^2/2) ∂freeRanks D.s) ≤
      ∫ w, (Φ (f w) + ((f w : ℝ)-C w)^2/2) ∂freeRanks D.s := by
  dsimp only
  let Q := freeQuantile D
  let Φ := fun q : Level => vectorOverlapDeficit (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
  let μ := rankProfile D f hf
  have hQ : Measurable Q := parisiFreeQuantile_measurable _ _
  have hΦ : Continuous Φ :=
    (continuous_vectorOverlapDeficit D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).comp continuous_subtype_val
  have htime : oldTime D < 1 := by unfold oldTime; linarith [hpen.1]
  have hc : 0 < fieldSpeed D.β D.ρ := mul_pos (sq_pos_of_pos D.positiveBeta) hpen.1
  let F := fun t => fieldFunctional D.N D.β D.ρ D.s (Paper.parisiMix D.profile.val μ.val t)
    + fieldSpeed D.β D.ρ / 4 * ((1-t)*rankCost D.s C Q + t*rankCost D.s C f)
  have hmin : IsMinOn F (Icc (0 : ℝ) 1) 0 := by
    intro t ht
    have hm := parisiMix_mem_scalarFloor D.profile.property μ.property ht
    have hmap := free_mix D μ ht
    rw [free_rankProfile D f hf, freeMeasure, ← parisiFreeQuantile_printed_open_map D.profile.val D.s] at hmap
    have hcost := rankCost_mix_le _ D.floorRange.1.le C hC hCb Q f hQ hf ht hmap
    have hv := hpen.2.2 ⟨Paper.parisiMix D.profile.val μ.val t, hm⟩
    change F 0 ≤ F t
    simp only [F, Paper.parisiMix_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact hv.trans (add_le_add_right (mul_le_mul_of_nonneg_left hcost (div_nonneg hc.le (by norm_num))) _)
  have hder := hasDerivWithinAt_vectorMeasureFunctional_mix_deficit D.positiveSize
    D.profile.val μ.val D.β (oldTime D) D.s D.positiveBeta.ne' htime
  have hd : HasDerivWithinAt F (fieldSpeed D.β D.ρ/2 *
      ((∫ q, Φ q ∂(μ.val : Measure Level)) - ∫ q, Φ q ∂(D.profile.val : Measure Level)) +
      fieldSpeed D.β D.ρ/4 * (rankCost D.s C f - rankCost D.s C Q)) (Icc (0 : ℝ) 1) 0 := by
    have he : (1-oldTime D)*D.β^2 = fieldSpeed D.β D.ρ := by unfold oldTime fieldSpeed; ring
    rw [he] at hder
    have hh := ((((hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))).sub
      (hasDerivAt_id (0 : ℝ))).mul_const (rankCost D.s C Q)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (rankCost D.s C f))).const_mul (fieldSpeed D.β D.ρ/4)
    rw [show (0 - 1)*rankCost D.s C Q + 1*rankCost D.s C f =
      rankCost D.s C f - rankCost D.s C Q by ring] at hh
    exact hder.add hh.hasDerivWithinAt
  have hy : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 :=
    mem_posTangentConeAt_of_segment_subset (by
      rw [zero_add, segment_eq_Icc zero_le_one])
  have hv := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hy
  rw [ContinuousLinearMap.toSpanSingleton_apply_one] at hv
  have hQmap : (freeRanks D.s).map Q = parisiFreeMeasure D.profile.val D.s :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  rw [integral_root_add_free μ.val D.s (floorIcc D) μ.property Φ hΦ,
    integral_root_add_free D.profile.val D.s (floorIcc D) D.profile.property Φ hΦ,
    show parisiFreeMeasure μ.val D.s = (freeRanks D.s).map f from free_rankProfile D f hf,
    ← hQmap,
    integral_map hf.aemeasurable hΦ.measurable.aestronglyMeasurable,
    integral_map hQ.aemeasurable hΦ.measurable.aestronglyMeasurable] at hv
  have hΦI {r : ℝ → Level} (hr : Measurable r) :
      Integrable (fun w => Φ (r w)) (freeRanks D.s) := by
    have hi : Integrable Φ ((freeRanks D.s).map r) := by
      simpa using hΦ.continuousOn.integrableOn_compact (μ := (freeRanks D.s).map r) isCompact_univ
    exact hi.comp_measurable hr
  change (∫ w, (Φ (Q w) + ((Q w : ℝ)-C w)^2/2) ∂freeRanks D.s) ≤
    ∫ w, (Φ (f w) + ((f w : ℝ)-C w)^2/2) ∂freeRanks D.s
  rw [integral_add (hΦI hQ) ((rankCostI hC.measurable hCb hQ).div_const _),
    integral_add (hΦI hf) ((rankCostI hC.measurable hCb hf).div_const _),
    integral_div, integral_div]
  change _ + rankCost D.s C Q / 2 ≤ _ + rankCost D.s C f / 2
  by_contra! h
  have hneg := mul_neg_of_pos_of_neg hc (sub_neg.mpr h)
  nlinarith only [hv, hneg]

private theorem extendCenter {s : ℝ} {C : ℝ → ℝ} (hC : IsCenter s C) :
    ∃ E : ℝ → ℝ, Monotone E ∧ (∀ w, E w ∈ Icc (0 : ℝ) 1) ∧ EqOn E C (Ioo 0 (1-s)) := by
  let E := fun w => if w ≤ 0 then 0 else if w < 1-s then C w else 1
  have hB (w : ℝ) : E w ∈ Icc (0 : ℝ) 1 := by
    dsimp only [E]
    split_ifs with h₁ h₂
    · norm_num
    · exact hC.2.2 w ⟨lt_of_not_ge h₁, h₂⟩
    · norm_num
  refine ⟨E, ?_, hB, fun w hw => by simp [E, hw.1.not_ge, hw.2]⟩
  intro x y hxy
  by_cases hx : x ≤ 0
  · simpa [E, hx] using (hB y).1
  by_cases hy : 1-s ≤ y
  · have hy0 : ¬ y ≤ 0 := by linarith
    simpa [E, hy0, hy.not_gt] using (hB x).2
  have hx' : x ∈ Ioo 0 (1-s) := ⟨lt_of_not_ge hx, hxy.trans_lt (lt_of_not_ge hy)⟩
  have hy' : y ∈ Ioo 0 (1-s) := ⟨hx'.1.trans_le hxy, lt_of_not_ge hy⟩
  simpa [E, hx, hx'.2, hy'.1.not_ge, hy'.2] using hC.2.1 hx' hy' hxy

private theorem penalized_support_slope (D : Trial) (C₀ : ℝ → ℝ) (hpen₀ : Penalized D C₀) :
    ∀ q ∈ freeSupport D, ∀ z : Level,
      |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤ 4*|(z : ℝ)-q| := by
  classical
  obtain ⟨C, hC, hCb, hCE⟩ := extendCenter hpen₀.2.1
  have he (ν : Profile D.s) : centerObjective D C ν = centerObjective D C₀ ν := by
    unfold centerObjective
    congr 1
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1-D.s))] with w hw
    rw [hCE hw]
  have hpen : Penalized D C := ⟨hpen₀.1, ⟨hC.measurable, hC.monotoneOn _, fun w _ => hCb w⟩,
    fun ν => by simpa only [he] using hpen₀.2.2 ν⟩
  let S := vectorMeanOverlapReal (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let Φ := fun q : Level => transportDeficit S q
  let Q := freeQuantile D
  let G := fun (w : ℝ) (y : Level) => Φ y + ((y : ℝ)-C w)^2/2
  have hSc : Continuous S :=
    continuous_vectorMeanOverlapReal D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hΦ : Continuous Φ := (continuous_transportDeficit S hSc).comp continuous_subtype_val
  have hQ : Measurable Q := parisiFreeQuantile_measurable _ _
  have ht : oldTime D < 1 := by unfold oldTime; linarith [hpen.1]
  have hSm : MonotoneOn S (Icc (0 : ℝ) 1) :=
    vectorMeanOverlapReal_monotoneOn D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht
  have hSb (x : ℝ) : S x ∈ Icc (0 : ℝ) 1 :=
    vectorMeanOverlapReal_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) x
  have hGI {f : ℝ → Level} (hf : Measurable f) : Integrable (fun w => G w (f w)) (freeRanks D.s) := by
    have hi : Integrable Φ ((freeRanks D.s).map f) := by
      simpa using hΦ.continuousOn.integrableOn_compact (μ := (freeRanks D.s).map f) isCompact_univ
    exact (hi.comp_measurable hf).add ((rankCostI hC.measurable hCb hf).div_const 2)
  have hAE (y : Level) : ∀ᵐ w ∂freeRanks D.s, G w (Q w) ≤ G w y := by
    suffices h : 0 ≤ᵐ[freeRanks D.s] (fun w => G w y - G w (Q w)) by
      filter_upwards [h] with w hw
      exact sub_nonneg.mp hw
    apply ae_nonneg_of_forall_setIntegral_nonneg ((hGI (f := fun _ => y) measurable_const).sub (hGI hQ))
    intro E hE _
    change 0 ≤ ∫ w in E, (G w y - G w (Q w)) ∂freeRanks D.s
    let f := E.piecewise (fun _ => y) Q
    have hf : Measurable f := measurable_const.piecewise hE hQ
    have hh := penalized_rank_variation D C hC hCb hpen f hf
    change (∫ w, G w (Q w) ∂freeRanks D.s) ≤ ∫ w, G w (f w) ∂freeRanks D.s at hh
    have heq : (∫ w, G w (f w) - G w (Q w) ∂freeRanks D.s) =
        ∫ w in E, (G w y - G w (Q w)) ∂freeRanks D.s := by
      rw [← integral_indicator hE]
      apply integral_congr_ae
      refine .of_forall fun w => ?_
      by_cases hw : w ∈ E <;> simp [f, hw]
    rw [← heq, integral_sub (hGI hf) (hGI hQ)]
    linarith only [hh]
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense Level
  have : Countable T := hTc.to_subtype
  have hAll : ∀ᵐ w ∂freeRanks D.s, ∀ y : Level, G w (Q w) ≤ G w y := by
    filter_upwards [ae_all_iff.mpr (fun y : T => hAE y)] with w hw y
    have hclosed : IsClosed {u : Level | G w (Q w) ≤ G w u} :=
      isClosed_le continuous_const (hΦ.add (((continuous_subtype_val.sub continuous_const).pow 2).div_const 2))
    exact (closure_minimal (fun u hu => hw ⟨u, hu⟩) hclosed) (hTd y)
  intro q hq z
  have ha : ∀ᵐ y ∂freeMeasure D, |expectedSelfOverlap D z - expectedSelfOverlap D y| ≤ 4*|(z : ℝ)-y| := by
    rw [freeMeasure, ← parisiFreeQuantile_printed_open_map]
    apply (ae_map_iff hQ.aemeasurable (measurableSet_le
      (((measurable_mean D).const_sub _).abs) ((measurable_subtype_coe.const_sub _).abs.const_mul _))).mpr
    filter_upwards [hAll] with w hw
    let V := fun x : ℝ => (S x + C w)/2
    have hVc : Continuous V := (hSc.add continuous_const).div_const _
    have hVm : MonotoneOn V (Icc (0 : ℝ) 1) := fun x hx y hy hxy =>
      div_le_div_of_nonneg_right (add_le_add_left (hSm hx hy hxy) _) (by norm_num)
    have hVb (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) : 0 ≤ V x ∧ V x ≤ 1 := by
      dsimp only [V]
      exact ⟨by linarith [(hSb x).1, (hCb w).1], by linarith [(hSb x).2, (hCb w).2]⟩
    have hmin (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
        transportDeficit V (Q w : ℝ) ≤ transportDeficit V x := by
      have hh := hw ⟨x,hx⟩
      change transportDeficit S (Q w : ℝ) + ((Q w : ℝ)-C w)^2/2 ≤
        transportDeficit S x + (x-C w)^2/2 at hh
      rw [← sub_nonneg, transportDeficit_difference V hVc x (Q w : ℝ)]
      have he : (∫ u in x..(Q w : ℝ), V u-u) =
          (1/2) * ((∫ u in x..(Q w : ℝ), S u-u) +
            ∫ u in x..(Q w : ℝ), C w-u) := by
        have hSi : IntervalIntegrable (fun u => S u - u) volume x (Q w : ℝ) :=
          (hSc.sub continuous_id).intervalIntegrable _ _
        have hCi : IntervalIntegrable (fun u => C w - u) volume x (Q w : ℝ) :=
          (continuous_const.sub continuous_id).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add hSi hCi, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u _
        dsimp only [V]
        ring
      rw [he, ← transportDeficit_difference S hSc, integral_const_sub_id]
      nlinarith only [hh]
    have hfix : V (Q w : ℝ) = (Q w : ℝ) := by
      have hb := hVb _ (Q w).property
      have ht' := transportDeficit_taylor V hVc hVm (Q w : ℝ) (V (Q w : ℝ)) (Q w).property hb
      have hm := hmin _ hb
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      exact le_antisymm (by nlinarith only [ht', hm]) (sq_nonneg _)
    have hv := mean_increment_towards_deficit_minimum V hVc hVm hVb _ _ (Q w).property z.property hfix hmin
    have he : V (z : ℝ)-V (Q w : ℝ) =
        (expectedSelfOverlap D z - expectedSelfOverlap D (Q w))/2 := by
      dsimp only [V, S, vectorMeanOverlapReal, expectedSelfOverlap]
      rw [projIcc_of_mem zero_le_one z.property, projIcc_of_mem zero_le_one (Q w).property]
      ring
    rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hv
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hv |>.trans_eq (by ring)
  have hclosed : IsClosed {y : Level | |expectedSelfOverlap D z - expectedSelfOverlap D y| ≤ 4*|(z : ℝ)-y|} :=
    isClosed_le (continuous_const.sub ((continuous_vectorMeanOverlap _ _ _ _ _))).abs
      (continuous_const.mul (continuous_const.sub continuous_subtype_val).abs)
  exact Measure.support_subset_of_isClosed hclosed ha hq

private theorem sectionFive_moment (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (h : SectionFive D K tag) : MomentTrial D := by
  have hρ := rhoPositive h
  refine ⟨h.2.1, h.1, hρ, ?_⟩
  cases tag with
  | ordinary =>
    intro q hq z
    have ht : oldTime D < 1 := by unfold oldTime; linarith
    exact (vector_mean_increment_towards_support_full D.positiveSize D.profile.val D.s
      (floorIcc D) D.profile.property D.β (oldTime D) D.s D.positiveBeta.ne' ht D.floorRange.1.le
      (fun ν hν => h.2.2.1 ⟨ν, hν⟩) q hq z).trans (by nlinarith [abs_nonneg ((z : ℝ) - (q : ℝ))])
  | hard =>
    obtain ⟨μ, _, _, hpen⟩ := h.2.2.2.2
    exact penalized_support_slope D _ hpen
  | middle =>
    obtain ⟨_, μ, _, hpen⟩ := h.2.2.2.2
    exact penalized_support_slope D _ hpen

end SKUpper

public theorem SKUpper.localizedPin_of_deps :
    SKUpper.BandThermalTraceStatement → SKUpper.UnaryPinStatement →
      SKUpper.PinnedGradientEnergyStatement → SKUpper.LocalizedPinStatement := by
  intro ht _ hg
  exact SKUpper.localized_from_moment SKUpper.sectionFive_moment ht hg
