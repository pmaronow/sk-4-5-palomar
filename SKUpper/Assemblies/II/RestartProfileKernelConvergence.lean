module
public import SKUpper.Assemblies.II.MarkedLimitMovingGridV2
import QuantitativePaper.VectorNoisePathTrajectoryStability

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup
open scoped NNReal ENNReal Topology BigOperators

namespace SKUpper

set_option maxHeartbeats 850000

private def eventOne {Ω : Type*} (A : Set Ω) : Ω → ℝ :=
  A.indicator (fun _ => 1)

private theorem eventOne_mem_Icc {Ω : Type*} (A : Set Ω) (ω : Ω) :
    eventOne A ω ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ω ∈ A <;> simp [eventOne, h]

private theorem tendsto_roundedCDF {fixed : Set Level} (D : Trial) (M : RetainedMesh fixed)
    (hM : NestedRightRounding M) {s : ℝ} (hs : ContinuousAt (cdf D) s)
    {sj : ℕ → ℝ} (hsj : Tendsto sj atTop (𝓝 s)) :
    Tendsto (fun j => cdf (pinRoundedTrial D M j) (sj j)) atTop (𝓝 (cdf D s)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hs ε hε
  have hc := hsj.eventually (Metric.ball_mem_nhds s (show 0 < δ / 4 by positivity))
  obtain ⟨j, hj⟩ := eventually_atTop.mp ((M.uniform (δ / 4) (by positivity)).and hc)
  refine ⟨j, fun n hn => ?_⟩
  obtain ⟨hu, hv⟩ := hj n hn
  have hv' : |sj n - s| < δ / 4 := hv
  have hu' (x : Level) : (M.round n x : ℝ) - (x : ℝ) ≤ δ / 4 :=
    (le_abs_self _).trans (hu x)
  have hle : cdf D (s - δ / 2) ≤ cdf (pinRoundedTrial D M n) (sj n) := by
    unfold cdf Paper.parisiCDF
    change ((D.profile.val : Measure Level) _).toReal ≤
      (((D.profile.val.map (M.round n)) : Measure Level) _).toReal
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (M.measurable n)
      (measurableSet_le continuous_subtype_val.measurable measurable_const)]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro x hx
    have hxx : (x : ℝ) ≤ s - δ / 2 := hx
    change (M.round n x : ℝ) ≤ sj n
    linarith [(abs_lt.mp hv').1, hu' x]
  have hge : cdf (pinRoundedTrial D M n) (sj n) ≤ cdf D (s + δ / 2) := by
    unfold cdf Paper.parisiCDF
    change (((D.profile.val.map (M.round n)) : Measure Level) _).toReal ≤
      ((D.profile.val : Measure Level) _).toReal
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (M.measurable n)
      (measurableSet_le continuous_subtype_val.measurable measurable_const)]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro x hx
    have hxx : (M.round n x : ℝ) ≤ sj n := hx
    have hh : (x : ℝ) ≤ M.round n x := hM.1 n x
    change (x : ℝ) ≤ s + δ / 2
    linarith [(abs_lt.mp hv').2]
  have hminus : dist (s - δ / 2) s < δ := by
    rw [Real.dist_eq, show s - δ / 2 - s = -(δ / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hplus : dist (s + δ / 2) s < δ := by
    rw [Real.dist_eq, show s + δ / 2 - s = δ / 2 by ring, abs_of_pos (by positivity)]
    linarith
  have h₁ : |cdf D (s - δ / 2) - cdf D s| < ε := hclose hminus
  have h₂ : |cdf D (s + δ / 2) - cdf D s| < ε := hclose hplus
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp h₁).1], by linarith [(abs_lt.mp h₂).2]⟩

private theorem vectorRestartHorizon_real (q : Level) :
    (vectorRestartHorizon q : ℝ) = 1 - (q : ℝ) :=
  Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)

private theorem vectorRestartHorizon_le_one (q : Level) : vectorRestartHorizon q ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  rw [vectorRestartHorizon_real, NNReal.coe_one]
  linarith [q.property.1]

private theorem restartPath_tendsto_of_drift {N : ℕ} (D : ℕ → VectorAdditiveDriftData N)
    (D₀ : VectorAdditiveDriftData N) (c : ℝ) (g : Couplings N × ℝ) (W : VectorWienerPath N)
    (hbound : ∀ j, (D j).bound = D₀.bound) (hlip : ∀ j, (D j).spatialLip = D₀.spatialLip)
    {xj : ℕ → Field N} {x : Field N} (hx : Tendsto xj atTop (𝓝 x))
    {rj : ℕ → ℝ} {r : ℝ} (hr : Tendsto rj atTop (𝓝 r))
    (hj : ∀ j, rj j ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ))
    (hdrift : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
      Tendsto (fun j => (D j).drift s.toNNReal g (vectorNoiseStatePath D₀ c 1 ((g, x), W) s))
        atTop (𝓝 (D₀.drift s.toNNReal g (vectorNoiseStatePath D₀ c 1 ((g, x), W) s)))) :
    Tendsto (fun j => vectorNoiseStatePath (D j) c 1 ((g, xj j), W) (rj j)) atTop
      (𝓝 (vectorNoiseStatePath D₀ c 1 ((g, x), W) r)) := by
  let Y := vectorNoiseStatePath D₀ c 1 ((g, x), W)
  let A (j : ℕ) (s : ℝ) := ‖(D j).drift s.toNNReal g (Y s) - D₀.drift s.toNNReal g (Y s)‖
  have hY : Continuous Y := continuous_vectorNoiseStatePath _ _ _ _
  have hAm (j : ℕ) : Measurable (A j) :=
    (((D j).measurable.comp (continuous_real_toNNReal.measurable.prodMk
      (measurable_const.prodMk hY.measurable))).sub
      (D₀.measurable.comp (continuous_real_toNNReal.measurable.prodMk
        (measurable_const.prodMk hY.measurable)))).norm
  have hAb (j : ℕ) (s : ℝ) : ‖A j s‖ ≤ 2 * (D₀.bound : ℝ) := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by
      simpa only [two_mul, hbound j] using add_le_add ((D j).norm_le s.toNNReal g (Y s))
        (D₀.norm_le s.toNNReal g (Y s)))
  have hAi (j : ℕ) : IntervalIntegrable (A j) volume 0 1 :=
    (intervalIntegrable_const (c := (2 * (D₀.bound : ℝ)))).mono_fun'
      (hAm j).aestronglyMeasurable (.of_forall (hAb j))
  have hAlim : Tendsto (fun j => ∫ s in (0 : ℝ)..1, A j s) atTop (𝓝 0) := by
    simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
    have he : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
        Tendsto (fun j => A j s) atTop (𝓝 0) := by
      filter_upwards [hdrift] with s hs
      exact tendsto_iff_norm_sub_tendsto_zero.mp hs
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
        (fun _ => 2 * (D₀.bound : ℝ)) (.of_forall fun j => (hAm j).aestronglyMeasurable)
        (.of_forall fun j => .of_forall (hAb j)) (integrable_const _) he)
  have hb (j : ℕ) :
      dist (vectorNoiseStatePath (D j) c 1 ((g, xj j), W) (rj j)) (Y (rj j)) ≤
        (‖xj j - x‖ + ∫ s in (0 : ℝ)..1, A j s) * Real.exp (D₀.spatialLip : ℝ) := by
    have hF := norm_vectorNoiseStatePath_sub_le_of_trajectory_forcing
      (D j) D₀ c 1 g g (xj j) x W (A j) (by rw [NNReal.coe_one]; exact hAi j)
      (fun _ _ => norm_nonneg _) (fun u _ => by simp only [A, Real.toNNReal_coe]; rfl)
      (rj j) (hj j)
    rw [NNReal.coe_one, hlip j] at hF
    rw [dist_eq_norm]
    refine hF.trans ?_
    have hrj : rj j ≤ 1 := by simpa only [NNReal.coe_one] using (hj j).2
    apply mul_le_mul_of_nonneg_left
    · exact Real.exp_le_exp.mpr (mul_le_of_le_one_right D₀.spatialLip.coe_nonneg hrj)
    · exact add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg zero_le_one
        (fun _ _ => norm_nonneg _))
  have hbound' : Tendsto (fun j => (‖xj j - x‖ + ∫ s in (0 : ℝ)..1, A j s) *
      Real.exp (D₀.spatialLip : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero, zero_mul] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hx).add hAlim).mul_const (Real.exp (D₀.spatialLip : ℝ))
  have hdist := squeeze_zero (fun j => dist_nonneg) hb hbound'
  exact (hY.continuousAt.tendsto.comp hr).congr_dist
    (by simpa only [Function.comp_apply, dist_comm] using hdist)

private theorem restartDrift_ae_tendsto {N : ℕ} (β t : ℝ) (ht : t ≤ 1)
    {μ : Paper.ParisiMeasure} {ν : ℕ → Paper.ParisiMeasure}
    (hD : Tendsto (fun j => Paper.parisiCDFDistance (ν j) μ) atTop (𝓝 0))
    (hCDF : ∀ {s : ℝ}, ContinuousAt (Paper.parisiCDF μ) s →
      ∀ {sj : ℕ → ℝ}, Tendsto sj atTop (𝓝 s) →
        Tendsto (fun j => Paper.parisiCDF (ν j) (sj j)) atTop (𝓝 (Paper.parisiCDF μ s)))
    (g : Couplings N × ℝ) {qj : ℕ → Level} {q : Level} (hq : Tendsto qj atTop (𝓝 q))
    (Y : ℝ → Field N) :
    ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
      Tendsto (fun j => (vectorTimeShiftDriftData (vectorMeasureDriftData (ν j) β t ht)
          ((qj j : ℝ).toNNReal)).drift s.toNNReal g (Y s)) atTop
        (𝓝 ((vectorTimeShiftDriftData (vectorMeasureDriftData μ β t ht)
          ((q : ℝ).toNNReal)).drift s.toNNReal g (Y s))) := by
  have hbad : {s : ℝ | ¬ ContinuousAt (Paper.parisiCDF μ) ((q : ℝ) + s)}.Countable :=
    (Paper.parisiCDF_monotone μ).countable_not_continuousAt.preimage (fun _ _ h => add_left_cancel h)
  have hCae : ∀ᵐ s ∂(volume : Measure ℝ), ContinuousAt (Paper.parisiCDF μ) ((q : ℝ) + s) :=
    ae_iff.mpr (hbad.measure_zero _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hCae] with s hs hsc
  have hqn : Tendsto (fun j => (qj j : ℝ) + s) atTop (𝓝 ((q : ℝ) + s)) :=
    (tendsto_subtype_rng.mp hq).add_const _
  have hg := tendstoUniformly_vectorMeasureGradient_of_CDFDistance (n := N) μ β t ht hD
  have hpar : Tendsto (fun j => (projIcc 0 1 zero_le_one ((qj j : ℝ) + s), g, Y s))
      atTop (𝓝 (projIcc 0 1 zero_le_one ((q : ℝ) + s), g, Y s)) :=
    ((continuous_projIcc (h := zero_le_one)).continuousAt.tendsto.comp hqn).prodMk_nhds
      tendsto_const_nhds
  have hgrad := hg.tendsto_comp (continuous_vectorMeasureGradient (n := N) μ β t ht).continuousAt hpar
  have hlim := ((hCDF hsc hqn).const_mul ((1 - t) * β ^ 2)).smul hgrad
  have hstep (ξ : Paper.ParisiMeasure) (u : Level) :
      (vectorTimeShiftDriftData (vectorMeasureDriftData ξ β t ht) ((u : ℝ).toNNReal)).drift
          s.toNNReal g (Y s) =
        (((1 - t) * β ^ 2) * Paper.parisiCDF ξ ((u : ℝ) + s)) •
          vectorMeasureGradient ξ β t (projIcc 0 1 zero_le_one ((u : ℝ) + s)) g (Y s) := by
    simp only [vectorTimeShiftDriftData, vectorMeasureDriftData, vectorMeasureDrift,
      NNReal.coe_add, Real.coe_toNNReal _ u.property.1, Real.coe_toNNReal _ hs.1.le]
  simpa only [hstep] using hlim

private theorem restartPath_tendsto {N : ℕ} (β t : ℝ) (ht : t ≤ 1)
    {μ : Paper.ParisiMeasure} {ν : ℕ → Paper.ParisiMeasure}
    (hD : Tendsto (fun j => Paper.parisiCDFDistance (ν j) μ) atTop (𝓝 0))
    (hCDF : ∀ {s : ℝ}, ContinuousAt (Paper.parisiCDF μ) s →
      ∀ {sj : ℕ → ℝ}, Tendsto sj atTop (𝓝 s) →
        Tendsto (fun j => Paper.parisiCDF (ν j) (sj j)) atTop (𝓝 (Paper.parisiCDF μ s)))
    (g : Couplings N × ℝ) (W : VectorWienerPath N)
    {qj : ℕ → Level} {q : Level} (hq : Tendsto qj atTop (𝓝 q))
    {xj : ℕ → Field N} {x : Field N} (hx : Tendsto xj atTop (𝓝 x))
    {rj : ℕ → ℝ} {r : ℝ} (hr : Tendsto rj atTop (𝓝 r))
    (hj : ∀ j, rj j ∈ Icc 0 (vectorRestartHorizon (qj j) : ℝ))
    (hrq : r ∈ Icc 0 (vectorRestartHorizon q : ℝ)) :
    Tendsto (fun j => vectorNoiseRestartStatePath (vectorMeasureDriftData (ν j) β t ht)
      (Real.sqrt ((1 - t) * β ^ 2)) (qj j) ((g, xj j), W) (rj j)) atTop
      (𝓝 (vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht)
        (Real.sqrt ((1 - t) * β ^ 2)) q ((g, x), W) r)) := by
  have hunit (u : Level) : (vectorRestartHorizon u : ℝ) ≤ 1 := by
    rw [vectorRestartHorizon_real]
    linarith [u.property.1]
  have hf := restartPath_tendsto_of_drift
    (fun j => vectorTimeShiftDriftData (vectorMeasureDriftData (ν j) β t ht) ((qj j : ℝ).toNNReal))
    (vectorTimeShiftDriftData (vectorMeasureDriftData μ β t ht) ((q : ℝ).toNNReal))
    (Real.sqrt ((1 - t) * β ^ 2)) g W (fun _ => rfl) (fun _ => rfl) hx hr
    (fun j => ⟨(hj j).1, by rw [NNReal.coe_one]; exact (hj j).2.trans (hunit (qj j))⟩)
    (restartDrift_ae_tendsto β t ht hD hCDF g hq
      (vectorNoiseStatePath (vectorTimeShiftDriftData (vectorMeasureDriftData μ β t ht)
        ((q : ℝ).toNNReal)) (Real.sqrt ((1 - t) * β ^ 2)) 1 ((g, x), W)))
  have he := hf.congr (fun j =>
    (vectorNoiseStatePath_horizon_eq _ _ _ 1 (vectorRestartHorizon_le_one (qj j))
      ((g, xj j), W) (rj j) (hj j)).symm)
  unfold vectorNoiseRestartStatePath
  exact he.trans_eq (congrArg nhds (vectorNoiseStatePath_horizon_eq _ _ _ 1
    (vectorRestartHorizon_le_one q) ((g, x), W) r hrq).symm)

private theorem spinKernel_real_eq_mean {N : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Level) (g : Couplings N × ℝ) (x : Field N) (σ : Configuration N) :
    (cavityVectorEndpointSpinKernel μ β t ht q (g, x)).real {σ} =
      ∫ W, terminalMean (vectorTerminalExponent N β t g
        (vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht)
        (Real.sqrt ((1 - t) * β ^ 2)) q ((g, x), W) (1 - (q : ℝ)))) (eventOne {σ})
        ∂vectorWienerMeasure N := by
  have h := cavityVectorEndpointSpinKernel_mean μ β t ht q (eventOne {σ}) (g, x)
  rw [eventOne, integral_indicator_const 1 (measurableSet_singleton σ), smul_eq_mul, mul_one] at h
  exact h

private theorem endpointSpin_tendsto {N : ℕ} (β t : ℝ) (ht : t ≤ 1)
    {μ : Paper.ParisiMeasure} {ν : ℕ → Paper.ParisiMeasure}
    (hD : Tendsto (fun j => Paper.parisiCDFDistance (ν j) μ) atTop (𝓝 0))
    (hCDF : ∀ {s : ℝ}, ContinuousAt (Paper.parisiCDF μ) s →
      ∀ {sj : ℕ → ℝ}, Tendsto sj atTop (𝓝 s) →
        Tendsto (fun j => Paper.parisiCDF (ν j) (sj j)) atTop (𝓝 (Paper.parisiCDF μ s)))
    (g : Couplings N × ℝ) (σ : Configuration N)
    {qj : ℕ → Level} {q : Level} (hq : Tendsto qj atTop (𝓝 q))
    {xj : ℕ → Field N} {x : Field N} (hx : Tendsto xj atTop (𝓝 x)) :
    Tendsto (fun j => (cavityVectorEndpointSpinKernel (ν j) β t ht (qj j) (g, xj j)).real {σ})
      atTop (𝓝 ((cavityVectorEndpointSpinKernel μ β t ht q (g, x)).real {σ})) := by
  simp_rw [spinKernel_real_eq_mean]
  have hG := continuous_vectorTerminalMean_joint (n := N) β t (eventOne {σ})
  have hh (u : Level) : 1 - (u : ℝ) ∈ Icc 0 (vectorRestartHorizon u : ℝ) := by
    rw [vectorRestartHorizon_real]
    exact ⟨sub_nonneg.mpr u.property.2, le_rfl⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
  · intro j
    exact (hG.measurable.comp (measurable_const.prodMk
      ((measurable_uncurry_vectorNoiseRestartStatePath _ _ _).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))))).aestronglyMeasurable
  · intro j
    exact .of_forall fun W => by
      rw [Real.norm_eq_abs]
      apply terminalMean_bound
      intro τ
      rw [abs_of_nonneg (eventOne_mem_Icc {σ} τ).1]
      exact (eventOne_mem_Icc {σ} τ).2
  · apply Filter.Eventually.of_forall
    intro W
    let Xj (j : ℕ) := vectorNoiseRestartStatePath (vectorMeasureDriftData (ν j) β t ht)
      (Real.sqrt ((1 - t) * β ^ 2)) (qj j) ((g, xj j), W) (1 - (qj j : ℝ))
    let X := vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht)
      (Real.sqrt ((1 - t) * β ^ 2)) q ((g, x), W) (1 - (q : ℝ))
    have hcoe : Tendsto (fun j => (qj j : ℝ)) atTop (𝓝 (q : ℝ)) := tendsto_subtype_rng.mp hq
    have hre : Tendsto (fun j => 1 - (qj j : ℝ)) atTop (𝓝 (1 - (q : ℝ))) :=
      tendsto_const_nhds.sub hcoe
    have hX : Tendsto Xj atTop (𝓝 X) := by
      dsimp only [Xj, X]
      exact restartPath_tendsto (N := N) β t ht (μ := μ) (ν := ν) hD hCDF g W
        (qj := qj) (q := q) hq (xj := xj) (x := x) hx
        (rj := fun j => 1 - (qj j : ℝ)) (r := 1 - (q : ℝ)) hre
        (fun j => hh (qj j)) (hh q)
    have harg : Tendsto (fun j => (g, Xj j)) atTop (𝓝 (g, X)) :=
      tendsto_const_nhds.prodMk_nhds hX
    have hcomp := (hG.tendsto (g, X)).comp harg
    simpa only [Function.comp_def, Xj, X] using hcomp

private theorem pinRestartField_eq_noise (D : Trial) (g : Couplings D.N × ℝ)
    {a r : Level} (har : a ≤ r) (x : Field D.N) (w : VectorBrownianSample D.N) :
    pinRestartField D g a r x w =
      vectorNoiseRestartStatePath (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
        (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) a
        ((g, x), vectorFutureBrownianPath (a : ℝ).toNNReal (g, w)) ((r : ℝ) - a) := by
  have hm : fieldSpeed D.β D.ρ = (1 - oldTime D) * D.β ^ 2 := by
    simp only [fieldSpeed, oldTime, sub_sub_cancel, mul_comm]
  by_cases h : r ≤ a
  · have e := le_antisymm h har
    subst r
    rw [pinRestartField, ite_eq_left le_rfl, sub_self, vectorNoiseRestartStatePath]
    rw [vectorNoiseStatePath_equation _ _ _ _
      (0 : ℝ) ⟨le_rfl, (vectorRestartHorizon a).coe_nonneg⟩]
    simp
  · simp only [pinRestartField, ite_eq_right h, hm]

theorem pinRestartSpin_tendsto_same_entry (D : Trial)
    {fixed : Set Level} (M : RetainedMesh fixed) (hM : NestedRightRounding M)
    (g : Couplings D.N × ℝ) (a : Level) (x : Field D.N) (w : VectorBrownianSample D.N)
    {q : Level} (haq : a ≤ q) (σ : Configuration D.N)
    {qj : ℕ → Level} (hq : Tendsto qj atTop (𝓝 q)) (ha : ∀ j, a ≤ qj j) :
    Tendsto (fun j => (pinRestartSpin (pinRoundedTrial D M j) g (qj j)
      (pinRestartField (pinRoundedTrial D M j) g a (qj j) x w)).real {σ})
      atTop (𝓝 ((pinRestartSpin D g q (pinRestartField D g a q x w)).real {σ})) := by
  have hD := FRSB.tendsto_parisiCDFDistance_of_tendsto (tendsto_pinRoundedTrial_profile D M)
  have hCDF {s : ℝ} (hs : ContinuousAt (cdf D) s) {sj : ℕ → ℝ}
      (hsj : Tendsto sj atTop (𝓝 s)) := tendsto_roundedCDF D M hM hs hsj
  have hr (r : Level) (har : a ≤ r) :
      (r : ℝ) - (a : ℝ) ∈ Icc 0 (vectorRestartHorizon a : ℝ) := by
    rw [vectorRestartHorizon_real]
    exact ⟨sub_nonneg.mpr har, sub_le_sub_right r.property.2 _⟩
  have hX := restartPath_tendsto D.β (oldTime D) (oldTimeBound D) hD hCDF g
    (vectorFutureBrownianPath (a : ℝ).toNNReal (g,w))
    (qj := fun _ => a) (q := a) tendsto_const_nhds
    (xj := fun _ => x) (x := x) tendsto_const_nhds
    ((tendsto_subtype_rng.mp hq).sub_const (a : ℝ))
    (fun j => hr (qj j) (ha j)) (hr q haq)
  have hz : Tendsto (fun j => pinRestartField (pinRoundedTrial D M j) g a
      (qj j) x w) atTop (𝓝 (pinRestartField D g a q x w)) := by
    simp_rw [fun j => pinRestartField_eq_noise (pinRoundedTrial D M j) g (ha j) x w]
    rw [pinRestartField_eq_noise D g haq]
    exact hX
  exact endpointSpin_tendsto D.β (oldTime D) (oldTimeBound D) hD hCDF g σ hq hz

end SKUpper
