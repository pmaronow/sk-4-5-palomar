module
public import SKUpper.Statements.I.ObservedPastIdentificationParts

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace SKUpper
open QuantitativePaper QuantitativeFollowup

private theorem shiftedDrift_continuousAt {n : ℕ} (μ : Paper.ParisiMeasure)
    (β t : ℝ) (ht : t ≤ 1) (p : Couplings n × ℝ) (y : Field n)
    (v : Level) (s : ℝ) (hs : 0 ≤ s)
    (hCDF : ContinuousAt (Paper.parisiCDF μ) ((v : ℝ) + s)) :
    ContinuousAt (fun q : Level =>
      (vectorTimeShiftDriftData (vectorMeasureDriftData μ β t ht) (q : ℝ).toNNReal).drift
        s.toNNReal p y) v := by
  have htime : Continuous (fun q : Level => (q : ℝ) + s) :=
    continuous_subtype_val.add_const s
  have hgradient := (continuous_vectorMeasureGradient μ β t ht).comp
    (((continuous_projIcc (h := zero_le_one)).comp htime).prodMk
      (continuous_const (y := (p, y))))
  have hc : ContinuousAt (fun q : Level => Paper.parisiCDF μ ((q : ℝ) + s)) v :=
    hCDF.tendsto.comp (htime.tendsto v)
  have h := (hc.const_mul ((1 - t) * β ^ 2)).smul hgradient.continuousAt
  have hq (q : Level) : ((q : ℝ).toNNReal : ℝ) = (q : ℝ) :=
    Real.coe_toNNReal _ q.property.1
  simpa only [Pi.smul_def', Function.comp_def, vectorTimeShiftDriftData, vectorMeasureDriftData,
    vectorMeasureDrift, NNReal.coe_add, Real.coe_toNNReal _ hs, hq] using h

private theorem shiftedDrift_integral_of_ae {n : ℕ} (d : VectorAdditiveDriftData n)
    (p : Couplings n × ℝ) (v : Level) (Y : ℝ → Field n) (hY : Continuous Y)
    (hCont : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 →
      ContinuousAt (fun q : Level =>
        (vectorTimeShiftDriftData d (q : ℝ).toNNReal).drift s.toNNReal p (Y s)) v) :
    let shift (q : Level) := vectorTimeShiftDriftData d (q : ℝ).toNNReal
    let A (q : Level) (s : ℝ) :=
      ‖(shift q).drift s.toNNReal p (Y s) - (shift v).drift s.toNNReal p (Y s)‖
    (∀ q, IntervalIntegrable (A q) volume 0 1) ∧
      Tendsto (fun q => ∫ s in (0 : ℝ)..1, A q s) (𝓝 v) (𝓝 0) := by
  intro shift A
  have harg : Measurable (fun s : ℝ => (s.toNNReal, (p, Y s))) := by
    fun_prop
  have hmeas (q : Level) : Measurable (fun s : ℝ => (shift q).drift s.toNNReal p (Y s)) := by
    have h := (shift q).measurable.comp harg
    exact h
  have hAm (q : Level) : Measurable (A q) := ((hmeas q).sub (hmeas v)).norm
  have hAb (q : Level) (s : ℝ) : ‖A q s‖ ≤ 2 * (d.bound : ℝ) := by
    rw [Real.norm_of_nonneg (show 0 ≤ A q s from norm_nonneg _)]
    apply (norm_sub_le _ _).trans
    have hq : ‖(shift q).drift s.toNNReal p (Y s)‖ ≤ (d.bound : ℝ) :=
      (shift q).norm_le s.toNNReal p (Y s)
    have hv : ‖(shift v).drift s.toNNReal p (Y s)‖ ≤ (d.bound : ℝ) :=
      (shift v).norm_le s.toNNReal p (Y s)
    simpa only [two_mul] using add_le_add hq hv
  have hAi (q : Level) : IntervalIntegrable (A q) volume 0 1 :=
    (intervalIntegrable_const (c := 2 * (d.bound : ℝ))).mono_fun'
      (hAm q).aestronglyMeasurable (.of_forall (hAb q))
  have hA : Tendsto (fun q => ∫ s in (0 : ℝ)..1, A q s) (𝓝 v) (𝓝 0) := by
    have hpoint : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 →
        Tendsto (fun q => A q s) (𝓝 v) (𝓝 (0 : ℝ)) := by
      filter_upwards [hCont] with s hs hsI
      have h : ContinuousAt (fun q : Level => (shift q).drift s.toNNReal p (Y s)) v := hs hsI
      have hconst := tendsto_const_nhds (f := 𝓝 v)
        (x := (shift v).drift s.toNNReal p (Y s))
      simpa only [A, sub_self, norm_zero] using (h.tendsto.sub hconst).norm
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (f := fun _ => 0) (fun _ => 2 * (d.bound : ℝ))
        (.of_forall fun q => (hAm q).aestronglyMeasurable)
        (.of_forall fun q => .of_forall fun s _ => hAb q s)
        intervalIntegrable_const hpoint
  exact ⟨hAi, hA⟩

private theorem shiftedDrift_integral (n : ℕ) (μ : Paper.ParisiMeasure)
    (β t : ℝ) (ht : t ≤ 1) (p : Couplings n × ℝ) (v : Level)
    (Y : ℝ → Field n) (hY : Continuous Y) :
    let d : VectorAdditiveDriftData n := vectorMeasureDriftData μ β t ht
    let shift (q : Level) := vectorTimeShiftDriftData d (q : ℝ).toNNReal
    let A (q : Level) (s : ℝ) :=
      ‖(shift q).drift s.toNNReal p (Y s) - (shift v).drift s.toNNReal p (Y s)‖
    (∀ q, IntervalIntegrable (A q) volume 0 1) ∧
      Tendsto (fun q => ∫ s in (0 : ℝ)..1, A q s) (𝓝 v) (𝓝 0) := by
  intro d
  refine shiftedDrift_integral_of_ae d p v Y hY ?_
  have hCDF : ∀ᵐ s ∂volume, ContinuousAt (Paper.parisiCDF μ) ((v : ℝ) + s) := by
    have hc := (Paper.parisiCDF_monotone μ).countable_not_continuousAt
    have hcount := hc.preimage (show Function.Injective (fun s : ℝ => (v : ℝ) + s) from
      add_right_injective (v : ℝ))
    filter_upwards [hcount.ae_notMem volume] with s hs
    exact not_not.mp hs
  filter_upwards [hCDF] with s hs hsI
  have hs0 := (show s ∈ Ioc (0 : ℝ) 1 by
    simpa only [uIoc_of_le zero_le_one] using hsI).1.le
  exact shiftedDrift_continuousAt μ β t ht p (Y s) v s hs0 hs

private theorem continuous_restartEndpoint_of_forcing {n : ℕ}
    (d : VectorAdditiveDriftData n) (σ : ℝ) (p : Couplings n × ℝ)
    (x : Level → Field n) (hx : Continuous x) (W : VectorWienerPath n)
    (hforcing : ∀ (v : Level) (Y : ℝ → Field n), Continuous Y →
      let shift (q : Level) := vectorTimeShiftDriftData d (q : ℝ).toNNReal
      let A (q : Level) (s : ℝ) :=
        ‖(shift q).drift s.toNNReal p (Y s) - (shift v).drift s.toNNReal p (Y s)‖
      (∀ q, IntervalIntegrable (A q) volume 0 1) ∧
        Tendsto (fun q => ∫ s in (0 : ℝ)..1, A q s) (𝓝 v) (𝓝 0)) :
    Continuous (fun q : Level =>
      vectorNoiseRestartStatePath d σ q ((p, x q), W) (1 - (q : ℝ))) := by
  let shift (q : Level) := vectorTimeShiftDriftData d (q : ℝ).toNNReal
  let elapsed (q : Level) : ℝ := 1 - (q : ℝ)
  let path (q : Level) := vectorNoiseStatePath (shift q) σ 1 ((p, x q), W)
  have helapsed (q : Level) : elapsed q ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr q.property.2, sub_le_self 1 q.property.1⟩
  have heq (q : Level) : vectorNoiseRestartStatePath d σ q ((p, x q), W)
      (elapsed q) = path q (elapsed q) := by
    have hH : (vectorRestartHorizon q : ℝ) = elapsed q :=
      Real.coe_toNNReal _ (helapsed q).1
    have hHle : vectorRestartHorizon q ≤ 1 :=
      NNReal.coe_le_coe.mp (by simpa only [hH, NNReal.coe_one] using (helapsed q).2)
    exact vectorNoiseStatePath_horizon_eq (shift q) σ _ 1 hHle _ _
      ⟨(helapsed q).1, hH.ge⟩
  change Continuous (fun q => vectorNoiseRestartStatePath d σ q ((p, x q), W) (elapsed q))
  rw [show (fun q => vectorNoiseRestartStatePath d σ q ((p, x q), W) (elapsed q)) =
    (fun q => path q (elapsed q)) from funext heq]
  apply continuous_iff_continuousAt.mpr
  intro v
  have hpath : Continuous (path v) := continuous_vectorNoiseStatePath _ _ _ _
  let A (q : Level) (s : ℝ) :=
    ‖(shift q).drift s.toNNReal p (path v s) - (shift v).drift s.toNNReal p (path v s)‖
  have hforc : (∀ q, IntervalIntegrable (A q) volume 0 1) ∧
      Tendsto (fun q => ∫ s in (0 : ℝ)..1, A q s) (𝓝 v) (𝓝 0) :=
    hforcing v (path v) hpath
  obtain ⟨hAi, hA⟩ := hforc
  have hx0 : Tendsto (fun q => ‖x q - x v‖) (𝓝 v) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hx.tendsto v).sub (tendsto_const_nhds (x := x v))).norm
  let δ (q : Level) := ‖x q - x v‖ + ∫ s in (0 : ℝ)..1, A q s
  have hδ : Tendsto (fun q => δ q * Real.exp d.spatialLip) (𝓝 v) (𝓝 0) := by
    simpa only [δ, add_zero, zero_mul] using (hx0.add hA).mul_const (Real.exp d.spatialLip)
  have hdist : Tendsto (fun q => ‖path q (elapsed q) - path v (elapsed q)‖) (𝓝 v) (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ hδ
    intro q
    have h := norm_vectorNoiseStatePath_sub_le_of_trajectory_forcing
      (shift q) (shift v) σ 1 p p (x q) (x v) W (A q) (hAi q)
      (fun _ _ => norm_nonneg _) (fun r _ => by simp only [A, Real.toNNReal_coe, path, le_refl])
      (elapsed q) (helapsed q)
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (add_nonneg (norm_nonneg _)
      (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)))
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right d.spatialLip.coe_nonneg (helapsed q).2)
  have htime : Continuous elapsed := continuous_const.sub continuous_subtype_val
  exact tendsto_of_tendsto_of_dist ((hpath.comp htime).tendsto v) (by
    simpa only [dist_eq_norm, norm_sub_rev, Function.comp_def] using hdist)

private theorem continuous_restartEndpoint {n : ℕ} (μ : Paper.ParisiMeasure)
    (β t : ℝ) (ht : t ≤ 1) (p : Couplings n × ℝ) (x : Level → Field n)
    (hx : Continuous x) (W : VectorWienerPath n) :
    Continuous (fun q : Level =>
      vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht)
        (Real.sqrt ((1 - t) * β ^ 2)) q ((p, x q), W) (1 - (q : ℝ))) := by
  let d : VectorAdditiveDriftData n := vectorMeasureDriftData μ β t ht
  let σ := Real.sqrt ((1 - t) * β ^ 2)
  exact continuous_restartEndpoint_of_forcing d σ p x hx W
    (fun v Y hY => shiftedDrift_integral n μ β t ht p v Y hY)

private def restartMean (D : Trial) (F : Configuration D.N → ℝ) (q : Level)
    (z : Sample D) (W : VectorWienerPath D.N) : ℝ :=
  let state := cavityVectorEndpointAdvance D.profile.val D.β (oldTime D) (oldTimeBound D) q
    ((z.1.1, canonicalObservedState D q z), W)
  terminalMean (vectorTerminalExponent D.N D.β (oldTime D) state.1 state.2) F

private theorem prediction_eq_integral (D : Trial) (F : Configuration D.N → ℝ)
    (q : Level) (z : Sample D) :
    restartedSpinPrediction D F q z = ∫ W, restartMean D F q z W ∂vectorWienerMeasure D.N :=
  cavityVectorEndpointSpinKernel_mean _ _ _ _ q F _

private theorem abs_le_sum_abs {n : ℕ} (F : Configuration n → ℝ) (τ : Configuration n) :
    |F τ| ≤ ∑ σ, |F σ| :=
  Finset.single_le_sum (fun σ _ => abs_nonneg (F σ)) (Finset.mem_univ τ)

private theorem norm_restartMean_le (D : Trial) (F : Configuration D.N → ℝ)
    (q : Level) (z : Sample D) (W : VectorWienerPath D.N) :
    ‖restartMean D F q z W‖ ≤ ∑ σ, |F σ| := by
  rw [Real.norm_eq_abs]
  exact terminalMean_bound _ F _ (abs_le_sum_abs F)

private theorem prediction_continuous (D : Trial) (F : Configuration D.N → ℝ) (z : Sample D) :
    Continuous (fun q => restartedSpinPrediction D F q z) := by
  simp only [prediction_eq_integral]
  apply continuous_iff_continuousAt.mpr
  intro v
  have hm (q : Level) : Measurable (restartMean D F q z) :=
    (continuous_vectorTerminalMean_joint D.β (oldTime D) F).measurable.comp
      ((measurable_cavityVectorEndpointAdvance _ _ _ _ q).comp
        (measurable_const.prodMk measurable_id))
  have hstate : Continuous (fun q => canonicalObservedState D q z) :=
    (continuous_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) z.1).comp
      (continuous_real_toNNReal.comp continuous_subtype_val)
  have hc (W : VectorWienerPath D.N) : Continuous (fun q => restartMean D F q z W) :=
    (continuous_vectorTerminalMean_joint D.β (oldTime D) F).comp
      (continuous_const.prodMk (continuous_restartEndpoint _ _ _ _ z.1.1 _ hstate W))
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => ∑ σ, |F σ|)
    (.of_forall fun q => (hm q).aestronglyMeasurable)
    (.of_forall fun q => .of_forall fun W => norm_restartMean_le D F q z W)
    (integrable_const _) (.of_forall fun W => (hc W).tendsto v)

private theorem prediction_bound (D : Trial) (F : Configuration D.N → ℝ)
    (q : Level) (z : Sample D) :
    |restartedSpinPrediction D F q z| ≤ ∑ σ, |F σ| := by
  rw [prediction_eq_integral, ← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := vectorWienerMeasure D.N)
      (.of_forall (norm_restartMean_le D F q z))

private theorem prediction_measurable_at
    (hinv : ObservedPastIdentificationObservationInversionStatement)
    (D : Trial) (hρ : 0 < D.ρ) (F : Configuration D.N → ℝ) (q : Level) :
    Measurable[observedPast D q] (restartedSpinPrediction D F q) := by
  let μ := D.profile.val
  let t := oldTime D
  let ht := oldTimeBound D
  let r := (q : ℝ).toNNReal
  have hm : Measurable[vectorBrownianFiltration D.N r]
      (fun w : VectorDisorderBrownianSample D.N =>
        (w.1, vectorMeasureState μ D.β t ht r w)) :=
    (stronglyMeasurable_initialVectorDisorder D.N r).measurable.prodMk
      (stronglyAdapted_vectorMeasureState μ D.β t ht r).measurable
  have hm' : Measurable[vectorSpinPast D.N r]
      (fun z : Sample D => (z.1.1, vectorMeasureState μ D.β t ht r z.1)) :=
    hm.comp (comap_measurable Prod.fst)
  have hK : Measurable (fun x : VectorState D.N =>
      ∫ σ, F σ ∂cavityVectorEndpointSpinKernel μ D.β t ht q x) :=
    ((measurable_of_finite F).stronglyMeasurable.integral_kernel
      (κ := cavityVectorEndpointSpinKernel μ D.β t ht q)).measurable
  rw [(hinv D hρ q).1]
  exact hK.comp hm'

private theorem prediction_conditional_ae
    (hinv : ObservedPastIdentificationObservationInversionStatement)
    (D : Trial) (hρ : 0 < D.ρ) (F : Configuration D.N → ℝ) (q : Level) :
    restartedSpinPrediction D F q =ᵐ[physicalLaw D]
      (physicalLaw D)[(fun z : Sample D => F z.2) | observedPast D q] := by
  let μ := D.profile.val
  let β := D.β
  let t := oldTime D
  let ht := oldTimeBound D
  let a := D.s
  rw [(hinv D hρ q).1]
  symm
  exact (vectorMeasureSpinPathLaw_terminal_observable_condExp μ β t a ht q F).trans
    ((measurePreserving_vectorMeasureSpinPathLaw_fst μ β t a ht).quasiMeasurePreserving.ae
      (cavityVectorEndpointSpinKernel_conditional_mean μ β t a ht q F))

private theorem observedPast_le_ambient
    (hinv : ObservedPastIdentificationObservationInversionStatement)
    (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    observedPast D q ≤ (inferInstance : MeasurableSpace (Sample D)) := by
  rw [(hinv D hρ q).1]
  exact vectorSpinPast_le D.N _

private theorem observedPast_mono
    (hinv : ObservedPastIdentificationObservationInversionStatement)
    (D : Trial) (hρ : 0 < D.ρ) : Monotone (observedPast D) := by
  intro q r h
  rw [(hinv D hρ q).1, (hinv D hρ r).1]
  exact MeasurableSpace.comap_mono ((vectorBrownianFiltration D.N).mono
    (Real.toNNReal_le_toNNReal h))

private theorem completed_sets_mod_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) {s : Set Ω}
    (hs : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {U : Set Ω | P U = 0}] s) :
    ∃ B : Set Ω, MeasurableSet[m] B ∧ s =ᵐ[P] B := by
  have hle : m ⊔ MeasurableSpace.generateFrom {U : Set Ω | P U = 0} ≤
      eventuallyMeasurableSpace m (ae P) :=
    sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le fun _ hU =>
      ⟨∅, MeasurableSet.empty, ae_eq_empty.mpr hU⟩)
  exact hle s hs

private theorem completion_setIntegral {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) {s : Set Ω} {f : Ω → ℝ} (hs : MeasurableSet[m] s)
    (hf : Measurable[m] f) :
    (∫ ω : Ω in s, f ω ∂P.completion) = ∫ ω in s, f ω ∂P := by
  let mc := @NullMeasurableSpace.instMeasurableSpace Ω m P
  let Pc : @Measure Ω mc := P.completion
  have hm : m ≤ mc := le_eventuallyMeasurableSpace
  have htrim : Pc.trim hm = P :=
    @Measure.ext Ω m _ _ fun _ hU => trim_measurableSet_eq hm hU
  have hrestrict : (Pc.restrict s).trim hm = P.restrict s :=
    (restrict_trim hm Pc hs).symm.trans
      (congrArg (fun Q : @Measure Ω m => Q.restrict s) htrim)
  exact (integral_trim (β := Ω) (μ := Pc.restrict s) hm hf.stronglyMeasurable).trans
    (congrArg (fun Q : @Measure Ω m => ∫ ω, f ω ∂Q) hrestrict)

private theorem ae_condExp_augmented {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (filtration : Level → MeasurableSpace Ω) (hle : ∀ r, filtration r ≤ m) (hmono : Monotone filtration)
    {f : Ω → ℝ} {V : Level → Ω → ℝ} (C : ℝ)
    (hf : Measurable f) (hfbound : ∀ z, ‖f z‖ ≤ C)
    (hV : ∀ r, Measurable[filtration r] (V r)) (hVbound : ∀ r z, ‖V r z‖ ≤ C)
    (hraw : ∀ r, V r =ᵐ[P] P[f | filtration r])
    (hc : ∀ z, Continuous (fun r => V r z)) (q : Level) :
    V q =ᵐ[P.completion] P.completion[f | @augmentedPast Ω m P filtration q] := by
  let mc : MeasurableSpace Ω := @NullMeasurableSpace.instMeasurableSpace Ω m P
  let Pc : @Measure Ω mc := P.completion
  let completeAt (r : Level) := filtration r ⊔ MeasurableSpace.generateFrom {U : Set Ω | P U = 0}
  let past := @augmentedPast Ω m P filtration q
  let : @IsFiniteMeasure Ω mc Pc := ⟨measure_lt_top P univ⟩
  have hm : m ≤ mc := le_eventuallyMeasurableSpace
  have hVm (r : Level) : Measurable[m] (V r) := (hV r).mono (hle r) le_rfl
  have hVc (r : Level) : Measurable[mc] (V r) := (hVm r).mono hm le_rfl
  have hfi : Integrable f P :=
    (integrable_const C).mono' hf.aestronglyMeasurable (.of_forall hfbound)
  have hfic : Integrable f Pc :=
    (integrable_const C).mono' (hf.mono hm le_rfl).aestronglyMeasurable (.of_forall hfbound)
  have hVic : Integrable (V q) Pc :=
    (integrable_const C).mono' (hVc q).aestronglyMeasurable (.of_forall (hVbound q))
  have hpair (r : Level) (s : Set Ω) (hs : MeasurableSet[completeAt r] s) :
      (∫ z in s, V r z ∂Pc) = ∫ z in s, f z ∂Pc := by
    obtain ⟨B, hB, hSB⟩ := @completed_sets_mod_ae Ω m P (filtration r) s hs
    have hSB' : s =ᵐ[Pc] B := hSB
    have hBm : MeasurableSet[m] B := hle r B hB
    rw [Measure.restrict_congr_set hSB']
    calc
      _ = ∫ z in B, V r z ∂P := completion_setIntegral P hBm (hVm r)
      _ = ∫ z in B, (P[f | filtration r]) z ∂P :=
        integral_congr_ae (ae_restrict_of_ae (hraw r))
      _ = ∫ z in B, f z ∂P := setIntegral_condExp (hle r) hfi hB
      _ = _ := (completion_setIntegral P hBm hf).symm
  have hclosed (r : Level) : completeAt r ≤ mc :=
    sup_le ((hle r).trans hm) (MeasurableSpace.generateFrom_le fun _ hs =>
      NullMeasurableSet.of_null hs)
  have htop (hq : q = 1) : past = completeAt q := by
    exact ite_eq_left hq
  have hright (hq : q ≠ 1) :
      past = ⨅ r : {r : Level // q < r}, completeAt r.val := by
    exact ite_eq_right hq
  have hright_le (hq : q ≠ 1) (r : Level) (hr : q < r) : past ≤ completeAt r := by
    rw [hright hq]
    exact iInf_le (fun u : {u : Level // q < u} => completeAt u.val) ⟨r, hr⟩
  have hq_lt (hq : q ≠ 1) : q < 1 :=
    lt_of_le_of_ne (show q ≤ (1 : Level) from q.property.2) hq
  have hupper : past ≤ mc := by
    by_cases hq : q = 1
    · rw [htop hq]
      exact hclosed q
    · exact (hright_le hq 1 (hq_lt hq)).trans (hclosed 1)
  have hbelow : filtration q ≤ past := by
    by_cases hq : q = 1
    · rw [htop hq]
      exact le_sup_left
    · rw [hright hq]
      exact le_iInf fun r => (hmono r.property.le).trans le_sup_left
  change V q =ᵐ[Pc] Pc[f | past]
  refine ae_eq_condExp_of_forall_setIntegral_eq hupper hfic
    (fun _ _ _ => hVic.integrableOn) (fun s hs _ => ?_)
    ((hV q).mono hbelow le_rfl).stronglyMeasurable.aestronglyMeasurable
  by_cases hq : q = 1
  · rw [htop hq] at hs
    exact hpair q s hs
  · let : (𝓝[>] q).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hq_lt hq⟩
    have hlimit : Tendsto (fun r => ∫ z in s, V r z ∂Pc) (𝓝[>] q)
        (𝓝 (∫ z in s, V q z ∂Pc)) :=
      tendsto_integral_filter_of_dominated_convergence (fun _ => C)
        (.of_forall fun r => (hVc r).aestronglyMeasurable)
        (.of_forall fun r => .of_forall (hVbound r)) (integrable_const _)
        (.of_forall fun z => ((hc z).tendsto q).mono_left nhdsWithin_le_nhds)
    apply tendsto_nhds_unique_of_eventuallyEq hlimit tendsto_const_nhds
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi q) (a := q)] with r hr
    exact hpair r s (hright_le hq r hr s hs)

private theorem prediction_projection_ae
    (hinv : ObservedPastIdentificationObservationInversionStatement)
    (D : Trial) (hρ : 0 < D.ρ) (F : Configuration D.N → ℝ)
    (hc : ∀ z, Continuous (fun r => restartedSpinPrediction D F r z)) (q : Level) :
    restartedSpinPrediction D F q =ᵐ[physicalLaw D]
      physicalProjection D q (fun z : Sample D => F z.2) := by
  let : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact ae_condExp_augmented (physicalLaw D) (observedPast D) (observedPast_le_ambient hinv D hρ)
    (observedPast_mono hinv D hρ) (V := restartedSpinPrediction D F) (f := fun z => F z.2)
    (∑ σ, |F σ|) ((measurable_of_finite F).comp measurable_snd)
    (fun z => by simpa only [Real.norm_eq_abs] using abs_le_sum_abs F z.2)
    (prediction_measurable_at hinv D hρ F)
    (fun r z => by simpa only [Real.norm_eq_abs] using prediction_bound D F r z)
    (prediction_conditional_ae hinv D hρ F) hc q

end SKUpper

public theorem SKUpper.W.K_I_6_3_1f87a26231da.main :
    SKUpper.ObservedPastIdentificationObservationInversionStatement →
      SKUpper.ObservedPastIdentificationConditionalVersionStatement := by
  intro hinv _ D hρ F
  have hc := SKUpper.prediction_continuous D F
  have hm := SKUpper.prediction_measurable_at hinv D hρ F
  exact ⟨measurable_uncurry_of_continuous_of_measurable hc
      (fun q => (hm q).mono (SKUpper.observedPast_le_ambient hinv D hρ q) le_rfl),
    hc, SKUpper.prediction_bound D F, fun q => ⟨hm q,
      SKUpper.prediction_conditional_ae hinv D hρ F q,
      SKUpper.prediction_projection_ae hinv D hρ F hc q⟩⟩
