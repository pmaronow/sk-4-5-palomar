module
public import SKUpper.Statements.II.MarkedLimitParts

open QuantitativePaper SKUpper MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

noncomputable section

namespace SKUpper

private abbrev SpinIndex (N : ℕ) := Fin (Fintype.card (Configuration N))

private def upperThreshold {N : ℕ} (p : Configuration N → ℝ) (j : SpinIndex N) : ℝ :=
  ∑ i ∈ Finset.Iic j, p ((Fintype.equivFin (Configuration N)).symm i)

private def lowerThreshold {N : ℕ} (p : Configuration N → ℝ) (j : SpinIndex N) : ℝ :=
  ∑ i ∈ Finset.Iio j, p ((Fintype.equivFin (Configuration N)).symm i)

private def spinCandidates {N : ℕ} (p : Configuration N → ℝ) (u : ℝ) : Finset (SpinIndex N) :=
  Finset.univ.filter (fun j => u < upperThreshold p j)

private def selectSpin (N : ℕ) (s : Finset (SpinIndex N)) : Configuration N :=
  if h : s.Nonempty then (Fintype.equivFin (Configuration N)).symm (s.min' h) else fun _ => false

private theorem spin_eq_select {N : ℕ} (p : Configuration N → ℝ) (u : ℝ) :
    pinSpinFromUniform N p u = selectSpin N (spinCandidates p u) := by
  have h (j : SpinIndex N) : Finset.univ.filter (fun i => i ≤ j) = Finset.Iic j := by
    ext i
    simp
  have hs : spinCandidates p u = Finset.univ.filter (fun j : SpinIndex N =>
      u < ∑ i ∈ Finset.univ.filter (fun i => i ≤ j), p ((Fintype.equivFin (Configuration N)).symm i)) := by
    unfold spinCandidates
    exact Finset.filter_congr fun j _ => by rw [upperThreshold, h j]
  unfold selectSpin pinSpinFromUniform
  dsimp only
  rw [hs]

private theorem measurable_threshold {N : ℕ} {X : Type*} [MeasurableSpace X]
    {p : X → Configuration N → ℝ} (hp : ∀ σ, Measurable (fun x => p x σ))
    (j : SpinIndex N) : Measurable (fun x => upperThreshold (p x) j) :=
  Finset.measurable_sum _ fun _ _ => hp _

private theorem measurable_uniformSpin {N : ℕ} {X : Type*} [MeasurableSpace X]
    (p : X → Configuration N → ℝ) (hp : ∀ σ, Measurable (fun x => p x σ))
    (u : X → ℝ) (hu : Measurable u) :
    Measurable (fun x => pinSpinFromUniform N (p x) (u x)) := by
  let bits (x : X) (j : SpinIndex N) : Bool := if u x < upperThreshold (p x) j then true else false
  have hb : Measurable bits := measurable_pi_iff.2 fun j =>
    measurable_const.ite (measurableSet_lt hu (measurable_threshold hp j)) measurable_const
  let decode (b : SpinIndex N → Bool) := selectSpin N (Finset.univ.filter (fun j => b j = true))
  convert (measurable_of_finite decode).comp hb using 1
  ext x
  rw [spin_eq_select]
  congr 1
  ext j
  simp [spinCandidates, bits]

private theorem spin_eq_iff_interval {N : ℕ} {p : Configuration N → ℝ}
    (hp : ∀ σ, 0 ≤ p σ) (hsum : ∑ σ, p σ = 1) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (j : SpinIndex N) :
    pinSpinFromUniform N p u = (Fintype.equivFin (Configuration N)).symm j ↔
      u ∈ Ico (lowerThreshold p j) (upperThreshold p j) := by
  have : NeZero (Fintype.card (Configuration N)) := ⟨Fintype.card_ne_zero⟩
  let s := spinCandidates p u
  have hmem (i : SpinIndex N) : i ∈ s ↔ u < upperThreshold p i := by
    simp [s, spinCandidates]
  have htop : upperThreshold p (⊤ : SpinIndex N) = 1 := by
    rw [upperThreshold, Finset.Iic_top, Equiv.sum_comp, hsum]
  have hs : s.Nonempty := ⟨⊤, (hmem _).2 (htop ▸ hu.2)⟩
  rw [spin_eq_select, selectSpin, dite_eq_left hs,
    (Fintype.equivFin (Configuration N)).symm.injective.eq_iff]
  constructor
  · rintro rfl
    refine ⟨?_, (hmem _).1 (s.min'_mem hs)⟩
    by_cases hmin : IsMin (s.min' hs)
    · rw [lowerThreshold, hmin.eq_bot, Finset.Iio_bot, Finset.sum_empty]
      exact hu.1
    · rw [lowerThreshold, ← Finset.Iic_pred_eq_Iio_of_not_isMin hmin]
      apply le_of_not_gt
      intro h
      exact (Order.pred_lt_iff_not_isMin.2 hmin).not_ge (s.min'_le _ ((hmem _).2 h))
  · rintro ⟨hlo, hup⟩
    refine le_antisymm (s.min'_le _ ((hmem _).2 hup)) (le_of_not_gt fun h => ?_)
    have hsub : Finset.Iic (s.min' hs) ⊆ Finset.Iio j := fun i hi =>
      Finset.mem_Iio.2 ((Finset.mem_Iic.1 hi).trans_lt h)
    have hle : upperThreshold p (s.min' hs) ≤ lowerThreshold p j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hp _
    exact (not_lt_of_ge (hle.trans hlo)) ((hmem _).1 (s.min'_mem hs))

private abbrev uniformLaw : Measure ℝ := volume.restrict (Icc 0 1)

private theorem uniformSpin_mass {N : ℕ} {p : Configuration N → ℝ}
    (hp : ∀ σ, 0 ≤ p σ) (hsum : ∑ σ, p σ = 1) (σ : Configuration N) :
    uniformLaw {u | pinSpinFromUniform N p u = σ} = ENNReal.ofReal (p σ) := by
  let e := Fintype.equivFin (Configuration N)
  let j := e σ
  have hlo : 0 ≤ lowerThreshold p j := Finset.sum_nonneg fun i _ => hp _
  have hup : upperThreshold p j ≤ 1 := by
    rw [← hsum, ← Equiv.sum_comp e.symm p]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hp _
  have hEq : {u | pinSpinFromUniform N p u = σ} ∩ Ico (0 : ℝ) 1 =
      Ico (lowerThreshold p j) (upperThreshold p j) := by
    ext u
    constructor
    · rintro ⟨h, hu⟩
      exact (spin_eq_iff_interval hp hsum hu j).1 (by simpa [j, e] using h)
    · intro h
      have hu : u ∈ Ico (0 : ℝ) 1 := ⟨hlo.trans h.1, h.2.trans_le hup⟩
      exact ⟨by simpa [j, e] using (spin_eq_iff_interval hp hsum hu j).2 h, hu⟩
  change (volume.restrict (Icc (0 : ℝ) 1)) _ = _
  rw [← restrict_Ico_eq_restrict_Icc, Measure.restrict_apply' measurableSet_Ico, hEq, Real.volume_Ico]
  simp only [upperThreshold, lowerThreshold, Finset.Iic_eq_cons_Iio, Finset.sum_cons,
    j, e, Equiv.symm_apply_apply, add_sub_cancel_right]

private def terminalField (D : Trial) (x : VectorDisorderBrownianSample D.N) : Field D.N :=
  vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) 1 x

private def sampleWeights (D : Trial) (x : VectorDisorderBrownianSample D.N) :
    Configuration D.N → ℝ :=
  pinGibbsWeight D x.1 (terminalField D x)

private theorem measurable_sampleWeights (D : Trial) (σ : Configuration D.N) :
    Measurable (fun x => sampleWeights D x σ) := by
  have h (τ : Configuration D.N) :=
    (measurable_vectorTerminalExponent_state D.N D.β (oldTime D) τ).comp
      (measurable_vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D) 1)
  exact (Real.measurable_exp.comp (h σ)).div
    (Finset.measurable_sum _ fun τ _ => Real.measurable_exp.comp (h τ))

private theorem measurable_markedSpin (D : Trial) :
    Measurable (fun w : PinReference D.N => (pinMarkedSample D w).2) := by
  change Measurable (fun w : PinReference D.N =>
    pinSpinFromUniform D.N (sampleWeights D w.1) w.2)
  exact measurable_uniformSpin (N := D.N) (X := PinReference D.N)
    (fun w => sampleWeights D w.1)
    (fun σ => (measurable_sampleWeights D σ).comp measurable_fst) Prod.snd measurable_snd

private theorem map_pinMarkedSample (D : Trial) :
    Measure.map (pinMarkedSample D)
      ((pinReferenceLaw D.N).withDensity (fun w => ENNReal.ofReal (pinOldDensity D w))) =
      physicalLaw D := by
  let μ := vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s
  have : IsProbabilityMeasure μ :=
    vectorMeasureDisorderTilt_probability _ _ _ _ (oldTimeBound D)
  have hd : (pinReferenceLaw D.N).withDensity (fun w => ENNReal.ofReal (pinOldDensity D w)) =
      μ.prod uniformLaw := by
    have hdens : Measurable (fun x : VectorDisorderBrownianSample D.N =>
        ENNReal.ofReal (vectorMeasureOuterWeight D.profile.val D.β (oldTime D) D.s x.1)) :=
      ((measurable_vectorMeasureOuterWeight _ _ _ _ (oldTimeBound D)).comp measurable_fst).ennreal_ofReal
    exact (prod_withDensity_left (μ := vectorDisorderBrownianMeasure D.N) (ν := uniformLaw) hdens).symm
  let κ := (terminalSpinKernel
    (fun p : VectorState D.N => vectorTerminalExponent D.N D.β (oldTime D) p.1 p.2)
    (measurable_vectorTerminalExponent_state D.N D.β (oldTime D))).comap
    (vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D) 1)
    (measurable_vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D) 1)
  have hf (x : VectorDisorderBrownianSample D.N) :
      Measurable (pinSpinFromUniform D.N (sampleWeights D x)) :=
    (measurable_markedSpin D).comp measurable_prodMk_left
  have hκ (x : VectorDisorderBrownianSample D.N) :
      κ x = uniformLaw.map (pinSpinFromUniform D.N (sampleWeights D x)) := by
    rw [Measure.ext_iff_singleton]
    intro σ
    change (terminalPMF _).toMeasure {σ} = _
    rw [Measure.map_apply (hf x) (measurableSet_singleton σ),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ), terminalPMF, PMF.ofFintype_apply]
    exact (uniformSpin_mass (fun τ => (terminalWeight_pos _ τ).le) (terminalWeight_sum _) σ).symm
  change _ = Measure.compProd μ κ
  have hm : Measurable (pinMarkedSample D) := measurable_fst.prodMk (measurable_markedSpin D)
  ext A hA
  rw [hd, Measure.map_apply hm hA, Measure.prod_apply (hm hA), Measure.compProd_apply hA]
  refine lintegral_congr fun x => ?_
  rw [hκ x, Measure.map_apply (hf x) (measurable_prodMk_left hA)]
  rfl

private instance (N : ℕ) : IsFiniteMeasure (pinReferenceLaw N) := by
  unfold pinReferenceLaw
  infer_instance

private theorem ae_offThresholds (D : Trial) :
    ∀ᵐ w ∂pinReferenceLaw D.N, ∀ j : SpinIndex D.N,
      w.2 ≠ upperThreshold (sampleWeights D w.1) j := by
  rw [ae_all_iff]
  intro j
  have hm : MeasurableSet {w : PinReference D.N | w.2 ≠ upperThreshold (sampleWeights D w.1) j} :=
    (measurableSet_eq_fun measurable_snd
      (measurable_threshold (fun σ => (measurable_sampleWeights D σ).comp measurable_fst) j)).compl
  unfold pinReferenceLaw
  refine (Measure.ae_prod_iff_ae_ae hm).2 (.of_forall fun x => ?_)
  change ∀ᵐ y ∂uniformLaw, y ≠ upperThreshold (sampleWeights D x) j
  simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]

private theorem eventually_uniformSpin_eq {N : ℕ} {p : ℕ → Configuration N → ℝ}
    {q : Configuration N → ℝ} {u : ℝ}
    (hp : ∀ σ, Tendsto (fun n => p n σ) atTop (𝓝 (q σ)))
    (hu : ∀ j, u ≠ upperThreshold q j) :
    ∀ᶠ n in atTop, pinSpinFromUniform N (p n) u = pinSpinFromUniform N q u := by
  have hc (j : SpinIndex N) : ∀ᶠ n in atTop,
      u < upperThreshold (p n) j ↔ u < upperThreshold q j := by
    have ht : Tendsto (fun n => upperThreshold (p n) j) atTop (𝓝 (upperThreshold q j)) :=
      tendsto_finsetSum _ fun i _ => hp _
    rcases lt_or_gt_of_ne (hu j) with h | h
    · filter_upwards [ht.eventually (lt_mem_nhds h)] with n hn
      exact iff_of_true hn h
    · filter_upwards [ht.eventually (gt_mem_nhds h)] with n hn
      exact iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge h.le)
  filter_upwards [eventually_all.2 hc] with n hn
  simp only [spin_eq_select]
  congr 1
  ext j
  simpa [spinCandidates] using hn j

private theorem continuous_gibbsWeight (D : Trial) (g : Couplings D.N × ℝ) (σ : Configuration D.N) :
    Continuous (fun x : Field D.N => pinGibbsWeight D g x σ) := by
  have he (τ : Configuration D.N) :
      Continuous (fun x : Field D.N => vectorTerminalExponent D.N D.β (oldTime D) g x τ) := by
    simpa only [Function.comp_def, vectorTerminalLinear_apply] using
      (vectorTerminalLinear D.N D.β (oldTime D) τ).continuous.comp
        (continuous_const.prodMk continuous_id : Continuous (fun x : Field D.N => (g, x)))
  unfold pinGibbsWeight terminalWeight terminalPartition
  exact (Real.continuous_exp.comp (he σ)).div
    (continuous_finsetSum _ fun τ _ => Real.continuous_exp.comp (he τ))
    (fun x => (terminalPartition_pos (vectorTerminalExponent D.N D.β (oldTime D) g x)).ne')

private theorem terminalField_eq (D : Trial) (x : VectorDisorderBrownianSample D.N) :
    (pinObservables D 1 x).1 = terminalField D x := by
  have h : ((1 : Level) : ℝ).toNNReal = 1 := by simp
  simp only [pinObservables, terminalField, h]

private theorem exists_marked_subsequence {fixed : Set Level} (D : Trial) (M : RetainedMesh fixed)
    (hmove : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => pinReferenceLaw D.N {w | ∃ q : Level,
      δ < dist (pinObservables (pinRoundedTrial D M n) (M.round n q) w.1) (pinObservables D q w.1)})
      atTop (𝓝 0)) (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) {k : ℕ} (mark : Fin k → Level) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ w ∂pinReferenceLaw D.N,
      (∀ᶠ j in atTop, (pinMarkedSample (pinRoundedTrial D M (ns (ms j))) w).2 =
        (pinMarkedSample D w).2) ∧
      Tendsto (fun j i => pinObservables (pinRoundedTrial D M (ns (ms j)))
        (M.round (ns (ms j)) (mark i)) w.1)
        atTop (𝓝 (fun i => pinObservables D (mark i) w.1)) := by
  let label : Option (Fin k) → Level := fun i => i.elim 1 mark
  let f (n : ℕ) (w : PinReference D.N) (i : Option (Fin k)) :=
    pinObservables (pinRoundedTrial D M n) (M.round n (label i)) w.1
  let g (w : PinReference D.N) (i : Option (Fin k)) := pinObservables D (label i) w.1
  have hfg : TendstoInMeasure (pinReferenceLaw D.N) f atTop g := by
    refine tendstoInMeasure_iff_dist.2 fun ε hε => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hmove (ε / 2) (by positivity)) (fun _ => zero_le) fun n => measure_mono ?_
    intro w hw
    change ε ≤ dist (f n w) (g w) at hw
    change ∃ q : Level, ε / 2 < dist
      (pinObservables (pinRoundedTrial D M n) (M.round n q) w.1) (pinObservables D q w.1)
    by_contra! h
    have hd : dist (f n w) (g w) ≤ ε / 2 :=
      (dist_pi_le_iff (by positivity)).2 fun i => h (label i)
    exact (not_lt_of_ge hw) (hd.trans_lt (half_lt_self hε))
  obtain ⟨ms, hms, hpoint⟩ := (hfg.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hpoint, ae_offThresholds D] with w hw hu
  have hlevel (i : Option (Fin k)) : Tendsto (fun j => f (ns (ms j)) w i) atTop (𝓝 (g w i)) :=
    tendsto_pi_nhds.1 hw i
  have hterminal : Tendsto (fun j => terminalField (pinRoundedTrial D M (ns (ms j))) w.1)
      atTop (𝓝 (terminalField D w.1)) := by
    rw [← terminalField_eq D w.1]
    refine (hlevel none).fst_nhds.congr' (.of_forall fun j => ?_)
    change (pinObservables (pinRoundedTrial D M (ns (ms j))) (M.round (ns (ms j)) 1) w.1).1 = _
    rw [M.one]
    exact terminalField_eq (pinRoundedTrial D M (ns (ms j))) w.1
  refine ⟨eventually_uniformSpin_eq (fun σ => ?_) hu, tendsto_pi_nhds.2 fun i => hlevel (some i)⟩
  exact ((continuous_gibbsWeight D w.1.1 σ).tendsto _).comp hterminal

private theorem integrable_pinOldDensity (D : Trial) :
    Integrable (pinOldDensity D) (pinReferenceLaw D.N) := by
  have h : Integrable (vectorMeasureOuterWeight D.profile.val D.β (oldTime D) D.s)
      (completionLaw D.N) :=
    (integrable_exp_vectorMeasurePotential D.profile.val D.β (oldTime D) (oldTimeBound D) D.s 0).div_const _
  exact (h.comp_fst (vectorBrownianMeasure D.N)).comp_fst uniformLaw

private theorem measurable_fieldAt (D : Trial) (q : Level) :
    Measurable (vectorMeasureState (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal) :=
  (measurable_vectorMeasureJointState (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal).snd

private theorem measurable_spatial_observables (D : Trial) (q : Level) :
    (∀ i : Fin D.N, Measurable (fun w => spinMean D q w i)) ∧
      (∀ i j : Fin D.N, Measurable (fun w => spinHessian D q w i j)) := by
  have hparam : Measurable (fun w : VectorDisorderBrownianSample D.N =>
      (q, vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal w)) :=
    measurable_const.prodMk
      (measurable_vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal)
  constructor
  · intro i
    exact (adapted_vectorMeasureSpinMean_component D.profile.val D.β (oldTime D)
      (oldTimeBound D) q i).mono ((vectorBrownianFiltration D.N).le _) le_rfl
  · intro i j
    let v : Field D.N := EuclideanSpace.single j 1
    have hc : Continuous (fun p : Level × VectorParameter D.N =>
        vectorMeasureHessian D.profile.val D.β (oldTime D) p.1 p.2.1 p.2.2 v) :=
      (continuous_vectorMeasureHessian (n := D.N) D.profile.val D.β
        (oldTime D) (oldTimeBound D)).clm_apply (continuous_const (y := v))
    have h := (EuclideanSpace.proj i).continuous.measurable.comp (hc.measurable.comp hparam)
    dsimp only [Function.comp_def, vectorMeasureJointState] at h
    exact h

private theorem measurable_covariance_coord (D : Trial) (q : Level)
    (hRestart : Measurable (fun p : (Couplings D.N × ℝ) × Level × Field D.N =>
      pinRestartSpin D p.1 p.2.1 p.2.2))
    (hmean : ∀ i : Fin D.N, Measurable (fun w => spinMean D q w i))
    (i j : Fin D.N) : Measurable (fun w => spinCovariance D q w i j) := by
  let state := vectorMeasureState (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal
  let restartParam (w : VectorDisorderBrownianSample D.N) : (Couplings D.N × ℝ) × Level × Field D.N :=
    (w.1, q, state w)
  have hr : Measurable restartParam :=
    measurable_fst.prodMk (measurable_const.prodMk (measurable_fieldAt D q))
  have hkernel := hRestart.comp hr
  dsimp only [Function.comp_def, restartParam] at hkernel
  have hweight (σ : Configuration D.N) : Measurable (fun w => restartSpinWeight D q w σ) := by
    have h := ((Measure.measurable_coe (measurableSet_singleton σ)).comp hkernel).ennreal_toReal
    dsimp only [Function.comp_def] at h
    simpa only [restartSpinWeight, pinRestartSpin, state, measureReal_def] using h
  have hterm (σ : Configuration D.N) : Measurable (fun w =>
      Paper.spinSign (σ i) * Paper.spinSign (σ j) * restartSpinWeight D q w σ) :=
    (hweight σ).const_mul _
  have h := (Finset.measurable_sum Finset.univ fun σ _ => hterm σ).fun_sub ((hmean i).fun_mul (hmean j))
  simpa only [spinCovariance] using h

private theorem measurable_pinObservables (D : Trial) (q : Level)
    (hRestart : Measurable (fun p : (Couplings D.N × ℝ) × Level × Field D.N =>
      pinRestartSpin D p.1 p.2.1 p.2.2)) :
    Measurable (pinObservables D q) := by
  obtain ⟨hmean, hhess⟩ := measurable_spatial_observables D q
  unfold pinObservables
  refine (measurable_fieldAt D q).prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
  · exact measurable_pi_iff.2 hmean
  · exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 (hhess i)
  · exact measurable_pi_iff.2 fun i =>
      measurable_pi_iff.2 (measurable_covariance_coord D q hRestart hmean i)

private theorem tendsto_weighted_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : ℕ → Ω → ℝ} {b : Ω → ℝ} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}
    (ha : ∀ n, Integrable (a n) μ) (hb : Integrable b μ)
    (hL1 : Tendsto (fun n => ∫ w, |a n w - b w| ∂μ) atTop (𝓝 0))
    (hf : ∀ n, Measurable (f n)) (hC : ∀ n w, |f n w| ≤ C)
    (hpoint : ∀ᵐ w ∂μ, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    Tendsto (fun n => ∫ w, a n w * f n w ∂μ) atTop (𝓝 (∫ w, b w * g w ∂μ)) := by
  have hnorm (n : ℕ) : ∀ᵐ w ∂μ, ‖f n w‖ ≤ C :=
    .of_forall fun w => by simpa only [Real.norm_eq_abs] using hC n w
  have hmul (n) : Integrable (fun w => b w * f n w) μ :=
    hb.mul_bdd (hf n).aestronglyMeasurable (hnorm n)
  have hdiff (n) : Integrable (fun w => (a n w - b w) * f n w) μ :=
    ((ha n).sub hb).mul_bdd (hf n).aestronglyMeasurable (hnorm n)
  have hfixed : Tendsto (fun n => ∫ w, b w * f n w ∂μ) atTop (𝓝 (∫ w, b w * g w ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => ‖b w‖ * C)
      (fun n => (hmul n).aestronglyMeasurable) (hb.norm.mul_const C) (fun n => ?_) ?_
    · filter_upwards [hnorm n] with w hw
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    · filter_upwards [hpoint] with w hw
      exact hw.const_mul _
  have herror : Tendsto (fun n => ∫ w, (a n w - b w) * f n w ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (∫ w, |a n w - b w| ∂μ) * C)
      (fun n => ?_) (by simpa only [zero_mul] using hL1.mul_const C)
    rw [← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hdiff n).norm
      (((ha n).sub hb).abs.mul_const C) ?_)
    filter_upwards [hnorm n] with w hw
    rw [norm_mul, Real.norm_eq_abs (a n w - b w)]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have h := herror.add hfixed
  rw [zero_add] at h
  refine h.congr' (.of_forall fun n => ?_)
  rw [← integral_add (hdiff n) (hmul n)]
  exact integral_congr_ae (.of_forall fun w => by ring)

end SKUpper

public theorem SKUpper.markedLimitPinnedPosteriorLimit_of_deps :
    SKUpper.MarkedLimitMovingMarkedGridStatement →
    SKUpper.MarkedLimitShiftedStartingStateStatement →
    SKUpper.MarkedLimitPinnedPosteriorLimitStatement := by
  intro hgrid hrestart D hN hρ
  refine ⟨map_pinMarkedSample D, ?_⟩
  intro fixed M hM
  obtain ⟨_, _, _, hL1, hObs⟩ := hgrid.2 D hN hρ fixed M hM
  have hmove (δ : ℝ) (hδ : 0 < δ) := (hObs δ hδ).2
  let Dn := pinRoundedTrial D M
  constructor
  · apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, _, hpoint⟩ := exists_marked_subsequence D M hmove ns hns (k := 0) Fin.elim0
    refine ⟨ms, ?_⟩
    have hm (n : ℕ) : MeasurableSet {w : PinReference D.N |
        (pinMarkedSample (Dn (ns (ms n))) w).2 ≠ (pinMarkedSample D w).2} :=
      (measurableSet_eq_fun (measurable_markedSpin (Dn (ns (ms n)))) (measurable_markedSpin D)).compl
    simpa only [measure_empty] using
      (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hm (by
        filter_upwards [hpoint] with w hw
        simpa using hw.1) (μ := pinReferenceLaw D.N))
  · intro k mark F hF hcont ⟨C, hC⟩
    let f (n : ℕ) (w : PinReference D.N) :=
      F ((pinMarkedSample (Dn n) w).2, fun i => pinObservables (Dn n) (M.round n (mark i)) w.1)
    let g (w : PinReference D.N) :=
      F ((pinMarkedSample D w).2, fun i => pinObservables D (mark i) w.1)
    change Tendsto (fun n => ∫ w, pinOldDensity (Dn n) w * f n w ∂pinReferenceLaw D.N)
      atTop (𝓝 (∫ w, pinOldDensity D w * g w ∂pinReferenceLaw D.N))
    have hf (n : ℕ) : Measurable (f n) :=
      hF.comp ((measurable_markedSpin (Dn n)).prodMk (measurable_pi_iff.2 fun i =>
        (measurable_pinObservables (Dn n) (M.round n (mark i))
          (hrestart.2 (Dn n) hN hρ).2.2.1).comp measurable_fst))
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, hms, hpoint⟩ := exists_marked_subsequence D M hmove ns hns mark
    refine ⟨ms, tendsto_weighted_integral (fun n => integrable_pinOldDensity (Dn (ns (ms n))))
      (integrable_pinOldDensity D) (hL1.comp (hns.comp hms.tendsto_atTop))
      (fun n => hf (ns (ms n))) (fun _ _ => hC _) ?_⟩
    filter_upwards [hpoint] with w hw
    refine (((hcont (pinMarkedSample D w).2).tendsto _).comp hw.2).congr' ?_
    filter_upwards [hw.1] with j hj
    change F ((pinMarkedSample D w).2, _) =
      F ((pinMarkedSample (pinRoundedTrial D M (ns (ms j))) w).2, _)
    rw [hj]
