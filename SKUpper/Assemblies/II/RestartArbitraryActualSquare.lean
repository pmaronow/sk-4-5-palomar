module
public import SKUpper.Assemblies.II.RestartArbitrarySquareFiber
public import SKUpper.Assemblies.II.RestartActualFiberTransfer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup StochasticCalculus
open SpinGlass SpinGlass.Targets
open scoped NNReal ENNReal BigOperators Topology

namespace SKUpper

set_option maxHeartbeats 1300000

theorem square_actual_state_data {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a) :
    let Y := fun (q : Level) (ω : Ω) =>
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        ((max a q : Level):ℝ).toNNReal (X.sample ω).1
    (∀ q, Measurable (Y q)) ∧ (∀ ω, Continuous (fun q => Y q ω)) := by
  intro Y
  refine ⟨?_, ?_⟩
  · intro q
    let r := ((max a q : Level):ℝ).toNNReal
    have hstate : Measurable (vectorMeasureState (n := D.N) D.profile.val D.β (oldTime D)
        (oldTimeBound D) r) :=
      ((stronglyAdapted_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) r).measurable).mono
        ((vectorBrownianFiltration D.N).le r) le_rfl
    exact hstate.comp hX.1.fst
  · intro ω
    have hc : Continuous (fun q : Level => ((max a q : Level):ℝ).toNNReal) :=
      continuous_real_toNNReal.comp (continuous_subtype_val.comp (continuous_const.max continuous_id))
    exact (continuous_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (X.sample ω).1).comp hc

theorem finiteRestartSquare_actual_raw_rectangle {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a) (hρ : 0 < D.ρ)
    {k : ℕ} (scheme : RSBScheme k) (hν : Paper.parisiSchemeMeasure scheme = D.profile.val)
    (selected : Configuration D.N → Bool) (s t : Level) (has : a ≤ s) (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[restartRawPast X a s] A) :
    let d (σ : Configuration D.N) : ℝ := if selected σ then 1 else 0
    let p₀ (q : Level) (ω : Ω) := physicalRestartSpinMean D d q (X.sample ω)
    let ζ₀ := finiteSquareActualCoefficient X a scheme selected
    (∫ ω in A, (p₀ t ω)^2 - (p₀ s ω)^2 ∂(X.law : Measure Ω)) =
      ∫ z in Ioc s t ×ˢ A, ‖ζ₀ z.1 z.2‖^2 ∂(elapsedMeasure a 1).prod (X.law : Measure Ω) := by
  intro d p₀ ζ₀
  let P : Measure Ω := X.law
  let W := VectorWienerPath D.N
  let S := Ω × W
  let mW : MeasurableSpace W := inferInstance
  let mS := X.entry.prod mW
  let : MeasurableSpace S := mS
  let clock := elapsedMeasure a 1
  let : IsFiniteMeasure clock := by
    unfold clock elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a:ℝ) ((1 : Level):ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  let g (z : S) := (X.restartEnteringState a z.1).1
  let Y := finiteSquareFiberState X a
  let V := X.stoppedWiener a
  let qG (q : Level) (z : S) := ∫ σ, d σ ∂pinRestartSpin D (g z) q (Y q z)
  let e (v : Level × S) :=
    ‖finiteSchemeRestartPredictableCoefficient scheme D.β (oldTime D) g selected Y v.1 v.2‖^2
  let f (z : S) := (qG t z)^2 - (qG s z)^2
  let h (z : S) := ∫ r in Ioc s t, e (r,z) ∂clock
  let F (u : Level × Ω) := ‖ζ₀ u.1 u.2‖^2
  have hd (σ : Configuration D.N) : ‖d σ‖ ≤ 1 := by dsimp [d]; split <;> norm_num
  have hV : Measurable V := (measurable_stopRestartWienerPath (elapsedWienerHorizon a)).comp
    ((measurable_vectorFutureBrownianPath _).comp hX.1.fst)
  have hpair : Measurable[m, mS] (fun ω => (ω,V ω)) :=
    ((@measurable_id Ω X.entry).mono hX.2.2.2.1 le_rfl).prodMk hV
  have hg : Measurable g := (measurable_restartEnteringState X a hX).fst.comp
    (@measurable_fst Ω W X.entry mW)
  have hY (q : Level) : Measurable (Y q) := finiteSquareFiberState_measurable X a hX q
  have hYc (z : S) : Continuous (fun q => Y q z) := finiteSquareFiberState_path_continuous X a z
  have he : Measurable e :=
    (finiteSchemeEnergy_data (0 : Measure S) scheme D.β (oldTime D) g hg selected Y hY hYc a).1
  have hqm (q : Level) : Measurable (qG q) := by
    let K := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
    exact ((measurable_of_finite d).stronglyMeasurable.integral_kernel (κ := K)).measurable.comp
      (hg.prodMk (hY q))
  have hf : Measurable f := ((hqm t).pow_const 2).sub ((hqm s).pow_const 2)
  have hh : Measurable h :=
    ((he.comp measurable_swap).stronglyMeasurable.integral_prod_right'
      (ν := clock.restrict (Ioc s t))).measurable
  have hqB (q : Level) (z : S) : ‖qG q z‖ ≤ 1 := by
    let K := pinRestartSpin D (g z) q (Y q z)
    have : IsProbabilityMeasure K := by unfold K pinRestartSpin; infer_instance
    simpa only [qG, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := K) (.of_forall hd)
  have hfI : Integrable (fun ω => f (ω,V ω)) P :=
    (integrable_square_of_bounded_one P _ ((hqm t).comp hpair) (fun ω => hqB t (ω,V ω))).sub
      (integrable_square_of_bounded_one P _ ((hqm s).comp hpair) (fun ω => hqB s (ω,V ω)))
  obtain ⟨hYA, hYCA⟩ := square_actual_state_data X a hX
  have hFi : Integrable F (clock.prod P) :=
    (finiteSchemeEnergy_data P scheme D.β (oldTime D) _
      (hX.1.fst.fst) selected _ hYA hYCA a).2
  have heq (q : Level) (haq : a ≤ q) (ω : Ω) : e (q,(ω,V ω)) = F (q,ω) := by
    unfold e F ζ₀ finiteSquareActualCoefficient
    let Y₀ (r : Level) (z : S) := vectorMeasureState D.profile.val D.β (oldTime D)
      (oldTimeBound D) ((max a r : Level):ℝ).toNNReal (X.sample z.1).1
    have hv : Y q (ω,V ω) = Y₀ q (ω,V ω) := by
      dsimp only [Y, V, Y₀]
      rw [max_eq_right haq]
      exact finiteSquareFiberState_eq_actual X haq ω
    rw [finiteSchemeCoefficient_congr_state scheme D.β (oldTime D) g selected Y Y₀ q (ω,V ω) hv]
    rfl
  have heqH (ω : Ω) : h (ω,V ω) = ∫ r in Ioc s t, F (r,ω) ∂clock :=
    setIntegral_congr_fun measurableSet_Ioc
      (fun r hr => heq r (has.trans (show s < r from hr.1).le) ω)
  have hhI : Integrable (fun ω => h (ω,V ω)) P := by
    simp_rw [heqH]
    exact (hFi.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).integral_prod_right
  have hNative (z : Ω) (B : Set (VectorDisorderBrownianSample D.N))
      (hB : MeasurableSet[vectorBrownianFiltration D.N (((s:ℝ)-(a:ℝ)).toNNReal)] B) :
      let V₀ (w : VectorDisorderBrownianSample D.N) :=
        stopRestartWienerPath (elapsedWienerHorizon a) (vectorCanonicalBrownianPath w.2)
      (∫ w in B, f (z,V₀ w) ∂vectorDisorderBrownianMeasure D.N) =
        ∫ w in B, h (z,V₀ w) ∂vectorDisorderBrownianMeasure D.N := by
    intro V₀
    let p := (X.restartEnteringState a z).1
    let x := (X.restartEnteringState a z).2
    let Fn := finiteRestartSquareNativeEnergy D scheme a p x selected
    have hMn (q : Level) (haq : a ≤ q) (w : VectorDisorderBrownianSample D.N) :
        qG q (z,V₀ w) = finiteRestartSquareMean D a p x selected q w := by
      dsimp only [qG, g, Y, V₀, p, x, finiteRestartSquareMean]
      rw [finiteSquareFiberState_eq_native X haq z w]
    have heN (q : Level) (haq : a ≤ q) (w : VectorDisorderBrownianSample D.N) :
        e (q,(z,V₀ w)) = Fn (q,w) := by
      let Y₀ (r : Level) (_ : S) := finiteRestartSquareState D a p x r w
      have hv : Y q (z,V₀ w) = Y₀ q (z,V₀ w) :=
        finiteSquareFiberState_eq_native X haq z w
      dsimp only [e]
      rw [finiteSchemeCoefficient_congr_state scheme D.β (oldTime D) g selected Y Y₀ q (z,V₀ w) hv]
      rfl
    have heR (w : VectorDisorderBrownianSample D.N) :
        h (z,V₀ w) = ∫ r in Ioc s t, Fn (r,w) ∂clock :=
      setIntegral_congr_fun measurableSet_Ioc
        (fun r hr => heN r (has.trans (show s < r from hr.1).le) w)
    simp_rw [f, hMn t (has.trans hst), hMn s has, heR]
    refine (finiteRestartSquare_native_rectangle D hρ scheme hν a p x selected s t has hst hB).trans ?_
    have hI := (finiteRestartSquareNativeEnergy_data D scheme a p x selected).2
    rw [← Measure.prod_restrict]
    exact integral_prod_symm _ (hI.mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))
  have hTransfer := setIntegral_actual_rawPast_eq_of_integrable_native_fiber X a s has hX
    (elapsedInnovation_indep_entry X a hρ hX) f h hf hh hfI hhI hNative hA
  have hMa (q : Level) (haq : a ≤ q) (ω : Ω) : qG q (ω,V ω) = p₀ q ω := by
    dsimp only [qG, g, Y, V, p₀, physicalRestartSpinMean]
    rw [finiteSquareFiberState_eq_actual X haq ω]
    rfl
  have hLEFT : (∫ ω in A, (p₀ t ω)^2 - (p₀ s ω)^2 ∂P) =
      ∫ ω in A, f (ω,V ω) ∂P := by
    apply integral_congr_ae
    refine .of_forall fun ω => ?_
    change _ = (qG t (ω,V ω))^2 - (qG s (ω,V ω))^2
    rw [hMa t (has.trans hst), hMa s has]
  refine hLEFT.trans (hTransfer.trans ?_)
  refine (integral_congr_ae (.of_forall heqH)).trans ?_
  rw [← Measure.prod_restrict]
  exact (integral_prod_symm _ (hFi.mono_measure
    (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))).symm

theorem finiteRestartSquare_actual_completed_rectangle {D : Trial} {Ω : Type}
    [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (hρ : 0 < D.ρ) {k : ℕ} (scheme : RSBScheme k) (hν : Paper.parisiSchemeMeasure scheme = D.profile.val)
    (selected : Configuration D.N → Bool) (s t : Level) (has : a ≤ s) (hst : s ≤ t)
    {A : Set (NullMeasurableSpace Ω (X.law : Measure Ω))}
    (hA : MeasurableSet[X.past a s] A) :
    let d (σ : Configuration D.N) : ℝ := if selected σ then 1 else 0
    let p₀ (q : Level) (ω : Ω) := physicalRestartSpinMean D d q (X.sample ω)
    let ζ₀ := finiteSquareActualCoefficient X a scheme selected
    (∫ ω in A, (p₀ t ω)^2 - (p₀ s ω)^2 ∂(X.law : Measure Ω).completion) =
      ∫ z in Ioc s t ×ˢ A, ‖ζ₀ z.1 z.2‖^2 ∂(elapsedMeasure a 1).prod (X.law : Measure Ω).completion := by
  intro d p₀ ζ₀
  rcases hst.lt_or_eq with hst | rfl
  · let P : Measure Ω := X.law
    let Ωc := NullMeasurableSpace Ω P
    let Q : Measure Ωc := P.completion
    let : IsFiniteMeasure Q := ⟨measure_lt_top P univ⟩
    let clock := elapsedMeasure a 1
    let : IsFiniteMeasure clock := by
      unfold clock elapsedMeasure
      let : IsFiniteMeasure (volume.restrict (Icc (a:ℝ) ((1:Level):ℝ))) :=
        isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
      exact Measure.isFiniteMeasure_map _ _
    let L (q : Level) (ω : Ω) := (p₀ t ω)^2 - (p₀ q ω)^2
    let f (u : Level × Ω) := ‖ζ₀ u.1 u.2‖^2
    let old (ω : Ω) := (X.sample ω).1.1
    let Y (r : Level) (ω : Ω) := vectorMeasureState D.profile.val D.β (oldTime D)
      (oldTimeBound D) ((max a r : Level):ℝ).toNNReal (X.sample ω).1
    obtain ⟨hY, hYC⟩ := square_actual_state_data X a hX
    have hg : Measurable old := hX.1.fst.fst
    obtain ⟨hf, hfi⟩ := finiteSchemeEnergy_data P scheme D.β (oldTime D) old hg selected Y hY hYC a
    let Φ : Level × Ωc → Level × Ω := Prod.map id id
    have hId : @MeasurePreserving Ωc Ω
        (@NullMeasurableSpace.instMeasurableSpace Ω m P) m id Q P := by
      have hm : @Measurable Ωc Ω (@NullMeasurableSpace.instMeasurableSpace Ω m P) m id :=
        fun A' hA' => by
          change NullMeasurableSet A' P
          exact hA'.nullMeasurableSet
      refine ⟨hm, ?_⟩
      refine @Measure.ext Ω m _ _ ?_
      intro A' hA'
      rw [Measure.map_apply hm hA']
      rfl
    have hΦ : MeasurePreserving Φ (clock.prod Q) (clock.prod P) :=
      (MeasurePreserving.id clock).prod hId
    have hfic : Integrable (fun u : Level × Ωc => f (u.1,u.2)) (clock.prod Q) :=
      hΦ.integrable_comp_of_integrable hfi
    have hm (q : Level) : Measurable (p₀ q) := by
      let r := (q : ℝ).toNNReal
      have hstate : Measurable (vectorMeasureState (n := D.N) D.profile.val D.β (oldTime D)
          (oldTimeBound D) r) :=
        ((stronglyAdapted_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) r).measurable).mono
          ((vectorBrownianFiltration D.N).le r) le_rfl
      have hy : Measurable (fun ω : Ω =>
          vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) r (X.sample ω).1) :=
        hstate.comp hX.1.fst
      let K := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
      exact ((measurable_of_finite d).stronglyMeasurable.integral_kernel (κ := K)).measurable.comp
        (hg.prodMk hy)
    have hMc (q : Level) : Measurable (fun ω : Ωc => p₀ q ω) :=
      (hm q).mono le_eventuallyMeasurableSpace le_rfl
    have hb (q : Level) (ω : Ω) : ‖p₀ q ω‖ ≤ 1 :=
      physicalRestartSpinMean_bound D d 1 (fun σ => by dsimp [d]; split <;> norm_num) q (X.sample ω)
    have hC (ω : Ω) : Continuous (fun q => p₀ q ω) :=
      physicalRestartSpinMean_continuous D hρ d (X.sample ω)
    have hCint := continuous_setIntegral_square_of_bounded_one Q A p₀ hMc hC hb
    have hSQi (q : Level) : Integrable (fun ω : Ωc => (p₀ q ω)^2) Q :=
      integrable_square_of_bounded_one Q _ (hMc q) (hb q)
    have hLlim : Tendsto (fun q => ∫ ω in A, L q ω ∂Q) (𝓝[>] s)
        (𝓝 (∫ ω in A, L s ω ∂Q)) := by
      simp_rw [L, integral_sub (hSQi t).integrableOn (hSQi _).integrableOn]
      exact tendsto_const_nhds.sub ((hCint.tendsto s).mono_left nhdsWithin_le_nhds)
    exact augmented_rectangle_test_of_raw P (restartRawPast X a)
      (fun q => restartRawPast_le_ambient X a q hX) clock L
      (fun q => ((hm t).pow_const 2).sub ((hm q).pow_const 2)) f hf hfi hfic hst hA
      (fun q hsq hqt B hB => finiteRestartSquare_actual_raw_rectangle
        X a hX hρ scheme hν selected q t (has.trans hsq.le) hqt hB) hLlim
  · simp

end SKUpper
