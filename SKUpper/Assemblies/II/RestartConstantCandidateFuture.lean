module
public import SKUpper.Assemblies.II.RestartConstantCandidateNative
public import SKUpper.Statements.II.MarkedLimitParts
public import SKUpper.Statements.II.RestartInnovationFiniteEventV2
public import FourPapersCommon.LocalExponentialScoreIntegral
public import FourPapersCommon.ConditionalPullback
public import QuantitativePaper.VectorCoordinateSmooth
public import QuantitativePaper.VectorTailScoreBounds
public import QuantitativePaper.VectorJointResponseSquareInterval
public import QuantitativeFollowup.AnisotropicRestartLevelContinuity
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup
open SpinGlass.Targets FourPapersCommon StochasticCalculus
open scoped BigOperators ENNReal NNReal Topology ContDiff

namespace SKUpper.W.K_II_13_1_constantV2_19f1171b5101

theorem integral_pinRestartTransition (D : Trial) (q r : Level) (hqr : q ≤ r)
    (g : Couplings D.N × ℝ) (x : Field D.N) (f : Field D.N → ℝ) (hf : Measurable f) :
    (∫ y, f y ∂pinRestartTransition D g q r x) =
      ∫ W, f (vectorNoiseRestartStatePath
        (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
        (Real.sqrt ((1 - oldTime D) * D.β^2)) q ((g, x), W) ((r : ℝ) - q))
        ∂vectorWienerMeasure D.N := by
  let advance (W : VectorWienerPath D.N) : Field D.N :=
    vectorNoiseRestartStatePath (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      (Real.sqrt ((1 - oldTime D) * D.β^2)) q ((g, x), W) ((r : ℝ) - q)
  have hm : Measurable advance := (measurable_uncurry_vectorNoiseRestartStatePath _ _ q).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  by_cases hrq : r ≤ q
  · obtain rfl := hqr.antisymm hrq
    have hconstant : pinRestartField D g q q x = fun _ => x := by
      funext w
      simp [pinRestartField]
    have he : pinRestartTransition D g q q x = Measure.dirac x := by
      rw [pinRestartTransition, hconstant, Measure.map_const, measure_univ, one_smul]
    rw [he, integral_dirac]
    simp only [sub_self]
    change f x = ∫ W, f (vectorNoiseRestartStatePath
      (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      (Real.sqrt ((1 - oldTime D) * D.β^2)) q ((g,x),W) 0) ∂vectorWienerMeasure D.N
    have hzero (W : VectorWienerPath D.N) :
        vectorNoiseRestartStatePath
          (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
          (Real.sqrt ((1 - oldTime D) * D.β^2)) q ((g,x),W) 0 = x := by
      unfold vectorNoiseRestartStatePath
      rw [vectorNoiseStatePath_equation _ _ _ _ 0 ⟨le_rfl, (vectorRestartHorizon q).coe_nonneg⟩]
      simp
    simp_rw [hzero, integral_const, probReal_univ, one_smul]
  · let record (w : VectorBrownianSample D.N) := vectorFutureBrownianPath (q : ℝ).toNNReal (g,w)
    have hWm : Measurable record := (measurable_vectorFutureBrownianPath _).comp measurable_prodMk_left
    have hW : HasLaw record (vectorWienerMeasure D.N) (vectorBrownianMeasure D.N) := by
      refine ⟨hWm.aemeasurable, ?_⟩
      change (vectorBrownianMeasure D.N).map
        (fun w i => canonicalFutureBrownianPath (q : ℝ).toNNReal (w i)) = _
      rw [vectorBrownianMeasure, Measure.pi_map_pi
        (fun _ => (measurable_canonicalFutureBrownianPath _).aemeasurable)]
      simp only [canonicalFutureBrownianPath_law]
      rfl
    have hc : (1 - oldTime D) * D.β^2 = fieldSpeed D.β D.ρ := by
      unfold oldTime fieldSpeed
      ring
    have he : pinRestartField D g q r x = advance ∘ record := by
      funext w
      simp only [pinRestartField, ite_eq_right hrq, advance, record, Function.comp_apply, hc]
    rw [pinRestartTransition, he, ← Measure.map_map hm hWm, hW.map_eq]
    exact integral_map_of_stronglyMeasurable hm hf.stronglyMeasurable

def restartNoise (D : Trial) (q : Level) (g : Couplings D.N × ℝ)
    (x : Field D.N) (W : VectorWienerPath D.N) (r : ℝ) : Field D.N :=
  vectorNoiseRestartStatePath
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β^2)) q ((g,x),W) r

theorem tendsto_restartNoise (D : Trial) (hρ : 0 < D.ρ)
    (p : Couplings D.N × ℝ) (W : VectorWienerPath D.N)
    {qs : ℕ → Level} {q : Level} (hqs : Tendsto qs atTop (𝓝 q))
    {xs : ℕ → Field D.N} {x : Field D.N} (hxs : Tendsto xs atTop (𝓝 x))
    {rs : ℕ → ℝ} {r : ℝ} (hrs : Tendsto rs atTop (𝓝 r))
    (hb : ∀ n, rs n ∈ Icc 0 (1-(qs n:ℝ))) (hr : r ∈ Icc 0 (1-(q:ℝ))) :
    Tendsto (fun n => restartNoise D (qs n) p (xs n) W (rs n)) atTop
      (𝓝 (restartNoise D q p x W r)) := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hβ : D.β ≠ 0 := D.positiveBeta.ne'
  let η := Real.sqrt ((1 - oldTime D) * D.β^2)
  have hη : η ≠ 0 := (Real.sqrt_pos.2 (mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hβ))).ne'
  let A := standardSKOffDiagonalModel D.N D.β (oldTime D) hβ ht
  let g : AnisotropicDisorder D.N := WithLp.toLp 2 (fun e =>
    (standardSKCouplingEquiv D.N e).elim p.1 (fun _ => 0))
  let p₀ : Couplings D.N × ℝ := (p.1,0)
  have hg : standardSKOffDiagonalCompression g = p₀ := by
    apply Prod.ext
    · funext e
      change (standardSKCouplingEquiv D.N ⟨e.1, e.2.le⟩).elim p.1 (fun _ => 0) = p.1 e
      simp [standardSKCouplingEquiv, e.2]
    · rfl
  have hpath (q' : Level) (x' : Field D.N) (s : ℝ) (hs : s ∈ Icc 0 (1-(q':ℝ))) :
      restartNoise D q' p x' W s = η • anisotropicRestartNoiseStatePath A D.profile.val q'
        ((g, η⁻¹ • x'), W) s := by
    have hH : s ∈ Icc (0:ℝ) (vectorRestartHorizon q') := by
      rwa [vectorRestartHorizon, Real.coe_toNNReal _ (sub_nonneg.mpr q'.property.2)]
    have hshift : restartNoise D q' p x' W s = restartNoise D q' p₀ x' W s := by
      unfold restartNoise vectorNoiseRestartStatePath
      apply vectorNoiseStatePath_drift_congr _ _ _ _ p p₀ x' W ?_ s hH
      intro u _ y
      change _ • vectorMeasureGradient D.profile.val D.β (oldTime D) _ p y =
        _ • vectorMeasureGradient D.profile.val D.β (oldTime D) _ p₀ y
      rw [vectorMeasureGradient_diagonal_shift D.profile.val D.β (oldTime D) (oldTimeBound D)]
    have he := standardSKOffDiagonalRestartNoiseState D.profile.val D.β (oldTime D)
      hβ ht q' g (η⁻¹ • x') W _ hH
    change _ = restartNoise D q' (standardSKOffDiagonalCompression g) (η • (η⁻¹ • x')) W s at he
    rw [hg, smul_smul, mul_inv_cancel₀ hη, one_smul] at he
    exact hshift.trans he.symm
  simp_rw [hpath _ _ _ (hb _), hpath q x r hr]
  exact (tendsto_anisotropicRestartNoiseStatePath_level A D.profile.val g hqs
    (hxs.const_smul η⁻¹) W hrs hb hr).const_smul η

set_option maxHeartbeats 800000 in
theorem continuous_fixedRestartSpinMean (D : Trial) (hρ : 0 < D.ρ)
    (p : Couplings D.N × ℝ) (q : Level) (d : Configuration D.N → ℝ) :
    Continuous (fun x => ∫ σ, d σ ∂pinRestartSpin D p q x) := by
  let F (y : VectorState D.N) := terminalMean (vectorTerminalExponent D.N D.β (oldTime D) y.1 y.2) d
  have hF : Continuous F := continuous_vectorTerminalMean_joint D.β (oldTime D) d
  have he (x : Field D.N) : (∫ σ, d σ ∂pinRestartSpin D p q x) =
      ∫ W, F (p, restartNoise D q p x W (1-(q:ℝ))) ∂vectorWienerMeasure D.N :=
    cavityVectorEndpointSpinKernel_mean D.profile.val D.β (oldTime D) (oldTimeBound D) q d (p,x)
  simp_rw [he]
  apply continuous_iff_seqContinuous.mpr
  intro xs x hx
  let K := ∑ σ : Configuration D.N, |d σ|
  have hb : 1 - (q : ℝ) ∈ Icc (0:ℝ) (1-(q:ℝ)) := ⟨sub_nonneg.mpr q.property.2, le_rfl⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => K)
  · intro n
    have hdata : Measurable (fun W : VectorWienerPath D.N => ((p, xs n), W)) :=
      measurable_const.prodMk measurable_id
    exact (hF.measurable.comp ((measurable_cavityVectorEndpointAdvance D.profile.val D.β
      (oldTime D) (oldTimeBound D) q).comp hdata)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact .of_forall fun W => terminalMean_bound _ d K (fun σ =>
      Finset.single_le_sum (fun τ _ => abs_nonneg (d τ)) (Finset.mem_univ σ))
  · exact .of_forall fun W => (hF.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      (tendsto_restartNoise D hρ p W tendsto_const_nhds hx tendsto_const_nhds (fun _ => hb) hb))

theorem continuous_restartFieldMean (D : Trial) (hρ : 0 < D.ρ)
    (p : Couplings D.N × ℝ) (r : Level) (x : Level → Field D.N) (hx : Continuous x)
    (f : Field D.N → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) :
    Continuous (fun q : Level => ∫ y, f y ∂pinRestartTransition D p (min q r) r (x (min q r))) := by
  have he (q : Level) := integral_pinRestartTransition D (min q r) r (min_le_right _ _)
    p (x (min q r)) f hf.measurable
  simp_rw [he]
  apply continuous_iff_seqContinuous.mpr
  intro qs q hqs
  let t (q : Level) := min q r
  have ht : Continuous t := continuous_id.min continuous_const
  have hlim : Tendsto (fun n => t (qs n)) atTop (𝓝 (t q)) := (ht.tendsto q).comp hqs
  have hb (q : Level) : (r : ℝ) - (t q : ℝ) ∈ Icc (0:ℝ) (1-(t q:ℝ)) :=
    ⟨sub_nonneg.mpr (min_le_right _ _), sub_le_sub_right r.property.2 _⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    exact (hf.measurable.comp ((measurable_uncurry_vectorNoiseRestartStatePath _ _ _).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => .of_forall fun _ => hC _
  · exact .of_forall fun W => (hf.tendsto _).comp
      (tendsto_restartNoise D hρ p W hlim ((hx.tendsto _).comp hlim)
        (tendsto_const_nhds.sub ((continuous_subtype_val.tendsto _).comp hlim))
        (fun n => hb (qs n)) (hb q))

set_option maxHeartbeats 1000000 in
theorem condExp_pinRestartTransition_tilted (D : Trial) (q r : Level) (hqr : q ≤ r)
    (f : VectorState D.N → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C) :
    let P := vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s
    let Z := vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D)
    P[f ∘ Z (r : ℝ).toNNReal | vectorBrownianFiltration D.N (q : ℝ).toNNReal] =ᵐ[P]
      fun w => ∫ y, f (w.1,y) ∂pinRestartTransition D w.1 q r (Z (q : ℝ).toNNReal w).2 := by
  let P₀ := vectorDisorderBrownianMeasure D.N
  let P := vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s
  let w (z : VectorDisorderBrownianSample D.N) := vectorMeasureOuterWeight
    D.profile.val D.β (oldTime D) D.s z.1
  let m := vectorBrownianFiltration D.N (q : ℝ).toNNReal
  let _ : MeasurableSpace (VectorDisorderBrownianSample D.N) := Prod.instMeasurableSpace
  let ht := oldTimeBound D
  let Z := vectorMeasureJointState (n := D.N) D.profile.val D.β (oldTime D) ht
  let F := f ∘ Z (r : ℝ).toNNReal
  have : IsProbabilityMeasure P := vectorMeasureDisorderTilt_probability _ _ _ _ ht
  have hwm : StronglyMeasurable[m] w :=
    (measurable_vectorMeasureOuterWeight _ _ _ _ ht).stronglyMeasurable.comp_measurable
      (stronglyMeasurable_initialVectorDisorder D.N _).measurable
  have hwg : Measurable w := (hwm.mono ((vectorBrownianFiltration D.N).le _)).measurable
  have hwn (z) : 0 ≤ w z :=
    div_nonneg (Real.exp_pos _).le (vectorMeasureOuterPartition_pos _ _ _ _ ht).le
  have hFm : Measurable F := hf.comp (measurable_vectorMeasureJointState _ _ _ ht _)
  have hF₀ : Integrable F P₀ := Integrable.of_bound hFm.aestronglyMeasurable C (.of_forall fun z => hC _)
  have hFP : Integrable F P := Integrable.of_bound hFm.aestronglyMeasurable C (.of_forall fun z => hC _)
  have hwF : Integrable (w * F) P₀ := by
    change Integrable (fun z => w z * F z) (vectorDisorderBrownianMeasure D.N)
    have he := (integrable_withDensity_iff_integrable_smul' hwg.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hFP
    exact he.congr (.of_forall fun z => by
      change (ENNReal.ofReal (w z)).toReal • F z = w z * F z
      rw [ENNReal.toReal_ofReal (hwn z), smul_eq_mul])
  have : IsFiniteMeasure (P₀.withDensity (fun z => ENNReal.ofReal (w z))) :=
    inferInstanceAs (IsFiniteMeasure P)
  have htilt : P[F | m] =ᵐ[P] P₀[F | m] :=
    condExp_withDensity_of_pastWeight m ((vectorBrownianFiltration D.N).le _) w F hwm hwn hF₀ hwF
  let u := ((r : ℝ) - q).toNNReal
  have hu : (u : ℝ) = (r : ℝ) - q := Real.coe_toNNReal _ (sub_nonneg.mpr hqr)
  have hH : u ≤ vectorRestartHorizon q := Real.toNNReal_mono (sub_le_sub_right r.property.2 _)
  have hsum : (q : ℝ).toNNReal + u = (r : ℝ).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal _ q.property.1, Real.coe_toNNReal _ r.property.1, hu]
    ring
  have hb := condExp_vectorAdditiveState_future (vectorMeasureDriftData D.profile.val D.β (oldTime D) ht)
    (Real.sqrt ((1 - oldTime D) * D.β^2)) 0 q u hH f hf C hC
  rw [hsum] at hb
  have hbP := (withDensity_absolutelyContinuous (μ := P₀)
    (f := fun z => ENNReal.ofReal (w z))).ae_eq hb
  refine htilt.trans (hbP.trans (.of_forall fun z => ?_))
  rw [hu]
  exact (integral_pinRestartTransition D q r hqr z.1 (Z (q : ℝ).toNNReal z).2
    (fun y => f (z.1,y)) (hf.comp (measurable_const.prodMk measurable_id))).symm

def restartFieldMean (D : Trial) (f : Level × VectorState D.N → ℝ)
    (z : (Couplings D.N × ℝ) × Level × Level × Field D.N) : ℝ :=
  ∫ y, f (z.2.2.1, (z.1, y)) ∂pinRestartTransition D z.1 z.2.1 z.2.2.1 z.2.2.2

theorem isProbabilityMeasure_pinRestartTransition
    (hMarked : MarkedLimitShiftedStartingStateStatement)
    (D : Trial) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (g : Couplings D.N × ℝ) (q r : Level) (x : Field D.N) :
    IsProbabilityMeasure (pinRestartTransition D g q r x) := by
  have hm : Measurable (pinRestartField D g q r x) :=
    (hMarked.2 D hn hρ).1.comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

theorem measurable_restartFieldMean (hMarked : MarkedLimitShiftedStartingStateStatement)
    (D : Trial) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ) (f : Level × VectorState D.N → ℝ)
    (hf : Measurable f) : Measurable (restartFieldMean D f) := by
  let K : Kernel ((Couplings D.N × ℝ) × Level × Level × Field D.N) (Field D.N) :=
    ⟨fun z => pinRestartTransition D z.1 z.2.1 z.2.2.1 z.2.2.2, (hMarked.2 D hn hρ).2.1⟩
  have : IsMarkovKernel K :=
    ⟨fun z => isProbabilityMeasure_pinRestartTransition hMarked D hn hρ z.1 z.2.1 z.2.2.1 z.2.2.2⟩
  have h : Measurable (fun z : ((Couplings D.N × ℝ) × Level × Level × Field D.N) × Field D.N =>
      f (z.1.2.2.1, (z.1.1, z.2))) :=
    hf.comp (measurable_fst.snd.snd.fst.prodMk (measurable_fst.fst.prodMk measurable_snd))
  exact (h.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

set_option maxHeartbeats 1400000 in
theorem condExp_pinRestartTransition_raw {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (X : ElapsedExperiment D Ω) (a q r : Level) (haq : a ≤ q) (hqr : q ≤ r)
    (hX : X.IsCompatible a) (f : VectorState D.N → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ z, ‖f z‖ ≤ C) :
    let Z (r : Level) (z : Sample D) := vectorMeasureJointState D.profile.val D.β
      (oldTime D) (oldTimeBound D) (r : ℝ).toNNReal z.1
    (X.law : Measure Ω)[(fun x => f (Z r (X.sample x))) | X.entry ⊔ observedContinuation X a q]
      =ᵐ[(X.law : Measure Ω)] fun x => restartFieldMean D (fun z => f z.2)
        ((X.sample x).1.1, q, r, (Z q (X.sample x)).2) := by
  let t := oldTime D
  let ht := oldTimeBound D
  let V := vectorMeasureJointState (n := D.N) D.profile.val D.β t ht
  let Z (r : Level) (z : Sample D) := V (r : ℝ).toNNReal z.1
  let F := f ∘ V (r : ℝ).toNNReal
  let M := vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β t D.s
  let u (z : Sample D) := restartFieldMean D (fun z => f z.2) (z.1.1, q, r, (Z q z).2)
  have hM : IsProbabilityMeasure M := vectorMeasureDisorderTilt_probability _ _ _ _ ht
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ ht
  have hF : Measurable F := hf.comp (measurable_vectorMeasureJointState _ _ _ ht _)
  have hFi : Integrable F M := Integrable.of_bound hF.aestronglyMeasurable C (.of_forall fun z => hC _)
  have hfst : MeasurePreserving Prod.fst (physicalLaw D) M :=
    measurePreserving_vectorMeasureSpinPathLaw_fst _ _ _ _ ht
  refine condExp_from_physical_raw X a q haq hX (F ∘ Prod.fst) u (hF.comp measurable_fst)
    (hfst.integrable_comp_of_integrable hFi) ?_ ?_ ?_
  · have hObs : MeasurableSpace.comap (X.futureRecord a) inferInstance ≥ observedContinuation X a r := by
      unfold observedContinuation
      apply iSup_le
      intro s
      have heval : Measurable (fun y : ({v : Level // a ≤ v} → Fin D.N → ℝ) ×
          Configuration D.N => y.1 ⟨s.val, s.property.1⟩) := (measurable_pi_apply _).comp measurable_fst
      exact (heval.comp (comap_measurable (X.futureRecord a))).comap_le
    exact ((hf.comp (observedJointState_measurable (X.entryPast a) X (haq.trans hqr) le_rfl)).mono
      (sup_le_sup_left hObs _) le_rfl).stronglyMeasurable
  · have hZ := observedJointState_measurable (X.entryPast a) X haq le_rfl
    have h := measurable_restartFieldMean hMarked D hn hρ (fun z => f z.2) (hf.comp measurable_snd)
    exact (h.comp (hZ.fst.prodMk (measurable_const.prodMk (measurable_const.prodMk hZ.snd)))).stronglyMeasurable
  · have hb := condExp_pinRestartTransition_tilted D q r hqr f hf C hC
    exact (condExp_comp_of_measurePreserving (physicalLaw D) M Prod.fst hfst
      (vectorBrownianFiltration D.N (q : ℝ).toNNReal) ((vectorBrownianFiltration D.N).le _)
      F hF hFi).trans (hfst.quasiMeasurePreserving.ae_eq_comp hb)

theorem measPreserving_completion_id {Ω : Type} [m₀ : MeasurableSpace Ω] (P : Measure Ω) :
    @MeasurePreserving (NullMeasurableSpace Ω P) Ω
      NullMeasurableSpace.instMeasurableSpace m₀ id P.completion P := by
  have hm : @Measurable (NullMeasurableSpace Ω P) Ω
      NullMeasurableSpace.instMeasurableSpace m₀ id := fun A hA => by
    change NullMeasurableSet A P
    exact hA.nullMeasurableSet
  refine ⟨hm, ?_⟩
  refine @Measure.ext Ω m₀ _ _ ?_
  intro A hA
  rw [Measure.map_apply hm hA]
  rfl

theorem setIntegral_completion {Ω : Type} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) {A : Set Ω} (hA : MeasurableSet A) (f : Ω → ℝ) (hf : StronglyMeasurable f) :
    (∫ x in A, f x ∂P.completion) = ∫ x in A, f x ∂P := by
  have hAp : MeasurableSet (α := NullMeasurableSpace Ω P) A := hA.nullMeasurableSet
  let φ : NullMeasurableSpace Ω P → Ω := id
  have hφ : MeasurePreserving φ P.completion P := measPreserving_completion_id P
  have h := integral_map_of_stronglyMeasurable (μ := P.completion) hφ.measurable (hf.indicator hA)
  rw [hφ.map_eq] at h
  calc
    _ = ∫ x : NullMeasurableSpace Ω P, A.indicator f x ∂P.completion :=
      (integral_indicator (μ := P.completion) hAp).symm
    _ = ∫ x, A.indicator f x ∂P := h.symm
    _ = _ := integral_indicator hA

theorem condExp_of_continuous_raw_version {Ω : Type} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (raw : Level → MeasurableSpace Ω)
    (hmono : Monotone raw) (hraw : ∀ r, raw r ≤ m₀)
    (a q : Level) (haq : a ≤ q) (f : Ω → ℝ) (hf : Measurable f) (hfi : Integrable f P)
    (v : Level → Ω → ℝ) (hv : ∀ r, a ≤ r → StronglyMeasurable[raw r] (v r))
    (hcond : ∀ r, a ≤ r → v r =ᵐ[P] P[f | raw r])
    (hcont : ∀ x, Continuous (fun r => v r x)) (K : ℝ)
    (hK : ∀ r x, ‖v r x‖ ≤ K)
    (hAug : @augmentedPast Ω m₀ P raw q ≤ @NullMeasurableSpace.instMeasurableSpace Ω m₀ P) :
    v q =ᵐ[P] @condExp (NullMeasurableSpace Ω P) ℝ (@augmentedPast Ω m₀ P raw q)
      NullMeasurableSpace.instMeasurableSpace _ _ P.completion f := by
  let μ : Measure (NullMeasurableSpace Ω P) := P.completion
  let m : MeasurableSpace (NullMeasurableSpace Ω P) := @augmentedPast Ω m₀ P raw q
  have : IsFiniteMeasure μ := ⟨measure_lt_top P univ⟩
  have hm (r : Level) (har : a ≤ r) :
      StronglyMeasurable[NullMeasurableSpace.instMeasurableSpace]
        (fun x : NullMeasurableSpace Ω P => v r x) :=
    (((hv r har).mono (hraw r)).measurable.nullMeasurable (μ := P)).measurable'.stronglyMeasurable
  have hvi : Integrable (fun x : NullMeasurableSpace Ω P => v q x) μ :=
    Integrable.of_bound (hm q haq).aestronglyMeasurable K (.of_forall (hK q))
  have hin : Integrable (fun x : NullMeasurableSpace Ω P => f x) μ :=
    (measPreserving_completion_id P).integrable_comp_of_integrable hfi
  have hle : raw q ≤ @augmentedPast Ω m₀ P raw q := by
    unfold augmentedPast
    split
    · exact le_sup_left
    · apply le_iInf
      intro r
      exact (hmono r.property.le).trans le_sup_left
  have hread (r : Level) (har : a ≤ r) (U : Set Ω)
      (hU : MeasurableSet[raw r ⊔ MeasurableSpace.generateFrom {U | P U = 0}] U) :
      (∫ x : NullMeasurableSpace Ω P in U, v r x ∂μ) =
        ∫ x : NullMeasurableSpace Ω P in U, f x ∂μ := by
    have hsub : raw r ⊔ MeasurableSpace.generateFrom {U | P U = 0}
        ≤ eventuallyMeasurableSpace (raw r) (ae P) :=
      sup_le le_eventuallyMeasurableSpace <| MeasurableSpace.generateFrom_le fun A hA =>
        ⟨∅, @MeasurableSet.empty Ω (raw r), ae_eq_empty.2 hA⟩
    have hSat : ∃ V : Set Ω, MeasurableSet[raw r] V ∧ U =ᵐ[P] V := hsub U hU
    obtain ⟨V, hV, heq⟩ := hSat
    have heqc : (U : Set (NullMeasurableSpace Ω P)) =ᵐ[μ] V := heq
    rw [Measure.restrict_congr_set (μ := μ) heqc]
    have hVm : MeasurableSet V := hraw r V hV
    calc
      _ = ∫ x in V, v r x ∂P := setIntegral_completion P hVm (v r) ((hv r har).mono (hraw r))
      _ = ∫ x in V, f x ∂P :=
        (integral_congr_ae (ae_restrict_of_ae (hcond r har))).trans
          (setIntegral_condExp (hraw r) hfi hV)
      _ = _ := (setIntegral_completion P hVm f hf.stronglyMeasurable).symm
  have hmle : m ≤ NullMeasurableSpace.instMeasurableSpace := hAug
  have : IsFiniteMeasure (μ.trim hmle) := isFiniteMeasure_trim hmle
  change v q =ᵐ[μ] @condExp (NullMeasurableSpace Ω P) ℝ m
    NullMeasurableSpace.instMeasurableSpace _ _ μ f
  refine ae_eq_condExp_of_forall_setIntegral_eq (μ := μ)
    hmle hin (fun U _ _ => hvi.integrableOn)
    ?_ ((hv q haq).mono hle).aestronglyMeasurable
  intro U hU _
  let V : Set Ω := U
  have hV : MeasurableSet[@augmentedPast Ω m₀ P raw q] V := hU
  by_cases hq : q = 1
  · have he : @augmentedPast Ω m₀ P raw q =
        raw q ⊔ MeasurableSpace.generateFrom {A | P A = 0} := by
      simp only [augmentedPast, hq, ite_true]
    exact hread q haq V (he ▸ hV)
  · have hq1 : q < 1 := lt_of_le_of_ne q.property.2 hq
    have he : @augmentedPast Ω m₀ P raw q =
        ⨅ r : {r : Level // q < r}, raw r.val ⊔ MeasurableSpace.generateFrom {A | P A = 0} := by
      simp only [augmentedPast, ite_eq_right hq]
    have hVm : ∀ r : {r : Level // q < r},
        MeasurableSet[raw r.val ⊔ MeasurableSpace.generateFrom {A | P A = 0}] V :=
      MeasurableSpace.measurableSet_iInf.mp (he ▸ hV)
    obtain ⟨ts, _, hts, htlim⟩ := exists_seq_strictAnti_tendsto' (α := ℝ) hq1
    let rs (n : ℕ) : Level := ⟨ts n, q.property.1.trans (hts n).1.le, (hts n).2.le⟩
    have hrs (n : ℕ) : q < rs n := (hts n).1
    have hlim : Tendsto rs atTop (𝓝 q) := tendsto_subtype_rng.mpr htlim
    have hh (n : ℕ) : (∫ x : NullMeasurableSpace Ω P in U, v (rs n) x ∂μ) =
        ∫ x : NullMeasurableSpace Ω P in U, f x ∂μ := by
      have hU' : MeasurableSet[raw (rs n) ⊔ MeasurableSpace.generateFrom {V | P V = 0}] U := by
        exact hVm ⟨rs n, hrs n⟩
      exact hread (rs n) (haq.trans (hrs n).le) U hU'
    have hDC : Tendsto (fun n => ∫ x : NullMeasurableSpace Ω P in U, v (rs n) x ∂μ) atTop
        (𝓝 (∫ x : NullMeasurableSpace Ω P in U, v q x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ : NullMeasurableSpace Ω P => K)
        (fun n => (hm (rs n) (haq.trans (hrs n).le)).aestronglyMeasurable)
        (integrable_const _) (fun n => .of_forall (hK (rs n)))
        (.of_forall fun x => ((hcont x).tendsto q).comp hlim)
    simp_rw [hh] at hDC
    exact (tendsto_nhds_unique tendsto_const_nhds hDC).symm

theorem observedContinuation_mono {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) : Monotone (observedContinuation X a) := by
  intro q r hqr
  unfold observedContinuation
  exact iSup_le fun u =>
    le_iSup_of_le ⟨u.val, u.property.1, u.property.2.trans hqr⟩ le_rfl

theorem observedContinuation_le_ambient {D : Trial} {Ω : Type} [m₀ : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) {a : Level} (hX : X.IsCompatible a) (q : Level) :
    observedContinuation X a q ≤ m₀ := by
  unfold observedContinuation
  apply iSup_le
  intro u
  have heval : Measurable (fun y : ({r : Level // a ≤ r} → Fin D.N → ℝ) × Configuration D.N =>
    y.1 ⟨u.val, u.property.1⟩) := (measurable_pi_apply _).comp measurable_fst
  exact (heval.comp hX.2.2.2.2.1).comap_le

set_option maxHeartbeats 1400000 in

theorem condExp_pinRestartTransition {D : Trial} {Ω : Type} [m₀ : MeasurableSpace Ω]
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (X : ElapsedExperiment D Ω) (a q r : Level) (haq : a ≤ q) (hqr : q ≤ r)
    (hX : X.IsCompatible a)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (hF : ∀ q, F q = X.past a (max a q))
    (f : VectorState D.N → ℝ) (hf : Measurable f) (hfc : ∀ g, Continuous (fun y => f (g,y)))
    (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C) :
    let Z (r : Level) (z : Sample D) := vectorMeasureJointState D.profile.val D.β
      (oldTime D) (oldTimeBound D) (r : ℝ).toNNReal z.1
    X.project a q (fun x => f (Z r (X.sample x)))
      =ᵐ[(X.law : Measure Ω)] fun x => restartFieldMean D (fun z => f z.2)
        ((X.sample x).1.1, q, r, (Z q (X.sample x)).2) := by
  let P := (X.law : Measure Ω)
  let raw (s : Level) := X.entry ⊔ observedContinuation X a s
  let Z (s : Level) (x : Ω) := vectorMeasureJointState D.profile.val D.β
    (oldTime D) (oldTimeBound D) (s : ℝ).toNNReal (X.sample x).1
  let f₀ (x : Ω) := f (Z r x)
  let v (s : Level) (x : Ω) := restartFieldMean D (fun z => f z.2)
    ((X.sample x).1.1, min s r, r, (Z (min s r) x).2)
  have hm : Monotone raw := fun _ _ h =>
    sup_le_sup_left (observedContinuation_mono X a h) X.entry
  have hraw (s : Level) : raw s ≤ m₀ :=
    sup_le hX.2.2.2.1 (observedContinuation_le_ambient X hX s)
  have hZ (s : Level) (hs : a ≤ s) : Measurable[raw s] (Z s) :=
    observedJointState_measurable X.entry X hs hX.2.2.1
  have hfs : Measurable f₀ := hf.comp ((hZ r (haq.trans hqr)).mono (hraw r) le_rfl)
  have hi : Integrable f₀ P := Integrable.of_bound hfs.aestronglyMeasurable C (.of_forall fun _ => hC _)
  have hv (s : Level) (hs : a ≤ s) : StronglyMeasurable[raw s] (v s) := by
    have hz := (hZ (min s r) (le_min hs (haq.trans hqr))).mono (hm (min_le_left _ _)) le_rfl
    exact ((measurable_restartFieldMean hMarked D hn hρ (fun z => f z.2) (hf.comp measurable_snd)).comp
      (hz.fst.prodMk (measurable_const.prodMk (measurable_const.prodMk hz.snd)))).stronglyMeasurable
  have hdiag (s : Level) (h : r ≤ s) : v s = f₀ := by
    funext x
    simp only [v, min_eq_right h, restartFieldMean]
    rw [((hMarked.2 D hn hρ).2.2.2.1 _ _ _).1, integral_dirac]
    rfl
  have hcond (s : Level) (hs : a ≤ s) : v s =ᵐ[P] P[f₀ | raw s] := by
    by_cases hsr : s ≤ r
    · simpa only [v, f₀, raw, Z, min_eq_left hsr] using
        (condExp_pinRestartTransition_raw hMarked hn hρ X a s r hs hsr hX f hf C hC).symm
    · have h := le_of_not_ge hsr
      rw [hdiag s h]
      exact .of_eq (condExp_of_stronglyMeasurable (hraw s)
        ((hf.comp (hZ r (haq.trans hqr))).stronglyMeasurable.mono (hm h)) hi).symm
  have hc (x : Ω) : Continuous (fun s => v s x) :=
    continuous_restartFieldMean D hρ (X.sample x).1.1 r _
      ((continuous_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (X.sample x).1).comp
        (continuous_real_toNNReal.comp continuous_subtype_val)) _ (hfc _) C (fun y => hC (_,y))
  have hb (s : Level) (x : Ω) : ‖v s x‖ ≤ C := by
    let K := pinRestartTransition D (X.sample x).1.1 (min s r) r (Z (min s r) x).2
    have : IsProbabilityMeasure K := isProbabilityMeasure_pinRestartTransition hMarked D hn hρ _ _ _ _
    exact (norm_integral_le_of_norm_le_const (μ := K) (.of_forall fun y => hC (_,y))).trans_eq
      (by rw [probReal_univ, mul_one])
  have hle : X.past a q ≤ @NullMeasurableSpace.instMeasurableSpace Ω m₀ P := by
    have hh := F.le q
    rwa [hF, max_eq_right haq] at hh
  have hv' : v q =ᵐ[P] X.project a q f₀ :=
    condExp_of_continuous_raw_version P raw hm hraw a q haq f₀ hfs hi v hv hcond hc C hb hle
  filter_upwards [hv'] with x hx
  rw [← hx]
  simp only [v, Z, min_eq_left hqr]

end SKUpper.W.K_II_13_1_constantV2_19f1171b5101
