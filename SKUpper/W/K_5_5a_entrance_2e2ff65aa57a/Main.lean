module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.II.MomentForkEntranceReceipt

noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open Set Filter
open scoped ENNReal NNReal Topology
namespace SKUpper

private abbrev disorderLaw (D : Trial) : Measure (VectorDisorderBrownianSample D.N) :=
  vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s

private abbrev stateAt (D : Trial) (q : Level) :=
  vectorMeasureJointState (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal

private abbrev endpoint (D : Trial) (r : Level) :=
  cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) r

private theorem physicalProbability (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem disorderProbability (D : Trial) : IsProbabilityMeasure (disorderLaw D) :=
  vectorMeasureDisorderTilt_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem physicalFst (D : Trial) :
    MeasurePreserving Prod.fst (physicalLaw D) (disorderLaw D) :=
  measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D)

private theorem indicatorOneBound {α : Type*} (A : Set α) (x : α) :
    ‖A.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

private def restartAdvance (D : Trial) (q r : Level)
    (p : VectorState D.N × VectorWienerPath D.N) : VectorState D.N :=
  (p.1.1, vectorNoiseRestartStatePath
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt (fieldSpeed D.β D.ρ)) q p ((r : ℝ) - q))

private theorem measurable_restartAdvance (D : Trial) (q r : Level) :
    Measurable (restartAdvance D q r) :=
  measurable_fst.fst.prodMk
    ((measurable_uncurry_vectorNoiseRestartStatePath _ _ q).comp
      (measurable_const.prodMk measurable_id))

private theorem branchMarkov (D : Trial) (q r : Level) :
    IsMarkovKernel (momentBranchKernel D q r) := by
  have := isMarkovKernel_independentNoiseKernel (vectorWienerMeasure D.N)
    (restartAdvance D q r) (measurable_restartAdvance D q r)
  change IsMarkovKernel
    (((independentNoiseKernel (vectorWienerMeasure D.N) (restartAdvance D q r)) ⊗ₖ
      Kernel.prodMkLeft (VectorState D.N) (endpoint D r)).comap
      (fun z : Sample D => stateAt D q z.1)
      ((measurable_vectorMeasureJointState _ _ _ _ _).comp measurable_fst))
  infer_instance

private def spinEvent (D : Trial) (r : Level) (A : Set (MomentBranch D))
    (x : VectorState D.N) : ℝ :=
  ∫ σ, A.indicator (fun _ => (1 : ℝ)) (x, σ) ∂endpoint D r x

private theorem measurable_spinEvent (D : Trial) (r : Level) {A : Set (MomentBranch D)}
    (hA : MeasurableSet A) : Measurable (spinEvent D r A) :=
  ((measurable_const.indicator hA).stronglyMeasurable.integral_kernel_prod_right'
    (κ := endpoint D r)).measurable

private theorem spinEventBound (D : Trial) (r : Level) (A : Set (MomentBranch D))
    (x : VectorState D.N) : ‖spinEvent D r A x‖ ≤ 1 := by
  simpa only [spinEvent, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := endpoint D r x) (C := 1)
      (.of_forall fun σ => indicatorOneBound A (x, σ)))

private theorem branchEventIntegral (D : Trial) (q r : Level) {A : Set (MomentBranch D)}
    (hA : MeasurableSet A) (z : Sample D) :
    (momentBranchKernel D q r z).real A =
      ∫ W, spinEvent D r A (restartAdvance D q r (stateAt D q z.1, W))
        ∂vectorWienerMeasure D.N := by
  let κ := independentNoiseKernel (vectorWienerMeasure D.N) (restartAdvance D q r)
  let η := Kernel.prodMkLeft (VectorState D.N) (endpoint D r)
  let x := stateAt D q z.1
  have : IsMarkovKernel κ := isMarkovKernel_independentNoiseKernel _ _
    (measurable_restartAdvance D q r)
  change ((κ ⊗ₖ η) x).real A = _
  have hInt : Integrable (A.indicator (fun _ => (1 : ℝ))) ((κ ⊗ₖ η) x) :=
    (integrable_const _).indicator hA
  calc
    _ = ∫ p, A.indicator (fun _ => (1 : ℝ)) p ∂(κ ⊗ₖ η) x := by
      rw [integral_indicator_const 1 hA, smul_eq_mul, mul_one]
    _ = ∫ y, spinEvent D r A y ∂κ x := by
      simpa only [η, Kernel.prodMkLeft_apply, spinEvent] using integral_compProd hInt
    _ = _ := by
      rw [show κ x = _ from independentNoiseKernel_apply _ _ (measurable_restartAdvance D q r) x]
      have hW : Measurable (fun w => restartAdvance D q r (x, w)) :=
        (measurable_restartAdvance D q r).comp measurable_prodMk_left
      exact integral_map hW.aemeasurable (measurable_spinEvent D r hA).aestronglyMeasurable

private abbrev initialWeight (D : Trial) (p : VectorDisorderBrownianSample D.N) : ℝ :=
  vectorMeasureOuterWeight D.profile.val D.β (oldTime D) D.s p.1

private theorem initialWeightPos (D : Trial) (p : VectorDisorderBrownianSample D.N) :
    0 < initialWeight D p :=
  div_pos (Real.exp_pos _) (vectorMeasureOuterPartition_pos _ _ _ _ (oldTimeBound D))

private theorem adapted_initialWeight (D : Trial) (q : Level) :
    Measurable[vectorBrownianFiltration D.N (q : ℝ).toNNReal] (initialWeight D) :=
  (measurable_vectorMeasureOuterWeight _ _ _ _ (oldTimeBound D)).comp
    (stronglyMeasurable_initialVectorDisorder D.N (q : ℝ).toNNReal).measurable

private theorem restartCondExp (D : Trial) {q r : Level} (hqr : q ≤ r)
    (f : VectorState D.N → ℝ) (hf : Measurable f) (hbound : ∀ x, ‖f x‖ ≤ 1) :
    (disorderLaw D)[(fun p => f (stateAt D r p)) | vectorBrownianFiltration D.N (q : ℝ).toNNReal]
      =ᵐ[disorderLaw D] fun p =>
        ∫ W, f (restartAdvance D q r (stateAt D q p, W)) ∂vectorWienerMeasure D.N := by
  let P := vectorDisorderBrownianMeasure D.N
  let ambient : MeasurableSpace (VectorDisorderBrownianSample D.N) := inferInstance
  let V := vectorBrownianFiltration D.N (q : ℝ).toNNReal
  let _ : MeasurableSpace (VectorDisorderBrownianSample D.N) := ambient
  let F := fun p => f (stateAt D r p)
  have hF : Measurable F := hf.comp (measurable_vectorMeasureJointState _ _ _ _ _)
  have hV := (vectorBrownianFiltration D.N).le (q : ℝ).toNNReal
  have hQ : IsProbabilityMeasure (disorderLaw D) := disorderProbability D
  have hQfinite : IsFiniteMeasure (P.withDensity (fun x => ENNReal.ofReal (initialWeight D x))) := by
    change IsFiniteMeasure (disorderLaw D)
    infer_instance
  have hFQ : Integrable F (disorderLaw D) :=
    bounded_real_integrable F hF 1 (fun p => hbound _)
  have hw := adapted_initialWeight D q
  have hwm := hw.mono hV le_rfl
  have hwF : Integrable (initialWeight D * F) P := by
    change Integrable (fun x => initialWeight D x * F x) P
    have he := (integrable_withDensity_iff_integrable_smul' hwm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hFQ
    simpa only [ENNReal.toReal_ofReal (initialWeightPos D _).le, smul_eq_mul, Pi.mul_apply]
      using he
  have hTilt : (disorderLaw D)[F | V] =ᵐ[disorderLaw D] P[F | V] :=
    condExp_withDensity_of_pastWeight V hV (initialWeight D) F hw.stronglyMeasurable
      (fun p => (initialWeightPos D p).le) (bounded_real_integrable F hF 1 (fun p => hbound _))
      hwF
  let u := ((r : ℝ) - q).toNNReal
  have hu : u ≤ vectorRestartHorizon q :=
    Real.toNNReal_mono (sub_le_sub_right r.property.2 _)
  have hsum : (q : ℝ).toNNReal + u = (r : ℝ).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal _ q.property.1,
      show (u : ℝ) = (r : ℝ) - q from Real.coe_toNNReal _ (sub_nonneg.mpr hqr),
      Real.coe_toNNReal _ r.property.1]
    ring
  have hBase := condExp_vectorAdditiveState_future
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) 0 q u hu f hf 1 hbound
  rw [hsum] at hBase
  have hSpeed : (1 - oldTime D) * D.β ^ 2 = fieldSpeed D.β D.ρ := by
    unfold oldTime fieldSpeed
    ring
  refine hTilt.trans ((withDensity_absolutelyContinuous P _).ae_eq ?_)
  simpa only [F, V, vectorMeasureJointState, vectorMeasureState, restartAdvance, ← hSpeed,
    show (u : ℝ) = (r : ℝ) - q from Real.coe_toNNReal _ (sub_nonneg.mpr hqr)] using hBase

private theorem branchCondExpAtLate (D : Trial) (r : Level) {A : Set (MomentBranch D)}
    (hA : MeasurableSet A) :
    (physicalLaw D)[(fun z => A.indicator (fun _ => (1 : ℝ)) (physicalBranchRecord D r z)) |
      brownianPast D r] =ᵐ[physicalLaw D] fun z => spinEvent D r A (stateAt D r z.1) := by
  let φ : Sample D × Configuration D.N → ℝ :=
    fun p => A.indicator (fun _ => (1 : ℝ)) (stateAt D r p.1.1, p.2)
  have hφ : StronglyMeasurable[(brownianPast D r).prod inferInstance] φ := by
    have hm : Measurable[brownianPast D r] (fun z : Sample D => stateAt D r z.1) :=
      (adapted_vectorMeasureJointState _ _ _ _ _).comp (comap_measurable Prod.fst)
    exact ((measurable_const.indicator hA).comp
      ((hm.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have hV := vectorSpinPast_le D.N (r : ℝ).toNNReal
  have hid : @Measurable (Sample D) (Sample D) inferInstance (brownianPast D r) id :=
    measurable_id'' hV
  have hPhysical : IsProbabilityMeasure (physicalLaw D) := physicalProbability D
  have hφi : Integrable (fun z : Sample D => φ (id z, z.2)) (physicalLaw D) :=
    bounded_real_integrable _ (hφ.measurable.comp (hid.prodMk measurable_snd)) 1
      (fun z => indicatorOneBound A _)
  have hCE := @condExp_prod_ae_eq_integral_condDistrib
    (Sample D) (Sample D) (Configuration D.N) ℝ
    inferInstance inferInstance inferInstance inferInstance inferInstance (physicalLaw D)
    inferInstance id Prod.snd (brownianPast D r) φ inferInstance inferInstance
    hid measurable_snd.aemeasurable hφ hφi
  have hKernel := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N) D.profile.val
    D.β (oldTime D) D.s (oldTimeBound D) r
  refine (show _ =ᵐ[physicalLaw D] (fun z =>
    ∫ σ, φ (z, σ) ∂terminalKernel D r z) from ?_).trans ?_
  · simp only [MeasurableSpace.comap_id, id_eq, terminalKernel, physicalLaw, brownianPast,
      vectorConditionalTerminalSpinKernel, Kernel.comap_apply, φ, stateAt,
      vectorMeasureJointState, physicalBranchRecord] at hCE ⊢
    exact hCE
  · filter_upwards [hKernel] with z hz
    change (∫ σ, φ (z, σ) ∂vectorConditionalTerminalSpinKernel _ _ _ _ _ r z) = _
    rw [hz]
    rfl

private theorem branchCondExpRaw (D : Trial) {q r : Level} (hqr : q ≤ r)
    {A : Set (MomentBranch D)} (hA : MeasurableSet A) :
    (fun z => (momentBranchKernel D q r z).real A) =ᵐ[physicalLaw D]
      (physicalLaw D)[(fun z => A.indicator (fun _ => (1 : ℝ)) (physicalBranchRecord D r z)) |
        brownianPast D q] := by
  let F := fun z : Sample D => A.indicator (fun _ => (1 : ℝ)) (physicalBranchRecord D r z)
  let G := fun p => spinEvent D r A (stateAt D r p)
  have hG : Measurable G :=
    (measurable_spinEvent D r hA).comp (measurable_vectorMeasureJointState _ _ _ _ _)
  have hPhysical : IsProbabilityMeasure (physicalLaw D) := physicalProbability D
  have hDisorder : IsProbabilityMeasure (disorderLaw D) := disorderProbability D
  have hV := (vectorBrownianFiltration D.N).le (q : ℝ).toNNReal
  have hmono : brownianPast D q ≤ brownianPast D r :=
    MeasurableSpace.comap_mono ((vectorBrownianFiltration D.N).mono (Real.toNNReal_mono hqr))
  have hTop : brownianPast D r ≤ (inferInstance : MeasurableSpace (Sample D)) :=
    vectorSpinPast_le D.N (r : ℝ).toNNReal
  have hTrim : IsFiniteMeasure ((physicalLaw D).trim hTop) := isFiniteMeasure_trim hTop
  have hTower := condExp_condExp_of_le (μ := physicalLaw D) (f := F) hmono hTop
  have hPull := condExp_comp_of_measurePreserving (physicalLaw D) (disorderLaw D) Prod.fst
    (physicalFst D) _ hV G hG (bounded_real_integrable G hG 1 (fun _ => spinEventBound D r A _))
  have hRestart := (physicalFst D).quasiMeasurePreserving.ae
    (restartCondExp D hqr (spinEvent D r A) (measurable_spinEvent D r hA) (spinEventBound D r A))
  have hVersion : (fun z : Sample D =>
      ((disorderLaw D)[G | vectorBrownianFiltration D.N (q : ℝ).toNNReal]) z.1)
      =ᵐ[physicalLaw D] fun z => (momentBranchKernel D q r z).real A := by
    filter_upwards [hRestart] with z hz
    exact hz.trans (branchEventIntegral D q r hA z).symm
  symm
  exact hTower.symm.trans ((condExp_congr_ae (branchCondExpAtLate D r hA)).trans
    (hPull.trans hVersion))

private theorem ae_disorderLaw_iff (D : Trial) {p : VectorDisorderBrownianSample D.N → Prop} :
    (∀ᵐ x ∂disorderLaw D, p x) ↔ ∀ᵐ x ∂vectorDisorderBrownianMeasure D.N, p x := by
  have hw : Measurable (initialWeight D) :=
    (adapted_initialWeight D 0).mono ((vectorBrownianFiltration D.N).le _) le_rfl
  change (∀ᵐ x ∂(vectorDisorderBrownianMeasure D.N).withDensity
    (fun x => ENNReal.ofReal (initialWeight D x)), p x) ↔ _
  rw [ae_withDensity_iff hw.ennreal_ofReal]
  exact eventually_congr (.of_forall fun x => by
    simp [(ENNReal.ofReal_pos.mpr (initialWeightPos D x)).ne'])

private theorem representCompletedSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) {S : Set Ω}
    (hS : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {E : Set Ω | P E = 0}] S) :
    ∃ T, MeasurableSet[m] T ∧ S =ᵐ[P] T := by
  have h : m ⊔ MeasurableSpace.generateFrom {E : Set Ω | P E = 0} ≤
      eventuallyMeasurableSpace m (ae P) :=
    sup_le le_eventuallyMeasurableSpace
      (MeasurableSpace.generateFrom_le fun _ hz => ⟨∅, MeasurableSet.empty, ae_eq_empty.mpr hz⟩)
  exact h S hS

set_option maxHeartbeats 1200000 in

private theorem representAugmentedSet (D : Trial) (q : Level) {S : Set (Sample D)}
    (hS : MeasurableSet[augmentedPast (physicalLaw D) (brownianPast D) q] S) :
    ∃ T, MeasurableSet[brownianPast D q] T ∧ S =ᵐ[physicalLaw D] T := by
  let completeAt (r : Level) :=
    brownianPast D r ⊔ MeasurableSpace.generateFrom {E : Set (Sample D) | physicalLaw D E = 0}
  by_cases hq : q = 1
  · have he : augmentedPast (physicalLaw D) (brownianPast D) q = completeAt q := by
      simp only [augmentedPast, ite_eq_left hq, completeAt]
    have hSq : MeasurableSet[completeAt q] S := he ▸ hS
    exact representCompletedSet (physicalLaw D) (brownianPast D q) hSq
  have hq1 : q < (1 : Level) := lt_of_le_of_ne q.property.2 hq
  let tail (r : {r : Level // q < r}) := completeAt r.val
  have he : augmentedPast (physicalLaw D) (brownianPast D) q = ⨅ r, tail r := by
    simp only [augmentedPast, ite_eq_right hq, tail, completeAt]
  let V := fun r : Level => vectorBrownianFiltration D.N (r : ℝ).toNNReal
  let P := vectorDisorderBrownianMeasure D.N
  have hV (r : Level) := (vectorBrownianFiltration D.N).le (r : ℝ).toNNReal
  have hLater (r : Level) (hr : q < r) :
      ∃ B, MeasurableSet[V r] B ∧ S =ᵐ[physicalLaw D] Prod.fst ⁻¹' B := by
    have hSr : MeasurableSet[completeAt r] S := iInf_le tail ⟨r, hr⟩ S (he ▸ hS)
    obtain ⟨T, hT, hST⟩ := representCompletedSet (physicalLaw D) (brownianPast D r) hSr
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hT
    exact ⟨B, hB, hST⟩
  obtain ⟨B, hB, hSB⟩ := hLater 1 hq1
  let F := B.indicator (fun _ => (1 : ℝ))
  have hF : MemLp F 2 P := memLp_indicator_const 2 (hV 1 _ hB) 1 (Or.inr (measure_ne_top _ _))
  let C := fun r : Level => conditionalBaseL2 (V r) (hV r) (hF.toLp F)
  have hUnit : V 1 = vectorBrownianFiltration D.N 1 := by
    unfold V
    rw [show ((1 : Level) : ℝ).toNNReal = 1 by simp]
  have hBunit : MeasurableSet[vectorBrownianFiltration D.N 1] B := hUnit ▸ hB
  have hC : Continuous C :=
    continuous_conditionalBaseL2_of_unitPast F (measurable_const.indicator hBunit) hF
  have hFixed (r : Level) (hr : q < r) : C r = hF.toLp F := by
    obtain ⟨B', hB', hSB'⟩ := hLater r hr
    have hB_eq : B =ᵐ[P] B' := by
      apply (ae_disorderLaw_iff D).mp
      change B =ᵐ[disorderLaw D] B'
      rw [eventuallyEqSet_iff, ← (physicalFst D).map_eq]
      exact (ae_map_iff (μ := physicalLaw D) (physicalFst D).measurable.aemeasurable
        ((hV 1 _ hB).iff (hV r _ hB'))).mpr (hSB.symm.trans hSB').mem_iff
    let F' := B'.indicator (fun _ => (1 : ℝ))
    have hFF' : F =ᵐ[P] F' := by
      filter_upwards [hB_eq.mem_iff] with x hx
      by_cases hb : x ∈ B
      · simp [F, F', hb, hx.mp hb]
      · simp [F, F', hb, mt hx.mpr hb]
    have hF' : Integrable F' P := (integrable_const 1).indicator (hV r _ hB')
    apply Lp.ext
    exact (conditionalBaseL2_ae (V r) (hV r) F hF).trans
      ((condExp_congr_ae hFF').trans (by
        rw [condExp_of_stronglyMeasurable (hV r) (measurable_const.indicator hB').stronglyMeasurable hF']
        exact hFF'.symm.trans hF.coeFn_toLp.symm))
  have hEq : C q = hF.toLp F := by
    have : NeBot (𝓝[>] q) := nhdsGT_neBot_of_exists_gt ⟨1, hq1⟩
    exact tendsto_nhds_unique_of_eventuallyEq hC.continuousAt.continuousWithinAt tendsto_const_nhds
      (mem_of_superset (self_mem_nhdsWithin : Ioi q ∈ 𝓝[>] q) fun r hr => hFixed r hr)
  have hCE : P[F | V q] =ᵐ[P] F := by
    have he := conditionalBaseL2_ae (V q) (hV q) F hF
    change (C q : VectorDisorderBrownianSample D.N → ℝ) =ᵐ[P] P[F | V q] at he
    rw [hEq] at he
    exact he.symm.trans hF.coeFn_toLp
  let Bq := {x | P[F | V q] x = 1}
  refine ⟨Prod.fst ⁻¹' Bq, (comap_measurable Prod.fst)
    (stronglyMeasurable_condExp.measurable (measurableSet_singleton 1)), hSB.trans ?_⟩
  have hBq : B =ᵐ[disorderLaw D] Bq := (ae_disorderLaw_iff D).mpr (by
    change B =ᵐ[P] Bq
    rw [eventuallyEqSet_iff]
    filter_upwards [hCE] with x hx
    change x ∈ B ↔ P[F | V q] x = 1
    by_cases hb : x ∈ B <;> simp [hx, F, hb])
  exact (physicalFst D).quasiMeasurePreserving.ae hBq

private theorem brownianPast_le_augmented (D : Trial) (q : Level) :
    brownianPast D q ≤ augmentedPast (physicalLaw D) (brownianPast D) q := by
  unfold augmentedPast
  split
  · exact le_sup_left
  · refine le_iInf fun r => le_sup_of_le_left ?_
    exact MeasurableSpace.comap_mono
      ((vectorBrownianFiltration D.N).mono (Real.toNNReal_mono r.property.le))

private theorem projection_eq_raw (D : Trial) (q : Level)
    (hPast : ∀ r, observedPast D r = brownianPast D r)
    {f : Sample D → ℝ} (hfm : Measurable f) (hf : Integrable f (physicalLaw D)) :
    (physicalLaw D)[f | brownianPast D q] =ᵐ[physicalLaw D] physicalProjection D q f := by
  let raw : MeasurableSpace (Sample D) := inferInstance
  let completed : MeasurableSpace (Sample D) :=
    @NullMeasurableSpace.instMeasurableSpace _ raw (physicalLaw D)
  let P : @Measure (Sample D) completed := (physicalLaw D).completion
  let V := @augmentedPast (Sample D) raw (physicalLaw D) (brownianPast D) q
  let G := (physicalLaw D)[f | brownianPast D q]
  have hBrownian := vectorSpinPast_le D.N (q : ℝ).toNNReal
  let _ : MeasurableSpace (Sample D) := completed
  have hRaw : raw ≤ completed := le_eventuallyMeasurableSpace
  have hV : V ≤ completed := fun S hS => by
    obtain ⟨T, hT, hST⟩ := representAugmentedSet D q hS
    exact ⟨T, hBrownian T hT, hST⟩
  have hTrim : P.trim hRaw = physicalLaw D :=
    @Measure.ext (Sample D) raw _ _ fun _ hS => trim_measurableSet_eq hRaw hS
  have hP : IsProbabilityMeasure P := ⟨(physicalProbability D).measure_univ⟩
  have hPhysical : IsProbabilityMeasure (physicalLaw D) := physicalProbability D
  have hG : StronglyMeasurable[brownianPast D q] G := stronglyMeasurable_condExp
  have hGi : Integrable G P :=
    integrable_of_integrable_trim hRaw (hTrim.symm ▸ integrable_condExp)
  have hfi : Integrable f P := integrable_of_integrable_trim hRaw (hTrim.symm ▸ hf)
  have hSet (T : Set (Sample D)) (hT : @MeasurableSet _ raw T) (g : Sample D → ℝ)
      (hg : @Measurable _ _ raw _ g) :
      (∫ z in T, g z ∂P) = ∫ z in T, g z ∂physicalLaw D := by
    rw [setIntegral_trim hRaw hg.stronglyMeasurable hT, hTrim]
  simp only [physicalProjection, show observedPast D = brownianPast D from funext hPast]
  change G =ᵐ[P] P[f | V]
  refine ae_eq_condExp_of_forall_setIntegral_eq hV hfi
    (fun S _ _ => hGi.integrableOn) ?_ (hG.mono (brownianPast_le_augmented D q)).aestronglyMeasurable
  intro S hS _
  obtain ⟨T, hT, hST⟩ := representAugmentedSet D q hS
  have hTraw := hBrownian T hT
  have hRest : P.restrict S = P.restrict T := Measure.restrict_congr_set hST
  rw [hRest, hSet T hTraw G (hG.mono hBrownian).measurable]
  have hCE := setIntegral_condExp hBrownian hf hT
  exact hCE.trans (hSet T hTraw f hfm).symm

end SKUpper

public theorem SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.main :
    SKUpper.SpinMomentsBracketsStatement → SKUpper.MomentForkEntranceReceiptOfDepsStatement := by
  intro h _ D hN hρ q r hqr
  have hPast := (h.1 D hN hρ).1
  refine ⟨branchMarkov D q r, ?_⟩
  intro A hA
  have hRecord : Measurable (physicalBranchRecord D r) :=
    ((measurable_vectorMeasureJointState _ _ _ _ _).comp measurable_fst).prodMk measurable_snd
  have hPhysical : IsProbabilityMeasure (physicalLaw D) := physicalProbability D
  have hm := (measurable_const.indicator hA : Measurable (A.indicator fun _ => (1 : ℝ))).comp hRecord
  have hi := (integrable_const (μ := physicalLaw D) (1 : ℝ)).indicator (hRecord hA)
  have hRaw := branchCondExpRaw D hqr hA
  refine ⟨?_, hRaw.trans (projection_eq_raw D q hPast hm hi)⟩
  rw [hPast q]
  exact hRaw
