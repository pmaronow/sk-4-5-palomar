module
public import SKUpper.Statements.III.RetainedStemLawV2
public import SKUpper.Marked.GenealogyObservations
public import SKUpper.MarkedAdapters.RowLawsV3

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped BigOperators ENNReal Topology Classical
namespace SKUpper

private theorem physicalRow_admissible (D : Trial) : AdmissibleRow (physicalRow D) := by
  have hclock : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩,
    D.profile.property, fun _ => ?_, fun _ => ⟨by simp [physicalRow], ?_, ?_⟩⟩
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2)) (by positivity)
  · intro a b hab
    exact mul_le_mul_of_nonneg_left hab hclock
  · refine ⟨⟨fieldSpeed D.β D.ρ, hclock⟩, LipschitzWith.of_dist_le_mul (fun a b => ?_)⟩
    dsimp [physicalRow]
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hclock]
    exact le_rfl

private theorem augmentedPast_mono_prefix {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Level → MeasurableSpace Ω} (h : ∀ r, f r ≤ g r) (q : Level) :
    augmentedPast P f q ≤ augmentedPast P g q := by
  unfold augmentedPast
  split
  · exact sup_le_sup_right (h q) _
  · exact iInf_mono fun r => sup_le_sup_right (h r.val) _

private theorem prefix_le_augmentedPast {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {f : Level → MeasurableSpace Ω} (h : Monotone f) (q : Level) : f q ≤ augmentedPast P f q := by
  unfold augmentedPast
  split
  · exact le_sup_left
  · exact le_iInf fun r => (h r.property.le).trans le_sup_left

private theorem augmentedPast_le_ambient {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (hP : P.IsComplete) {f : Level → MeasurableSpace Ω} (h : ∀ r, f r ≤ m) (q : Level) :
    augmentedPast P f q ≤ m := by
  have hn : MeasurableSpace.generateFrom {A : Set Ω | P A = 0} ≤ m :=
    MeasurableSpace.generateFrom_le fun _ hA => @measurableSet_of_null _ m P _ hP hA
  unfold augmentedPast
  split
  · exact sup_le (h q) hn
  · rename_i hq
    have hq' : q < 1 := lt_of_le_of_ne (show q ≤ (1 : Level) from q.property.2) hq
    exact iInf_le_of_le ⟨1, hq'⟩ (sup_le (h 1) hn)

private theorem physicalRow_energy (D : Trial) (g : Couplings D.N) (x : Fin D.N → ℝ)
    (σ : Configuration D.N) :
    rowEnergy (physicalRow D) g x σ =
      vectorTerminalExponent D.N D.β (oldTime D) (g, 0) (WithLp.toLp 2 x) σ := by
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  unfold rowEnergy vectorTerminalExponent fieldDot energy Paper.skHamiltonian
  simp only [physicalRow, add_zero, zero_mul,
    Real.sqrt_div (mul_nonneg (sq_nonneg D.β) ht), Real.sqrt_mul (sq_nonneg D.β),
    Real.sqrt_sq D.positiveBeta.le]
  rw [add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem rowGibbs_eq_terminalLaw (D : Trial) (g : Couplings D.N) (x : Fin D.N → ℝ) :
    rowGibbs (physicalRow D) g x =
      terminalLaw (vectorTerminalExponent D.N D.β (oldTime D) (g, 0) (WithLp.toLp 2 x)) := by
  rw [rowGibbs]
  simp_rw [physicalRow_energy]
  apply Measure.ext_of_singleton
  intro σ
  rw [withDensity_apply _ (measurableSet_singleton σ)]
  simp [terminalLaw, terminalPMF, terminalWeight, terminalPartition]

private theorem receivingSpinKernel_one (D : Trial) (g : Couplings D.N) (x : Fin D.N → ℝ) :
    receivingSpinKernel D 1 g x = rowGibbs (physicalRow D) g x := by
  rw [rowGibbs_eq_terminalLaw, receivingSpinKernel]
  unfold QuantitativeFollowup.cavityVectorEndpointSpinKernel
  ext A hA
  rw [Kernel.comp_apply' _ _ _ hA, independentNoiseKernel_apply _ _
    (QuantitativeFollowup.measurable_cavityVectorEndpointAdvance _ _ _ _ _)]
  have hstep (W : VectorWienerPath D.N) :
      QuantitativeFollowup.cavityVectorEndpointAdvance D.profile.val D.β (oldTime D)
        (oldTimeBound D) 1 (((g, 0), WithLp.toLp 2 x), W) = ((g, 0), WithLp.toLp 2 x) := by
    unfold QuantitativeFollowup.cavityVectorEndpointAdvance vectorNoiseRestartStatePath
    change (_, vectorNoiseStatePath _ _ _ _ (1 - (1 : ℝ))) = _
    rw [sub_self, vectorNoiseStatePath_equation _ _ _ _ 0 (by simp)]
    simp
  simp_rw [hstep]
  simp [terminalSpinKernel]

private theorem receivingSpinKernel_one_eq_edge (D : Trial) (g : Couplings D.N)
    (x : Fin D.N → ℝ) : receivingSpinKernel D 1 g x =
    (freshEdge (physicalRow D) g 1 1 x).bind (fun w =>
      rowGibbs (physicalRow D) g (edgeField (physicalRow D) 1 x w 1)) := by
  have hfield (w : VectorBrownianSample D.N) : edgeField (physicalRow D) 1 x w 1 = x := by
    funext i
    simp [edgeField]
  simp_rw [receivingSpinKernel_one, hfield, Measure.bind_const]
  simp [freshEdge]

private theorem measurable_receivingSpinKernel (D : Trial) (r : Level) :
    Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) => receivingSpinKernel D r z.1 z.2) :=
  (QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D)
    (oldTimeBound D) r).measurable.comp
      ((measurable_fst.prodMk measurable_const).prodMk ((WithLp.measurable_toLp 2 _).comp measurable_snd))

private theorem receivingSpinKernel_probability (D : Trial) (r : Level) (g : Couplings D.N)
    (x : Fin D.N → ℝ) : IsProbabilityMeasure (receivingSpinKernel D r g x) := by
  unfold receivingSpinKernel
  infer_instance

private theorem representative_raw_ambient {Γ E : Type} [mΓ : MeasurableSpace Γ]
    [MeasurableSpace E] (D : Trial) (Q : ProbabilityMeasure Γ)
    (H : RepresentativeHistory Q (physicalRow D) E) (q : Level) :
    H.rawPrefix q ≤ mΓ := by
  have hg : Measurable (fun ω => (H.main ω).1) := H.sampleMeasurable.fst.fst
  have hx (r : Level) : Measurable (H.retainedStemField r) :=
    (measurable_fieldAlong _ _ _ _ _).comp
      (measurable_const.prodMk H.sampleMeasurable.fst.snd)
  have hspin (a : Fin H.arity) : Measurable (fun ω => spinAt (E := VectorBrownianSample D.N)
      (S := Configuration D.N) (H.tree.labels a) (H.main ω).2) :=
    (measurable_observationLeafSpin _ _).comp H.sampleMeasurable.fst.snd
  unfold RepresentativeHistory.rawPrefix revealedRawPrefix
  apply sup_le (sup_le (sup_le (measurable_iff_comap_le.mp hg) ?_) ?_) ?_
  · exact iSup_le fun t => measurable_iff_comap_le.mp (hx t.val)
  · exact iSup_le fun i => measurable_iff_comap_le.mp (hspin (H.side i.val))
  · exact iSup_le fun i => measurable_iff_comap_le.mp
      ((H.auxiliaryRevealMeasurable i.val).comp H.sampleMeasurable.snd)

private theorem fieldAlong_before {m j : ℕ} (R : CascadeRow m) {t : ℕ → Level}
    (ht : Antitone t) (T : FiniteTerminalGenealogy j) (a : SpinAddress T) (x : Fin m → ℝ)
    (z : FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T)
    (r : Level) (hr : r ≤ t j) : fieldAlong R t T a x z r = x := by
  induction T with
  | leaf => rfl
  | fork S T ihS ihT =>
    cases a with
    | inl a => exact ihS a z.1 hr
    | inr a => exact ihT a z.2 hr
  | @advance d T ih =>
    have hd : t (d+1) ≤ t d := ht (Nat.le_succ d)
    simp only [fieldAlong, ite_eq_left (hr.trans hd), observedSegment,
      min_eq_right (hr.trans hd), max_eq_left hr]
    funext i
    simp [edgeField]

private theorem continuous_fieldAlong {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (hpath : RowPathCompositionStatement) (g : Couplings m) {t : ℕ → Level} (ht : Antitone t)
    (T : FiniteTerminalGenealogy j) (a : SpinAddress T) (x : Fin m → ℝ)
    (z : FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T) :
    Continuous (fieldAlong R t T a x z) := by
  induction T generalizing x with
  | leaf => exact continuous_const
  | fork S T ihS ihT =>
    cases a with
    | inl a => exact ihS a x z.1
    | inr a => exact ihT a x z.2
  | @advance d T ih =>
    have hd : t (d+1) ≤ t d := ht (Nat.le_succ d)
    let y := edgeField R (t (d+1)) x z.1 (t d)
    have hleft : Continuous (observedSegment R (t (d+1)) (t d) x z.1) :=
      (hpath m R hR g (t (d+1)) (t d) (t d) x hd le_rfl).1 z.1
    simp only [fieldAlong]
    apply hleft.if_le (ih a y z.2) continuous_id continuous_const
    intro r hr
    change r = t d at hr
    subst r
    rw [fieldAlong_before R ht T a y z.2 _ le_rfl]
    simp [observedSegment, max_eq_right hd, y]

private theorem exists_ae_prefix_event {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (m : MeasurableSpace Ω) {s : Set Ω}
    (hs : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {A : Set Ω | P A = 0}] s) :
    ∃ t, MeasurableSet[m] t ∧ s =ᵐ[P] t := by
  let m' : MeasurableSpace Ω :=
    { MeasurableSet' := fun A => ∃ B, MeasurableSet[m] B ∧ A =ᵐ[P] B
      measurableSet_empty := ⟨∅, MeasurableSet.empty, .rfl⟩
      measurableSet_compl := fun _ ⟨B, hB, h⟩ => ⟨Bᶜ, hB.compl, h.compl⟩
      measurableSet_iUnion := by
        intro f hf
        choose g hg he using hf
        exact ⟨⋃ i, g i, MeasurableSet.iUnion hg, EventuallyEqSet.countable_iUnion he⟩ }
  have hle : (m ⊔ MeasurableSpace.generateFrom {A : Set Ω | P A = 0}) ≤ m' :=
    sup_le (fun A hA => ⟨A, hA, .rfl⟩)
      (MeasurableSpace.generateFrom_le fun _ hA => ⟨∅, @MeasurableSet.empty Ω m, ae_eq_empty.mpr hA⟩)
  exact hle _ hs

private theorem condExp_augmented_of_continuous {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hP : P.IsComplete)
    (raw : Level → MeasurableSpace Ω) (hmono : Monotone raw) (hsub : ∀ r, raw r ≤ mΩ)
    {Z : Ω → ℝ} (hZ : Integrable Z P) (p : Level → Ω → ℝ) (C : ℝ)
    (hB : ∀ r ω, ‖p r ω‖ ≤ C) (hm : ∀ r, Measurable[raw r] (p r))
    (hc : ∀ ω, Continuous (fun r => p r ω))
    (hcond : ∀ r, P[Z | raw r] =ᵐ[P] p r) (q : Level) :
    P[Z | augmentedPast P raw q] =ᵐ[P] p q := by
  have hmeas (r : Level) : Measurable (p r) := (hm r).mono (hsub r) le_rfl
  have hp (r : Level) : Integrable (p r) P := (integrable_const C).mono'
    (hmeas r).aestronglyMeasurable (.of_forall (hB r))
  have he (r : Level) (S : Set Ω)
      (hS : MeasurableSet[raw r ⊔ MeasurableSpace.generateFrom {A : Set Ω | P A = 0}] S) :
      (∫ ω in S, p r ω ∂P) = ∫ ω in S, Z ω ∂P := by
    obtain ⟨B, hB, hSB⟩ := exists_ae_prefix_event P (raw r) hS
    rw [setIntegral_congr_set hSB, setIntegral_congr_set hSB, ← setIntegral_condExp (hsub r) hZ hB]
    exact integral_congr_ae (ae_restrict_of_ae (hcond r).symm)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (augmentedPast_le_ambient P hP hsub q) hZ
    (fun _ _ _ => (hp q).integrableOn) ?_
    ((hm q).mono (prefix_le_augmentedPast P hmono q) le_rfl).aestronglyMeasurable).symm
  intro S hS _
  by_cases hq : q = 1
  · have hEq : augmentedPast P raw q = raw q ⊔ MeasurableSpace.generateFrom {A : Set Ω | P A = 0} := by
      unfold augmentedPast
      exact ite_eq_left hq
    exact he q S (hEq ▸ hS)
  · have hq' : q < 1 := lt_of_le_of_ne (show q ≤ (1 : Level) from q.property.2) hq
    have : (𝓝[>] q).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hq'⟩
    have ht : Tendsto (fun r => ∫ ω in S, p r ω ∂P) (𝓝[>] q)
        (𝓝 (∫ ω in S, p q ω ∂P)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      · exact .of_forall fun r => (hmeas r).aestronglyMeasurable
      · exact .of_forall fun r => .of_forall (hB r)
      · exact integrable_const C
      · exact .of_forall fun ω => ((hc ω).tendsto q).mono_left nhdsWithin_le_nhds
    have hv : ∀ᶠ r in 𝓝[>] q, (∫ ω in S, p r ω ∂P) = ∫ ω in S, Z ω ∂P := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      let fields := fun a : {a : Level // q < a} => raw a.val ⊔
        MeasurableSpace.generateFrom {A : Set Ω | P A = 0}
      have hEq : augmentedPast P raw q = ⨅ a, fields a := by
        unfold augmentedPast
        exact ite_eq_right hq
      have hle : augmentedPast P raw q ≤ fields ⟨r, hr⟩ := hEq.trans_le (iInf_le fields ⟨r, hr⟩)
      exact he r S (hle S hS)
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hv))

private theorem revealedRawPrefix_mono {Ω W X B : Type} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace B] (g : Ω → W) (x : Level → Ω → X)
    (n : ℕ) (time : Fin n → Level) (side : Fin n → Ω → B) :
    Monotone (revealedRawPrefix g x n time side) := by
  intro a b hab
  unfold revealedRawPrefix
  refine sup_le_sup (sup_le_sup_left ?_ _) ?_
  · exact iSup_le fun r => le_iSup (fun s : {s : Level // s ≤ b} =>
      MeasurableSpace.comap (x s.val) inferInstance) ⟨r.val, r.property.trans hab⟩
  · exact iSup_le fun i => le_iSup (fun j : {j : Fin n // time j ≤ b} =>
      MeasurableSpace.comap (side j.val) inferInstance) ⟨i.val, i.property.trans hab⟩

private theorem measurable_state_in_revealedRawPrefix {Ω W X B : Type}
    [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace B]
    (g : Ω → W) (x : Level → Ω → X) (n : ℕ) (time : Fin n → Level)
    (side : Fin n → Ω → B) (r : Level) :
    Measurable[revealedRawPrefix g x n time side r] (fun ω => (g ω, x r ω)) := by
  let G : MeasurableSpace Ω := MeasurableSpace.comap g inferInstance
  let F : MeasurableSpace Ω :=
    ⨆ t : {t : Level // t ≤ r}, MeasurableSpace.comap (x t.val) inferInstance
  let A : MeasurableSpace Ω :=
    ⨆ i : {i : Fin n // time i ≤ r}, MeasurableSpace.comap (side i.val) inferInstance
  change Measurable[(G ⊔ F) ⊔ A] (fun ω => (g ω, x r ω))
  have hL : G ⊔ F ≤ (G ⊔ F) ⊔ A := le_sup_left
  have hG : G ≤ G ⊔ F := le_sup_left
  have hF : F ≤ G ⊔ F := le_sup_right
  have hX : MeasurableSpace.comap (x r) inferInstance ≤ F :=
    le_iSup (fun t : {t : Level // t ≤ r} =>
      MeasurableSpace.comap (x t.val) inferInstance) ⟨r, le_rfl⟩
  exact (measurable_iff_comap_le.mpr (hG.trans hL)).prodMk
    (measurable_iff_comap_le.mpr (hX.trans (hF.trans hL)))

private theorem representativeRawPrefix_mono {Γ E : Type} [MeasurableSpace Γ]
    [MeasurableSpace E] {m : ℕ} {Q : ProbabilityMeasure Γ} {row : CascadeRow m}
    (H : RepresentativeHistory Q row E) :
    Monotone H.rawPrefix := by
  intro a b hab
  unfold RepresentativeHistory.rawPrefix
  refine sup_le_sup (revealedRawPrefix_mono _ _ _ _ _ hab) ?_
  exact iSup_le fun i => le_iSup (fun j : {j : Fin H.auxiliaryRevealCount //
      H.auxiliaryRevealAt j ≤ b} =>
    MeasurableSpace.comap (fun x => H.auxiliaryReveal j.val (H.auxiliary x)) inferInstance)
      ⟨i.val, i.property.trans hab⟩

private theorem compatibleContinuation_of_raw_integration {Γ Y : Type}
    [mΓ : MeasurableSpace Γ] [MeasurableSpace Y]
    (Q : ProbabilityMeasure Γ) (hQ : (Q : Measure Γ).IsComplete)
    (bare full : Level → MeasurableSpace Γ) (y : Γ → Y) (κ : Level → Γ → Measure Y)
    (hBareMono : Monotone bare) (hFullMono : Monotone full) (hRawLe : ∀ r, bare r ≤ full r)
    (hFullAmbient : ∀ r, full r ≤ mΓ) (hY : Measurable y)
    (hKernel : ∀ r, Measurable[bare r] (κ r)) (hProb : ∀ r ω, IsProbabilityMeasure (κ r ω))
    (hContinuous : ∀ A : Set Y, MeasurableSet A → ∀ ω,
      Continuous (fun r => (κ r ω).real A))
    (hIntegrate : ∀ (r : Level) (A : Set Y), MeasurableSet A →
      ∀ S : Set Γ, MeasurableSet[full r] S →
        (∫ ω in S, (κ r ω).real A ∂(Q : Measure Γ)) =
        ∫ ω in S, (if y ω ∈ A then (1 : ℝ) else 0) ∂(Q : Measure Γ))
    (q : Level) :
    CompatibleContinuation Q (augmentedPast (Q : Measure Γ) bare q)
      (augmentedPast (Q : Measure Γ) full q) y (κ q) := by
  let μ : Measure Γ := Q
  have hBareAmbient (r : Level) : bare r ≤ mΓ := (hRawLe r).trans (hFullAmbient r)
  refine ⟨augmentedPast_mono_prefix μ hRawLe q, augmentedPast_le_ambient μ hQ hFullAmbient q,
    hY, (hKernel q).mono (prefix_le_augmentedPast μ hBareMono q) le_rfl, hProb q, ?_⟩
  intro A hA
  let X := fun ω => if y ω ∈ A then (1 : ℝ) else 0
  let k := fun r ω => (κ r ω).real A
  have hX : Integrable X μ := by
    change Integrable ((y ⁻¹' A).indicator (fun _ => (1 : ℝ))) μ
    exact (integrable_const 1).indicator (hY hA)
  have hk (r : Level) : Measurable[bare r] (k r) :=
    ((Measure.measurable_coe hA).comp (hKernel r)).ennreal_toReal
  have hkBound (r : Level) (ω : Γ) : ‖k r ω‖ ≤ 1 := by
    have := hProb r ω
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ A)).trans_eq (by simp)
  have hRawCond (r : Level) (m : MeasurableSpace Γ) (hm₁ : bare r ≤ m)
      (hm₂ : m ≤ full r) : μ[X | m] =ᵐ[μ] k r := by
    have hm : m ≤ mΓ := hm₂.trans (hFullAmbient r)
    have hkmeas : Measurable[m] (k r) := (hk r).mono hm₁ le_rfl
    have hki : Integrable (k r) μ := (integrable_const 1).mono'
      (hkmeas.mono hm le_rfl).aestronglyMeasurable (.of_forall (hkBound r))
    exact (ae_eq_condExp_of_forall_setIntegral_eq hm hX
      (fun _ _ _ => hki.integrableOn) (fun S hS _ => hIntegrate r A hA S (hm₂ S hS))
      hkmeas.aestronglyMeasurable).symm
  exact ⟨condExp_augmented_of_continuous μ hQ bare hBareMono hBareAmbient hX k 1 hkBound hk
      (hContinuous A hA) (fun r => hRawCond r (bare r) le_rfl (hRawLe r)) q,
    condExp_augmented_of_continuous μ hQ full hFullMono hFullAmbient hX k 1 hkBound
      (fun r => (hk r).mono (hRawLe r) le_rfl) (hContinuous A hA)
      (fun r => hRawCond r (full r) (hRawLe r) le_rfl) q⟩

private theorem retainedStemRowSpin_eq (restart : RetainedStemRestartIdentificationV2Statement)
    (D : Trial) (hρ : 0 < D.ρ) (q : Level) (g : Couplings D.N) (x : Fin D.N → ℝ) :
    retainedStemRowSpin D q g x = receivingSpinKernel D q g x := by
  have hq : q ≤ (1 : Level) := q.property.2
  rcases hq.lt_or_eq with h | rfl
  · exact restart D hρ q h g x
  · exact (receivingSpinKernel_one_eq_edge D g x).symm

private theorem representative_bare_mono {Γ E : Type} [MeasurableSpace Γ] [MeasurableSpace E]
    {D : Trial} {Q : ProbabilityMeasure Γ} (H : RepresentativeHistory Q (physicalRow D) E) :
    Monotone H.retainedStemBarePrefix :=
  revealedRawPrefix_mono _ _ _ _ _

private theorem representative_bare_le_full {Γ E : Type} [MeasurableSpace Γ] [MeasurableSpace E]
    {D : Trial} {Q : ProbabilityMeasure Γ} (H : RepresentativeHistory Q (physicalRow D) E)
    (r : Level) :
    H.retainedStemBarePrefix r ≤ H.rawPrefix r := by
  unfold RepresentativeHistory.retainedStemBarePrefix RepresentativeHistory.rawPrefix
    revealedRawPrefix RepresentativeHistory.retainedStemField
  apply le_sup_of_le_left
  exact sup_le_sup_left (iSup_le fun i => Fin.elim0 i.val) _

private theorem representative_terminal_measurable {Γ E : Type} [MeasurableSpace Γ]
    [MeasurableSpace E] {D : Trial} {Q : ProbabilityMeasure Γ}
    (H : RepresentativeHistory Q (physicalRow D) E) :
    Measurable H.retainedStemTerminal :=
  (measurable_observationLeafSpin _ _).comp H.sampleMeasurable.fst.snd

private theorem representative_kernel_measurable {Γ E : Type} [mΓ : MeasurableSpace Γ]
    [mE : MeasurableSpace E] {D : Trial} {Q : ProbabilityMeasure Γ}
    (H : RepresentativeHistory Q (physicalRow D) E) (r : Level) :
    @Measurable Γ (Measure (Configuration D.N))
      (@RepresentativeHistory.retainedStemBarePrefix Γ E mΓ mE D Q H r) _
      (@RepresentativeHistory.retainedStemNativeKernel Γ E mΓ mE D Q H r) := by
  let g : Γ → Couplings D.N := fun ω => (H.main ω).1
  let x : Level → Γ → Fin D.N → ℝ := H.retainedStemField
  let m := @RepresentativeHistory.retainedStemBarePrefix Γ E mΓ mE D Q H r
  let f : Γ → Couplings D.N × (Fin D.N → ℝ) := fun ω => (g ω, x r ω)
  let k : Couplings D.N × (Fin D.N → ℝ) → Measure (Configuration D.N) :=
    fun z => receivingSpinKernel D r z.1 z.2
  have hs : @Measurable Γ _ m _ f :=
    measurable_state_in_revealedRawPrefix g x 0 Fin.elim0
      (fun i (_ : Γ) => Fin.elim0 (α := Unit) i) r
  change @Measurable Γ _ m _ (k ∘ f)
  exact @Measurable.comp Γ _ _ m _ _ k f (measurable_receivingSpinKernel D r) hs

private theorem representative_kernel_probability {Γ E : Type} [MeasurableSpace Γ]
    [MeasurableSpace E] {D : Trial} {Q : ProbabilityMeasure Γ}
    (H : RepresentativeHistory Q (physicalRow D) E) (r : Level) (ω : Γ) :
    IsProbabilityMeasure (H.retainedStemNativeKernel r ω) :=
  receivingSpinKernel_probability D r (H.main ω).1 (H.retainedStemField r ω)

private theorem representative_kernel_continuous {Γ E : Type} [MeasurableSpace Γ]
    [MeasurableSpace E] {D : Trial} {Q : ProbabilityMeasure Γ}
    (H : RepresentativeHistory Q (physicalRow D) E) (hρ : 0 < D.ρ)
    (continuousRestart : RetainedStemRestartContinuityV2Statement)
    (A : Set (Configuration D.N)) (hA : MeasurableSet A) (ω : Γ) :
    Continuous (fun r => (H.retainedStemNativeKernel r ω).real A) := by
  let x : Level → Fin D.N → ℝ := fun r => H.retainedStemField r ω
  let s : Level → Level × (Fin D.N → ℝ) := fun r => (r, x r)
  let f : Level × (Fin D.N → ℝ) → ℝ := fun z =>
    (receivingSpinKernel D z.1 (H.main ω).1 z.2).real A
  have hx : Continuous x :=
    continuous_fieldAlong (physicalRow D) (physicalRow_admissible D)
      Marked.rowPathCompositionV3 (H.main ω).1 H.tree.schedule.1 H.tree.tree
      (H.tree.labels H.stem) 0 (H.main ω).2
  have hs : Continuous s := continuous_id.prodMk hx
  have hf : Continuous f := continuousRestart D hρ (H.main ω).1 A hA
  change Continuous (f ∘ s)
  exact hf.comp hs

private theorem representative_kernel_raw {Γ E : Type} [MeasurableSpace Γ]
    [MeasurableSpace E] {D : Trial} {Q : ProbabilityMeasure Γ}
    (H : RepresentativeHistory Q (physicalRow D) E) (hρ : 0 < D.ρ)
    (restart : RetainedStemRestartIdentificationV2Statement)
    (raw : RetainedStemRawIntegrationV2Statement)
    (r : Level) (A : Set (Configuration D.N)) (hA : MeasurableSet A)
    (S : Set Γ) (hS : MeasurableSet[H.rawPrefix r] S) :
    (∫ ω in S, (H.retainedStemNativeKernel r ω).real A ∂(Q : Measure Γ)) =
      ∫ ω in S, (if H.retainedStemTerminal ω ∈ A then (1 : ℝ) else 0) ∂(Q : Measure Γ) := by
  refine (integral_congr_ae (.of_forall (fun ω =>
    congrArg (fun M : Measure (Configuration D.N) => M.real A)
      (retainedStemRowSpin_eq restart D hρ r (H.main ω).1 (H.retainedStemField r ω)).symm))).trans ?_
  exact raw D hρ Γ E Q H r A hA S hS

theorem retainedStemContinuation_of_rawIntegration
    (restart : RetainedStemRestartIdentificationV2Statement)
    (continuousRestart : RetainedStemRestartContinuityV2Statement)
    (raw : RetainedStemRawIntegrationV2Statement) :
    RetainedStemContinuationStatement := by
  intro D hρ Γ E mΓ mE Q hQ H q
  change CompatibleContinuation Q
    (augmentedPast (Q : Measure Γ) H.retainedStemBarePrefix q)
    (augmentedPast (Q : Measure Γ) H.rawPrefix q)
    H.retainedStemTerminal (H.retainedStemNativeKernel q)
  exact compatibleContinuation_of_raw_integration Q hQ H.retainedStemBarePrefix H.rawPrefix
    H.retainedStemTerminal H.retainedStemNativeKernel
    (representative_bare_mono H) (representativeRawPrefix_mono H)
    (representative_bare_le_full H) (representative_raw_ambient D Q H)
    (representative_terminal_measurable H) (representative_kernel_measurable H)
    (representative_kernel_probability H) (representative_kernel_continuous H hρ continuousRestart)
    (representative_kernel_raw H hρ restart raw) q

end SKUpper
