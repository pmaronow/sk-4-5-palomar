module
public import SKUpper.Assemblies.III.PhysicalSourceNativePairV3
public import SKUpper.Statements.III.PhysicalSourceEndpointV3
public import SKUpper.Definitions.Local.III.SignedSummands
public import SKUpper.Marked.GenealogyObservations
public import QuantitativeFollowup.VectorSelfOverlapMoments
public import QuantitativePaper.VectorConditionalReplicaMoments

public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators NNReal

namespace SKUpper

private def fullForkEntrance (D : Trial) (q : Level)
    (y : VectorDisorderBrownianSample D.N) : Couplings D.N × (Fin D.N → ℝ) :=
  (y.1.1, WithLp.ofLp (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal y))

private theorem measurable_fullForkEntrance (D : Trial) (q : Level) :
    Measurable (fullForkEntrance D q) := by
  let p : VectorState D.N → Couplings D.N × (Fin D.N → ℝ) :=
    fun z => (z.1.1, WithLp.ofLp z.2)
  let F := vectorMeasureJointState (n := D.N) D.profile.val D.β (oldTime D)
    (oldTimeBound D) (q : ℝ).toNNReal
  change Measurable (p ∘ F)
  have h₁ : Measurable (fun z : VectorState D.N => z.1.1) := measurable_fst.fst
  have h₂ : Measurable (fun z : VectorState D.N => WithLp.ofLp z.2) :=
    (WithLp.measurable_ofLp 2 (Fin D.N → ℝ)).comp measurable_snd
  have hp : Measurable p := h₁.prodMk h₂
  exact hp.comp (measurable_vectorMeasureJointState D.profile.val D.β
    (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal)

private theorem q_toNNReal_le_one (q : Level) : (q : ℝ).toNNReal ≤ 1 := by
  have h : (q : ℝ).toNNReal ≤ (1 : ℝ).toNNReal := Real.toNNReal_mono q.property.2
  simpa only [Real.toNNReal_one] using h

private theorem physicalNativeForkState_eq_physicalLaw_map_aux (D : Trial) (q : Level) :
    (physicalLaw D).map (fullForkEntrance D q ∘ Prod.fst) = physicalNativeForkState D q := by
  let e := fullForkEntrance D q
  have he : Measurable e := measurable_fullForkEntrance D q
  have hdiag : e ∘ vectorRemoveDiagonalSample = e := by
    funext y
    simp only [Function.comp_apply, e, fullForkEntrance, vectorMeasureState_diagonal_shift
      D.profile.val D.β (oldTime D) (oldTimeBound D) _ (q_toNNReal_le_one q) y]
    rfl
  change (physicalLaw D).map (e ∘ Prod.fst) = _
  rw [← Measure.map_map he measurable_fst]
  have hfst : (physicalLaw D).map Prod.fst =
      vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s :=
    (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N)
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).map_eq
  rw [hfst]
  rw [← hdiag, ← Measure.map_map he measurable_vectorRemoveDiagonalSample,
    vectorMeasureDisorderTilt_removeDiagonal _ _ _ _ (oldTimeBound D)]
  have : IsProbabilityMeasure (vectorOffDiagonalOuterLaw (n := D.N)
      D.profile.val D.β (oldTime D) D.s) :=
    vectorOffDiagonalOuterLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  rw [← (Measure.map_id (μ := vectorBrownianMeasure D.N)),
    Measure.map_prod_map _ _ measurable_vectorOffDiagonalCompletion measurable_id,
    Measure.map_map he (measurable_vectorOffDiagonalCompletion.prodMap measurable_id)]
  rw [physicalNativeForkState, physicalSourceRoot_eq_offDiagonal]
  rfl

@[expose] def physicalLawForkEntrance (D : Trial) (q : Level) (p : Sample D) :
    Couplings D.N × (Fin D.N → ℝ) :=
  (p.1.1.1, WithLp.ofLp (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal p.1))

theorem measurable_physicalLawForkEntrance (D : Trial) (q : Level) :
    Measurable (physicalLawForkEntrance D q) :=
  (measurable_fullForkEntrance D q).comp measurable_fst

theorem physicalNativeForkState_eq_physicalLaw_map (D : Trial) (q : Level) :
    (physicalLaw D).map (physicalLawForkEntrance D q) = physicalNativeForkState D q :=
  physicalNativeForkState_eq_physicalLaw_map_aux D q

private theorem measurable_enteringSelf_uncurry (D : Trial) (q : Level) :
    Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) => enteringSelf D q z.1 z.2) := by
  have hparam : Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) =>
      (q, (z.1, (0 : ℝ)), WithLp.toLp 2 z.2)) :=
    measurable_const.prodMk ((measurable_fst.prodMk measurable_const).prodMk
      ((WithLp.measurable_toLp 2 _).comp measurable_snd))
  have hg := (measurable_vectorMeasureGradient D.profile.val D.β (oldTime D)
    (oldTimeBound D)).comp hparam
  unfold enteringSelf
  exact (Finset.measurable_sum _ fun i _ => ((EuclideanSpace.proj i).measurable.comp hg).pow_const 2).div_const _

private theorem enteringSelf_physicalLawForkEntrance (D : Trial) (q : Level) (p : Sample D) :
    enteringSelf D q (physicalLawForkEntrance D q p).1 (physicalLawForkEntrance D q p).2 =
      selfOverlap D q p := by
  unfold enteringSelf selfOverlap vectorSelfOverlap vectorMeasureSpinMean physicalLawForkEntrance
  rw [EuclideanSpace.real_norm_sq_eq, vectorMeasureGradient_diagonal_shift D.profile.val D.β
    (oldTime D) (oldTimeBound D) q p.1.1]

private theorem enteringSelf_on_nativeFork (D : Trial) (q : Level) :
    Integrable (fun z => enteringSelf D q z.1 z.2) (physicalNativeForkState D q) ∧
    (∫ z, enteringSelf D q z.1 z.2 ∂physicalNativeForkState D q) = expectedSelfOverlap D q := by
  have hprob : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hself : Integrable (selfOverlap D q) (physicalLaw D) := by
    apply (integrable_const (1 : ℝ)).mono'
      (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).aestronglyMeasurable
    exact .of_forall fun p => by
      obtain ⟨hp, hle⟩ := vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β
        (oldTime D) (oldTimeBound D) q p
      simpa only [Real.norm_eq_abs, abs_of_nonneg hp] using hle
  rw [← physicalNativeForkState_eq_physicalLaw_map D q]
  have hm := measurable_physicalLawForkEntrance D q
  have hf := measurable_enteringSelf_uncurry D q
  have he : (fun z : Couplings D.N × (Fin D.N → ℝ) => enteringSelf D q z.1 z.2) ∘
      physicalLawForkEntrance D q = selfOverlap D q :=
    funext (enteringSelf_physicalLawForkEntrance D q)
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).2 (he.symm ▸ hself), ?_⟩
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  change (∫ p, ((fun z : Couplings D.N × (Fin D.N → ℝ) => enteringSelf D q z.1 z.2) ∘
    physicalLawForkEntrance D q) p ∂physicalLaw D) = _
  rw [he]
  exact integral_vectorSelfOverlap_eq_mean D.positiveSize D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D) q

private theorem overlap_on_nativePair (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    (∫ p : Configuration D.N × Configuration D.N, overlap D.N p.1 p.2
      ∂(replicaLaw D q).map Prod.snd) = expectedSelfOverlap D q := by
  let μ := physicalLaw D
  let K := terminalKernel D q
  let _ : IsProbabilityMeasure μ :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel K := vectorConditionalTerminalSpinKernel_markov D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  let f := fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2
  have hf : Measurable f := measurable_of_finite f
  have hi : Integrable (f ∘ Prod.snd) (μ ⊗ₘ (K ×ₖ K)) := by
    apply (integrable_const (1 : ℝ)).mono' (hf.comp measurable_snd).aestronglyMeasurable
    exact .of_forall fun z => by
      simpa only [Function.comp_apply, f, Real.norm_eq_abs] using
        abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hmean : ∀ᵐ p ∂μ, ∀ i : Fin D.N, (∫ σ, Paper.spinSign (σ i) ∂K p) = spinMean D q p.1 i :=
    ae_all_iff.mpr fun i => vectorConditionalTerminalSpinKernel_first_moment D.profile.val
      D.β (oldTime D) D.s D.positiveBeta.ne' ht q i
  change (∫ p, f p ∂(μ ⊗ₘ (K ×ₖ K)).map Prod.snd) = _
  rw [integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  change (∫ p, (f ∘ Prod.snd) p ∂(μ ⊗ₘ (K ×ₖ K))) = _
  have hself : (∫ p, selfOverlap D q p ∂μ) = expectedSelfOverlap D q :=
    integral_vectorSelfOverlap_eq_mean D.positiveSize D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  rw [Measure.integral_compProd hi, ← hself]
  apply integral_congr_ae
  filter_upwards [hmean] with p hp
  change (∫ z, f z ∂(K ×ₖ K) p) = selfOverlap D q p
  rw [Kernel.prod_apply, integral_overlap_spin_product]
  simp only [hp, selfOverlap, vectorSelfOverlap, EuclideanSpace.real_norm_sq_eq, spinMean]
  ring

theorem physicalSummand_pairParts_centered_of_marginals {D : Trial} {H : HistoryTree 4}
    (hρ : 0 < D.ρ) (X : ConnectedSummand H) (ab : Fin X.arity × Fin X.arity) (slot : Fin 3)
    (entrance : (physicalSummandLaw D X 2 3).map (fun y => (y.1, y.2.2 slot)) =
      physicalNativeForkState D (pairMeet X.history.original ab))
    (pair : (physicalSummandLaw D X 2 3).map (fun y => (y.2.1 ab.1, y.2.1 ab.2)) =
      (replicaLaw D (pairMeet X.history.original ab)).map Prod.snd) :
    ∀ part, let f := fun y => physicalPairPart D X.history.original ab y.1 y.2.1 (y.2.2 slot) part
      Integrable f (physicalSummandLaw D X 2 3) ∧ ∫ y, f y ∂physicalSummandLaw D X 2 3 = 0 := by
  let P := physicalSummandLaw D X 2 3
  let q := pairMeet X.history.original ab
  let v := fun y : ObservedTreeSample D.N X.arity 3 => (y.1, y.2.2 slot)
  let w := fun y : ObservedTreeSample D.N X.arity 3 => (y.2.1 ab.1, y.2.1 ab.2)
  let E := fun z : Couplings D.N × (Fin D.N → ℝ) => enteringSelf D q z.1 z.2
  let O := fun z : Configuration D.N × Configuration D.N => overlap D.N z.1 z.2
  let μ := replicaLaw D q
  let _ : IsProbabilityMeasure μ := vectorConditionalReplicaLaw_probability D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  have hp : IsProbabilityMeasure (P.map w) := by
    change IsProbabilityMeasure ((physicalSummandLaw D X 2 3).map w)
    rw [pair]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (show Measurable w from ((measurable_pi_apply ab.1).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply ab.2).comp measurable_snd.fst)).aemeasurable).1 hp
  have hv : Measurable v := measurable_fst.prodMk ((measurable_pi_apply slot).comp measurable_snd.snd)
  have hw : Measurable w := ((measurable_pi_apply ab.1).comp measurable_snd.fst).prodMk
    ((measurable_pi_apply ab.2).comp measurable_snd.fst)
  have hE : Measurable E := measurable_enteringSelf_uncurry D q
  have hO : Measurable O := measurable_of_finite O
  have hEi : Integrable (E ∘ v) P := by
    apply (integrable_map_measure hE.aestronglyMeasurable hv.aemeasurable).1
    change Integrable E ((physicalSummandLaw D X 2 3).map v)
    rw [entrance]
    exact (enteringSelf_on_nativeFork D q).1
  have hEm : (∫ y, (E ∘ v) y ∂P) = expectedSelfOverlap D q := by
    rw [Function.comp_def, ← integral_map hv.aemeasurable hE.aestronglyMeasurable]
    change (∫ z, E z ∂(physicalSummandLaw D X 2 3).map v) = _
    rw [entrance]
    exact (enteringSelf_on_nativeFork D q).2
  have hOi : Integrable (O ∘ w) P := by
    apply (integrable_const (1 : ℝ)).mono' (hO.comp hw).aestronglyMeasurable
    exact .of_forall fun y => by
      simpa only [Function.comp_apply, O, Real.norm_eq_abs] using
        abs_vectorOverlap_le_one D.positiveSize (w y).1 (w y).2
  have hOm : (∫ y, (O ∘ w) y ∂P) = expectedSelfOverlap D q := by
    rw [Function.comp_def, ← integral_map hw.aemeasurable hO.aestronglyMeasurable]
    change (∫ z, O z ∂(physicalSummandLaw D X 2 3).map w) = _
    rw [pair]
    exact overlap_on_nativePair D hρ q
  intro part
  cases part with
  | «prefix» =>
    refine ⟨hEi.sub (integrable_const _), ?_⟩
    change (∫ y, (E ∘ v) y - expectedSelfOverlap D q ∂P) = 0
    rw [integral_sub hEi (integrable_const _), hEm, integral_const]
    simp
  | thermal =>
    refine ⟨hOi.sub hEi, ?_⟩
    change (∫ y, (O ∘ w) y - (E ∘ v) y ∂P) = 0
    rw [integral_sub hOi hEi, hOm, hEm, sub_self]

private theorem physicalSummand_spinPair_eq_spinsLaw {D : Trial} {H : HistoryTree 4}
    (X : ConnectedSummand H) (ab : Fin X.arity × Fin X.arity) :
    (physicalSummandLaw D X 2 3).map (fun y => (y.2.1 ab.1, y.2.1 ab.2)) =
      (physicalSpinsLaw D X.history.original).map (fun spins => (spins ab.1, spins ab.2)) := by
  let G := X.history.original
  let R := physicalRow D
  let path : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original 2 else if i = 1 then X.first.1 else X.second.1
  let mark : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet G (X.original 2, X.original 3)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let read : Couplings D.N × FiniteTerminalGenealogy.Records (VectorBrownianSample D.N)
    (Configuration D.N) G.tree → ObservedTreeSample D.N X.arity 3 := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun i => fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i))
  have hread : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (path i)) (mark i)).comp
        (measurable_const.prodMk measurable_snd)
  let pair := fun z : Fin X.arity → Configuration D.N => (z ab.1, z ab.2)
  have hp : Measurable pair := (measurable_pi_apply ab.1).prodMk (measurable_pi_apply ab.2)
  have hm : Measurable (fun y : ObservedTreeSample D.N X.arity 3 => y.2.1) := measurable_snd.fst
  change ((rawLaw R G.level G.tree).map read).map (pair ∘ fun y => y.2.1) =
    ((rawLaw R G.level G.tree).map ((fun y => y.2.1) ∘ read)).map pair
  rw [Measure.map_map (hp.comp hm) hread, Measure.map_map hp (hm.comp hread)]
  rfl

theorem physicalSummand_spinPair_eq_native_of_deps
    (hTree : PhysicalSourceTreePairV3Statement) (hFork : PhysicalSourceNativeForkV3Statement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (hD : sourceTestDomain D K tag)
    {H : HistoryTree 4} (X : ConnectedSummand H) (ab : Fin X.arity × Fin X.arity) (hne : ab.1 ≠ ab.2) :
    (physicalSummandLaw D X 2 3).map (fun y => (y.2.1 ab.1, y.2.1 ab.2)) =
      (replicaLaw D (pairMeet X.history.original ab)).map Prod.snd := by
  let q := pairMeet X.history.original ab
  have hpair : (physicalSpinsLaw D X.history.original).map (fun spins => (spins ab.1, spins ab.2)) =
        physicalSourceForkPair D q := hTree D K tag hD X.arity X.history.original ab.1 ab.2 hne
  obtain ⟨hstate, harm⟩ := hFork D K tag hD q
  rw [physicalSummand_spinPair_eq_spinsLaw, hpair, replicaLaw_pair_eq_nativeFork, physicalSourceForkPair, hstate]
  congr 1
  funext z
  rw [harm z]

theorem physicalSummand_pairParts_centered_of_source_marginals
    (hTree : PhysicalSourceTreePairV3Statement) (hFork : PhysicalSourceNativeForkV3Statement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (hD : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {H : HistoryTree 4} (X : ConnectedSummand H) (ab : Fin X.arity × Fin X.arity)
    (slot : Fin 3) (hne : ab.1 ≠ ab.2)
    (entrance : (physicalSummandLaw D X 2 3).map (fun y => (y.1, y.2.2 slot)) =
      physicalSourceForkState D (pairMeet X.history.original ab)) :
    ∀ part, let f := fun y => physicalPairPart D X.history.original ab y.1 y.2.1 (y.2.2 slot) part
      Integrable f (physicalSummandLaw D X 2 3) ∧ ∫ y, f y ∂physicalSummandLaw D X 2 3 = 0 :=
  physicalSummand_pairParts_centered_of_marginals hρ X ab slot
    (entrance.trans (hFork D K tag hD (pairMeet X.history.original ab)).1)
    (physicalSummand_spinPair_eq_native_of_deps hTree hFork hD X ab hne)

end SKUpper
