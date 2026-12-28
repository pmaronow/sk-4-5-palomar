module
public import SX.Lower.Statements.Mixed

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

set_option maxHeartbeats 400000

namespace SKSharp.Low
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.CompactShape Heat.Placement LowerFork Cavity
open SKSharp.Thermal

variable {P : Parameters}

private theorem readName_eq_default {X S : Type} [Inhabited S] (t : CompactShape X)
    (z : Outcome S t) (x : X) (hx : x ∉ shapeLabels t) : readName t z x = default := by
  unfold readName
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact absurd (occurs_mem x s t z hs) hx
  · rfl

private theorem readAssignment_readNames_eq {X S : Type} [Inhabited S] (M : Finset X)
    (t : CompactShape X) (z : Outcome S t) (x : X) (h : x ∈ M ∨ x ∉ shapeLabels t) :
    readAssignment (readNames M t z) x = readName t z x := by
  by_cases hM : x ∈ M
  · exact (read_mem _ hM).trans rfl
  · have hx : x ∉ shapeLabels t := h.resolve_left hM
    rw [readName_eq_default t z x hx]
    unfold readAssignment
    simp [hM]

private theorem integrable_readNames_weight {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (A : Multiset (Name O)) (M : Finset (Name O))
    (F : Assignment (Configuration D.N) M → ℝ) (W : AnisotropicDisorderBrownianSample D.N → ℝ)
    (hW : Measurable W) {K : ℝ} (hK : ∀ z, ‖W z‖ ≤ K) :
    Integrable (fun w : AnchoredOutcome D S =>
      W w.1.1 * F (readNames M (S.sideSpinShape A) (S.readSideSpin A w)))
      (S.sideSpinLaw (trialCompleted D ht) D.profile.val D.s) := by
  let _ := S.sideKernel_markov (trialCompleted D ht) D.profile.val
  let _ : IsProbabilityMeasure (S.sideSpinLaw (trialCompleted D ht) D.profile.val D.s) := by
    unfold Spine.sideSpinLaw
    infer_instance
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  have hJ : Measurable (fun y : Outcome (Configuration D.N) (S.sideSpinShape A) =>
      F (readNames M (S.sideSpinShape A) y)) := measurable_of_finite _
  refine Integrable.of_bound ((hW.comp measurable_fst.fst).mul
    (hJ.comp (S.readSideSpin_measurable A))).aestronglyMeasurable
    (K * ∑ y : Outcome (Configuration D.N) (S.sideSpinShape A), ‖F (readNames M (S.sideSpinShape A) y)‖)
    (.of_forall fun w => ?_)
  rw [norm_mul]
  exact mul_le_mul (hK _)
    (Finset.single_le_sum (fun y _ => norm_nonneg (F (readNames M (S.sideSpinShape A) y)))
      (Finset.mem_univ (S.readSideSpin A w)))
    (norm_nonneg _) ((norm_nonneg _).trans (hK w.1.1))

private theorem isSome_of_ne_moving {j : ℕ} (o : JointName j) (h1 : o ≠ (none, false))
    (h2 : o ≠ (none, true)) : o.1.isSome = true := by
  rcases o with ⟨a, b⟩
  cases a with
  | none => cases b <;> simp_all
  | some i => simp

private theorem mixG_congr_agree (X : Sample P) (hX : X.Charts) (s : History.Word) (x : ℝ)
    (f g : MixOld s → Configuration X.D.N)
    (h : ∀ o : JointName s.length, o ≠ (none, false) → o ≠ (none, true) →
      f (Sum.inl o) = g (Sum.inl o)) :
    X.mixG s x f = X.mixG s x g :=
  hX.ignore s x (f ∘ jointInclusion (JointName s.length)) (g ∘ jointInclusion (JointName s.length))
    (fun o h1 h2 => h o h1 h2)

private theorem keep_current {X : Sample P} {s : History.Word} (B : MixRow X s) (lab : MixName s)
    (b : Bool) : B.keep lab (B.current b) :=
  Or.inr (Or.inl ⟨b, rfl⟩)

private theorem keep_mix {X : Sample P} {s : History.Word} (B : MixRow X s) (lab : MixName s)
    (o : JointName s.length) (ho : o.1.isSome = true) : B.keep lab (Sum.inl (Sum.inl o)) := by
  refine Or.inr (Or.inr ⟨o, ?_, rfl⟩)
  simp [mixSide, ho]

private def mixFa (X : Sample P) (s : History.Word) (B : MixRow X s) (M : Finset (MixName s))
    (a : Assignment (Configuration X.D.N) M) : ℝ :=
  X.mixG s B.x (old (readAssignment a)) *
    (overlap X.D.N (readAssignment a (B.current false)) (readAssignment a (B.current true)) -
      expectedSelfOverlap X.D B.p)

private def mixFb (X : Sample P) (s : History.Word) (B : MixRow X s) (M : Finset (MixName s))
    (a : Assignment (Configuration X.D.N) M) : ℝ :=
  X.mixG s B.x (old (readAssignment a))

private def coreH (X : Sample P) (s : History.Word) (B : MixRow X s) (S : Spine (MixName s))
    (A : Multiset (MixName s)) (w : AnchoredOutcome X.D S) : ℝ :=
  X.mixG s B.x (old (anchoredSpins X.D S A w)) *
    ((overlap X.D.N (anchoredSpins X.D S A w (B.current false))
        (anchoredSpins X.D S A w (B.current true)) - expectedSelfOverlap X.D B.p) -
      anchorPredictor X.D X.ht.1 B.p w.1.1)

private theorem bridge_core (X : Sample P) (hX : X.Charts) (s : History.Word) (B : MixRow X s)
    (S : Spine (MixName s)) (A : Multiset (MixName s)) (lab : MixName s)
    (M : Finset (MixName s))
    (hcov : ∀ x, B.keep lab x → x ∈ shapeLabels (S.sideSpinShape A) → x ∈ M)
    (hc : ∀ x ∈ M, (S.plug (.leaf A)).labels.count x = 1) (z : Level) :
    (∫ w, coreH X s B S A w * centeredSelf X.D z (standardSKMarkedCompression w.1)
        ∂anchoredLaw X.D X.ht.1 S) =
      S.anchoredNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s A M
          (mixFa X s B M) (anchorPredictor X.D X.ht.1 z) -
        S.anchoredNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s A M
          (mixFb X s B M)
          (fun ω => anchorPredictor X.D X.ht.1 B.p ω * anchorPredictor X.D X.ht.1 z ω) := by
  have hcC : ∀ x ∈ M, @Multiset.count (MixName s) (fun a b => Classical.propDecidable (a = b)) x
      (S.plug (.leaf A)).labels = 1 := fun x hx => by
    convert hc x hx
  have hW1 := anchorPredictor_measurable X.D X.ht.1 z
  have hB1 := anchorPredictor_bound X.D X.ht.1 z
  have hW2 : Measurable (fun ω => anchorPredictor X.D X.ht.1 B.p ω * anchorPredictor X.D X.ht.1 z ω) :=
    (anchorPredictor_measurable X.D X.ht.1 B.p).mul (anchorPredictor_measurable X.D X.ht.1 z)
  have hB2 : ∀ ω, ‖anchorPredictor X.D X.ht.1 B.p ω * anchorPredictor X.D X.ht.1 z ω‖ ≤ 2 * 2 :=
    fun ω => by
      rw [norm_mul]
      exact mul_le_mul (anchorPredictor_bound _ _ _ ω) (anchorPredictor_bound _ _ _ ω)
        (norm_nonneg _) (by norm_num)
  have h1 : (∫ w, coreH X s B S A w * centeredSelf X.D z (standardSKMarkedCompression w.1)
        ∂anchoredLaw X.D X.ht.1 S) =
      ∫ w, coreH X s B S A w * anchorPredictor X.D X.ht.1 z w.1.1
        ∂(S.sideSpinLaw (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s) := by
    apply integral_congr_ae
    filter_upwards [anchoredPredictor_eq_path X.D X.ht.1 z S] with w hw
    simp only [hw]
  have hR : ∀ w : AnchoredOutcome X.D S, ∀ x, B.keep lab x →
      anchoredSpins X.D S A w x =
        readAssignment (readNames M (S.sideSpinShape A) (S.readSideSpin A w)) x := by
    intro w x hx
    have hmem : x ∈ M ∨ x ∉ shapeLabels (S.sideSpinShape A) := by
      by_cases hM : x ∈ M
      · exact Or.inl hM
      · exact Or.inr (fun hL => hM (hcov x hx hL))
    show readName (S.sideSpinShape A) (S.readSideSpin A w) x = _
    rw [readAssignment_readNames_eq M _ _ x hmem]
  have hpt : ∀ w : AnchoredOutcome X.D S,
      coreH X s B S A w * anchorPredictor X.D X.ht.1 z w.1.1 =
        anchorPredictor X.D X.ht.1 z w.1.1 *
            mixFa X s B M (readNames M (S.sideSpinShape A) (S.readSideSpin A w)) -
          (anchorPredictor X.D X.ht.1 B.p w.1.1 * anchorPredictor X.D X.ht.1 z w.1.1) *
            mixFb X s B M (readNames M (S.sideSpinShape A) (S.readSideSpin A w)) := by
    intro w
    have hG : X.mixG s B.x (old (anchoredSpins X.D S A w)) =
        X.mixG s B.x (old (readAssignment (readNames M (S.sideSpinShape A) (S.readSideSpin A w)))) := by
      apply mixG_congr_agree X hX s B.x
      intro o h1 h2
      exact hR w (Sum.inl (Sum.inl o)) (keep_mix B lab o (isSome_of_ne_moving o h1 h2))
    have hc1 := hR w (B.current false) (keep_current B lab false)
    have hc2 := hR w (B.current true) (keep_current B lab true)
    unfold coreH mixFa mixFb
    rw [hG, hc1, hc2]
    ring
  have h2 : (∫ w, coreH X s B S A w * anchorPredictor X.D X.ht.1 z w.1.1
        ∂(S.sideSpinLaw (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s)) =
      ∫ w, (anchorPredictor X.D X.ht.1 z w.1.1 *
            mixFa X s B M (readNames M (S.sideSpinShape A) (S.readSideSpin A w)) -
          (anchorPredictor X.D X.ht.1 B.p w.1.1 * anchorPredictor X.D X.ht.1 z w.1.1) *
            mixFb X s B M (readNames M (S.sideSpinShape A) (S.readSideSpin A w)))
        ∂(S.sideSpinLaw (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hi1 := integrable_readNames_weight X.D X.ht.1 S A M (mixFa X s B M)
    (anchorPredictor X.D X.ht.1 z) hW1 hB1
  have hi2 := integrable_readNames_weight X.D X.ht.1 S A M (mixFb X s B M)
    (fun ω => anchorPredictor X.D X.ht.1 B.p ω * anchorPredictor X.D X.ht.1 z ω) hW2 hB2
  rw [h1, h2, integral_sub hi1 hi2]
  rw [S.anchoredNamed_sideLaw (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s A M (mixFa X s B M)
      (anchorPredictor X.D X.ht.1 z) hW1 hB1 hcC,
    S.anchoredNamed_sideLaw (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s A M (mixFb X s B M)
      (fun ω => anchorPredictor X.D X.ht.1 B.p ω * anchorPredictor X.D X.ht.1 z ω) hW2 hB2 hcC]

private theorem mem_labels_of_focus {X : Type} (T : CompactTree X) (x : X) {F}
    (h : T.focus x = some F) : x ∈ T.labels := by
  by_contra hn
  have h0 := (T.focus_none x).mpr hn
  rw [h] at h0
  cases h0

private theorem anchoredNamed_focus {O : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (x : Name O) (T : CompactTree (Name O))
    (S : Spine (Name O)) (A : Multiset (Name O)) (M : Finset (Name O))
    (F : Assignment (Configuration n) M → ℝ) (W : AnisotropicDisorderBrownianSample n → ℝ)
    (h : T.focus x = some ⟨S, A⟩) :
    CompactTree.anchoredNamed D μ s x T M F W = S.anchoredNamed D μ s A M F W := by
  unfold CompactTree.anchoredNamed
  rw [h, Option.elim_some]

private theorem bridge_eq_named (X : Sample P) (hX : X.Charts) (s : History.Word) (B : MixRow X s)
    (C : MixPanel B) (σ : Times) (F : MixFocus C σ) (lab : MixName s) (hlab : F.label = lab)
    (U : CompactTree (MixName s)) (hV : C.Valid σ)
    (hU : (C.tree σ).trimKeep (B.keep lab) = some U) (z : Level) :
    F.bridge z =
      CompactTree.anchoredNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s lab U
          U.labels.toFinset (mixFa X s B U.labels.toFinset) (anchorPredictor X.D X.ht.1 z) -
        CompactTree.anchoredNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s lab U
          U.labels.toFinset (mixFb X s B U.labels.toFinset)
          (fun ω => anchorPredictor X.D X.ht.1 B.p ω * anchorPredictor X.D X.ht.1 z ω) := by
  subst hlab
  have hTn : (C.tree σ).labels.Nodup := hV.unique
  have hTo : (C.tree σ).orderedForks := hV.strict.2
  obtain ⟨hTeq, _⟩ := CompactTree.focus_facts F.label (C.tree σ) ⟨F.stem, F.last⟩ F.focus
  have hTeq' : C.tree σ = F.stem.plug (.leaf F.last) := hTeq
  have hUlab := (CompactTree.trimKeep_facts (B.keep F.label) 0 (C.tree σ) hTo U hU).labels
  have hMem : ∀ x, x ∈ U.labels.toFinset ↔ (x ∈ (C.tree σ).labels ∧ B.keep F.label x) := by
    intro x
    rw [Multiset.mem_toFinset, hUlab, Multiset.mem_filter]
  have hc : ∀ x ∈ U.labels.toFinset, (F.stem.plug (.leaf F.last)).labels.count x = 1 := by
    intro x hx
    rw [← hTeq']
    exact Multiset.count_eq_one_of_mem hTn ((hMem x).mp hx).1
  have hcov : ∀ x, B.keep F.label x → x ∈ shapeLabels (F.stem.sideSpinShape F.last) →
      x ∈ U.labels.toFinset := by
    intro x hk hL
    rw [F.stem.sideSpinShape_labels F.last, ← hTeq'] at hL
    exact (hMem x).mpr ⟨hL, hk⟩
  have hx : F.label ∈ (C.tree σ).labels := mem_labels_of_focus (C.tree σ) F.label F.focus
  have hkeep : B.keep F.label F.label := Or.inl rfl
  have hMsub : ∀ x ∈ U.labels.toFinset, B.keep F.label x := fun x hx => ((hMem x).mp hx).2
  have ho : (C.tree σ).forward 0 :=
    SKSharp.Heat.Sites.forward 0 (C.tree σ) (SKSharp.Heat.Deletion.from_strict hTo)
  have hOT1 := CompactTree.anchoredNamed_onTrim (trialCompleted X.D X.ht.1) X.D.profile.val
    X.D.s F.label (C.tree σ) U ho hTn hx U.labels.toFinset (mixFa X s B U.labels.toFinset)
    (anchorPredictor X.D X.ht.1 z) (B.keep F.label) hkeep hMsub hU
  have hOT2 := CompactTree.anchoredNamed_onTrim (trialCompleted X.D X.ht.1) X.D.profile.val
    X.D.s F.label (C.tree σ) U ho hTn hx U.labels.toFinset (mixFb X s B U.labels.toFinset)
    (fun ω => anchorPredictor X.D X.ht.1 B.p ω * anchorPredictor X.D X.ht.1 z ω)
    (B.keep F.label) hkeep hMsub hU
  have hF1 := anchoredNamed_focus (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s F.label
    (C.tree σ) F.stem F.last U.labels.toFinset (mixFa X s B U.labels.toFinset)
    (anchorPredictor X.D X.ht.1 z) F.focus
  have hF2 := anchoredNamed_focus (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s F.label
    (C.tree σ) F.stem F.last U.labels.toFinset (mixFb X s B U.labels.toFinset)
    (fun ω => anchorPredictor X.D X.ht.1 B.p ω * anchorPredictor X.D X.ht.1 z ω) F.focus
  rw [← hOT1, ← hOT2, hF1, hF2]
  exact bridge_core X hX s B F.stem F.last F.label U.labels.toFinset hcov hc z

end
end SKSharp.Low

namespace SKSharp.Lower.Proofs

open SKSharp.Heat

public theorem MixedTrim : SKSharp.Low.MixedTrimStatement := by
  intro P c X hX hPD _hRead s B C σ τ F G _hFL _hGL hlab htrim
  have hVσ : C.Valid σ := (hPD s B C).2.2.2 σ F.live
  have hVτ : C.Valid τ := (hPD s B C).2.2.2 τ G.live
  cases hU : (C.tree σ).trimKeep (B.keep F.label) with
  | none =>
    exfalso
    have h0 := CompactTree.trimKeep_none_label_filter (B.keep F.label) (C.tree σ) hU
    have hx : F.label ∈ (C.tree σ).labels := SKSharp.Low.mem_labels_of_focus (C.tree σ) F.label F.focus
    have hmem : F.label ∈ (C.tree σ).labels.filter (B.keep F.label) :=
      Multiset.mem_filter.mpr ⟨hx, Or.inl rfl⟩
    rw [h0] at hmem
    exact Multiset.notMem_zero _ hmem
  | some U =>
    have hU' : (C.tree τ).trimKeep (B.keep F.label) = some U := by
      have e1 : (C.tree τ).trimKeep (B.keep F.label) = (C.tree τ).trimKeep (B.keep G.label) := by
        rw [hlab]
      rw [e1, ← htrim, hU]
    funext z
    rw [SKSharp.Low.bridge_eq_named X hX s B C σ F F.label rfl U hVσ hU z]
    rw [SKSharp.Low.bridge_eq_named X hX s B C τ G F.label hlab.symm U hVτ hU' z]

end SKSharp.Lower.Proofs
