module
public import SKUpper.MarkedAdapters.NativeCanonicalAddressResolutionV4
public import SKUpper.MarkedAdapters.NativeDelayedArmLabelsV4
public import SKUpper.MarkedAdapters.NativeContinuationGraftLabelsV4
public import SKUpper.MarkedAdapters.NativeThermalDepartureV3
import all SKUpper.MarkedAdapters.NativeCanonicalAddressResolutionV4
import all SKUpper.MarkedAdapters.NativeCanonicalPairPayoffV4
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.Marked.GenealogyObservations
import all SKUpper.Marked.GenealogyHistoryAppend
import SKUpper.Joint.MarkedAddresses
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy MeasureTheory ProbabilityTheory QuantitativePaper

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

open private labeledNativeMeet nativeMeet_eq_contacts from SKUpper.MarkedAdapters.NativeCanonicalPairPayoffV4
open private keptDescendant from SKUpper.MarkedAdapters.NativeCanonicalAddressResolutionV4
open private AppendLabel appendLabel appendLabel_surjective freshLabels_injective oldExit_contacts
  futureExit_contacts oldTerminal terminalMeet rowTestValue_eq_of_meets
  from SKUpper.MarkedAdapters.RoundedRankLawV4
open private vertexAddress nativeMeet_eq_vertexMeet vertexMeet_swap twoFresh_vertexMeet
  keep_terminal_address legal_choice_on_path from SKUpper.MarkedAdapters.RoundedRankGeometryV4
open private measurable_nativeObservation nativeObservation from SKUpper.Marked.GenealogyObservations

private theorem measurable_observedFutureFeature {m k : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a r : Level) (har : a ≤ r) (F : Configuration m → ℝ) :
    Measurable (fun z : ObservedTreeSample m k 1 =>
      sourceFutureSquare R z.1 a r (z.2.2 0) F) := by
  let κ := nativeFuturePairKernelV4 R a r
  let _ : IsMarkovKernel κ := nativeFuturePairKernelV4_markov R hR a r har
  let f := fun y : Configuration m × Configuration m => F y.1 * F y.2
  let read : ObservedTreeSample m k 1 → RowEntrance m := fun z => (z.1,z.2.2 0)
  have hRead : Measurable read :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)
  have hF : Measurable f := measurable_of_finite _
  have hm : Measurable (fun y : RowEntrance m => ∫ z, f z ∂κ y) :=
    (hF.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hEq : (fun z : ObservedTreeSample m k 1 => sourceFutureSquare R z.1 a r (z.2.2 0) F) =
      fun z => ∫ y, f y ∂κ (read z) :=
    funext fun z => (nativeFuturePairKernelV4_integral R hR z.1 a r har (z.2.2 0) F).symm
  rw [hEq]
  exact hm.comp hRead

private theorem futurePairConditionalPayoff_resolutionV4 (D : Trial) {k : ℕ}
    (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (H : HistoryTree k)
    (a b : TreeAddress H.vertices) (ha : legalAddress H.skeleton a)
    (S : PhysicalAddressResolutionV4 H (![a,b])) (r : Level) (har : a.2 ≤ r)
    (P : SourceTest D k) (F : SourceSpin D → ℝ) :
    futurePairConditionalPayoffV4 D R S.after (S.keep.point a) r P F =
      futurePairConditionalPayoffV4 D R H a r P F := by
  let N := (D.N-1)+2
  let J := S.after
  let K := S.keep
  obtain ⟨i,hi⟩ := (observedAddress_of_sameOriginalTerminal sameOriginalTerminal_of_contraction
    N k R hR H a ha).1
  have hi' := keptDescendant K a ha i hi
  change onAncestry J.skeleton (K.point a).1 (J.skeleton.terminal (S.keep.spin i)) at hi'
  rw [S.spin i] at hi'
  let p : Fin 1 → Fin k := fun _ => i
  let q : Fin 1 → Level := fun _ => a.2
  let f (z : ObservedTreeSample N k 1) := P z.2.1 *
    sourceFutureSquare R z.1 a.2 r (z.2.2 0) F
  have hp : Measurable (fun z : ObservedTreeSample N k 1 => P z.2.1) :=
    (measurable_of_finite P).comp measurable_snd.fst
  have hf : Measurable f := hp.mul (measurable_observedFutureFeature (m := N) (k := k) R hR a.2 r har F)
  have hMap (G : OriginalTree k) :
      (∫ z, f (nativeObservation R G p q z) ∂rawLaw R G.level G.tree) =
        ∫ z, f z ∂observedTreeLaw R G p q :=
    (integral_map (measurable_nativeObservation R G p q).aemeasurable hf.aestronglyMeasurable).symm
  unfold futurePairConditionalPayoffV4
  calc
    _ = ∫ z, f (nativeObservation R J.original p q z) ∂rawLaw R J.original.level J.original.tree := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [sourceAddressField_eq_descendingV4 R J _ (K.legality a ha) i hi' z, K.same_time a ha]
      rfl
    _ = ∫ z, f z ∂observedTreeLaw R J.original p q := hMap J.original
    _ = ∫ z, f z ∂observedTreeLaw R H.original p q := by rw [S.observations R hR p q]
    _ = ∫ z, f (nativeObservation R H.original p q z) ∂rawLaw R H.original.level H.original.tree :=
      (hMap H.original).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [sourceAddressField_eq_descendingV4 R H a ha i hi z]
      rfl

private theorem structuralCrossMeetV4 {k : ℕ} (J : HistoryTree k)
    (v : Fin (J.vertices+1)) (i : Fin k) :
    J.original.level (observationCommonLevel (finiteCascadeVertexGraft (J.nativeCursor v))
      (finiteCascadeVertexGraftOldLeaf (J.nativeCursor v) (J.original.labels i))
      (finiteCascadeVertexGraftNewLeaf (J.nativeCursor v))) =
      addressMeet J.skeleton (oldTerminal J i) (v,J.skeleton.level v) := by
  let B := StructuralGraft.oldFresh J v i
  obtain ⟨z,hz,_,hf,_,_⟩ := StructuralGraft.oldFresh_geometry J v i
  calc
    _ = meetLevel B.after.original.level (B.after.original.labels (B.keep.spin i))
        (B.after.original.labels B.second) := by
      change _ = meetLevel J.original.level
        ((J.appendOriginalAt v).labels i.castSucc) ((J.appendOriginalAt v).labels (Fin.last k))
      rw [HistoryTree.appendOriginalAt, appendTerminal_old, appendTerminal_new]
      rfl
    _ = terminalMeet B.after (B.keep.spin i) B.second := nativeMeet_eq_vertexMeet _ _ _
    _ = _ := (oldExit_contacts B (Or.inl rfl) hz hf i).1

private theorem oldContacts_kept {k : ℕ} {H J : HistoryTree k} (K : KeepsHistory H J)
    (hId : ∀ i, K.spin i = i) (j l : Fin k) :
    meetLevel J.original.level (J.original.labels j) (J.original.labels l) =
      addressMeet H.skeleton (oldTerminal H j) (oldTerminal H l) := by
  rw [nativeMeet_eq_vertexMeet]
  have h := K.ancestry (oldTerminal H j) (oldTerminal H l)
    (Or.inl (H.skeleton.ends j).symm) (Or.inl (H.skeleton.ends l).symm)
  change addressMeet J.skeleton (K.point (H.skeleton.terminal j,1))
    (K.point (H.skeleton.terminal l,1)) = _ at h
  rw [keep_terminal_address K, keep_terminal_address K, hId j, hId l] at h
  simpa only [vertexAddress, J.skeleton.ends] using h

private theorem crossContact_kept {k : ℕ} {H J : HistoryTree k} (K : KeepsHistory H J)
    (hId : ∀ i, K.spin i = i) (a : TreeAddress H.vertices) (ha : legalAddress H.skeleton a)
    (v : Fin (J.vertices+1)) (hv : K.point a = (v,J.skeleton.level v)) (j : Fin k) :
    addressMeet J.skeleton (oldTerminal J j) (v,J.skeleton.level v) =
      addressMeet H.skeleton (oldTerminal H j) a := by
  have h := K.ancestry (oldTerminal H j) a (Or.inl (H.skeleton.ends j).symm) ha
  change addressMeet J.skeleton (K.point (H.skeleton.terminal j,1)) (K.point a) = _ at h
  rwa [keep_terminal_address K, hId j, hv] at h

private theorem keptAddressMeet_comm {k : ℕ} {H J : HistoryTree k} (K : KeepsHistory H J)
    (hId : ∀ i, K.spin i = i) (a : TreeAddress H.vertices) (ha : legalAddress H.skeleton a)
    (w : Fin (J.vertices+1)) (hw : K.point a = (w,J.skeleton.level w)) (j : Fin k) :
    addressMeet H.skeleton a (oldTerminal H j) = addressMeet H.skeleton (oldTerminal H j) a := by
  have hOld : K.point (oldTerminal H j) = vertexAddress J.skeleton (J.skeleton.terminal j) := by
    change K.point (H.skeleton.terminal j,1) = _
    rw [keep_terminal_address K, hId j]
    simp only [vertexAddress,J.skeleton.ends]
  rw [← K.ancestry a _ ha (Or.inl (H.skeleton.ends j).symm),
    ← K.ancestry _ a (Or.inl (H.skeleton.ends j).symm) ha, hw, hOld]
  exact vertexMeet_swap J.skeleton _ _

theorem nativeFuturePair_conditionalV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) (H : HistoryTree k) (hk : 0 < k) (a : TreeAddress H.vertices)
    (ha : legalAddress H.skeleton a) (r : Level) (har : a.2 < r) (A : AddressedAppend H)
    {u z : Fin (A.after.vertices+1)} (loc : Located A a u) (outside : OutsideOld A z)
    (time : A.after.skeleton.level z = r) (parent : A.after.skeleton.parent z = u)
    (first : FreshExit A z A.first) (second : FreshExit A z A.second) (distinct : DistinctExitFields A z z)
    (P : SourceTest D k) (F : SourceSpin D → ℝ) :
    rowTestValue D R A.after.original (nativePairPayoffV4 D A P F) =
      futurePairConditionalPayoffV4 D R H a r P F := by
  let N := (D.N-1)+2
  let i₀ : Fin k := ⟨0,hk⟩
  have hr : r ≤ H.skeleton.level (H.skeleton.terminal i₀) := by rw [H.skeleton.ends]; exact r.property.2
  obtain ⟨b,hb,_,ht⟩ := legal_choice_on_path H.skeleton r (H.skeleton.terminal i₀) hr
  let S := twoAddressResolutionV4 H a b ha hb
  let J := S.after
  let K := S.keep
  let W := J.original
  let q := W.level
  let v := S.vertex 0
  let w := S.vertex 1
  let cursor := J.nativeCursor v
  let p := (J.nativeCursor w).depth
  have ha' : K.point a = (v,J.skeleton.level v) := S.location 0
  have hb' : K.point b = (w,J.skeleton.level w) := S.location 1
  have hq₁ : q cursor.depth = a.2 := (J.nativeCursor_level v).trans
    ((congrArg Prod.snd ha').symm.trans (K.same_time a ha))
  have hq₂ : q p = r := (J.nativeCursor_level w).trans
    ((congrArg Prod.snd hb').symm.trans ((K.same_time b hb).trans ht))
  have hp : p ≤ cursor.depth := by
    by_contra h
    have he : q p ≤ q cursor.depth := W.schedule.1 (lt_of_not_ge h).le
    rw [hq₂,hq₁] at he
    exact har.not_ge he
  let B := nativeDelayedSpinAppendV4 (m := N) cursor p
  obtain ⟨e,he₀,he₁,hmeet⟩ := delayedSpinArm_exactLabelsV4 N p cursor.depth hp
  let eA : AppendLabel k ≃ Fin A.arity := Equiv.ofBijective (appendLabel A)
    ⟨freshLabels_injective A first second,appendLabel_surjective A⟩
  let lab : Fin A.arity ≃ SpinAddress B.after :=
    (eA.symm.trans (Equiv.sumCongr W.labels e)).trans (continuationGraftLabelsV4 B.arm cursor)
  let G : OriginalTree A.arity := ⟨W.depth,B.after,q,W.schedule,lab⟩
  have hLab (i : AppendLabel k) :
      G.labels (appendLabel A i) =
        continuationGraftLabelsV4 B.arm cursor (Equiv.sumCongr W.labels e i) := by
    change lab (eA i) = _
    simp only [lab, Equiv.trans_apply, Equiv.symm_apply_apply] <;> rfl
  have hpair : terminalMeet A.after A.first A.second = r ∧ terminalMeet A.after A.second A.first = r := by
    unfold terminalMeet
    rw [vertexMeet_swap _ (A.after.skeleton.terminal A.second), twoFresh_vertexMeet A first second distinct]
    simp [vertexAddress,addressMeet,time]
  have hTable (i j : AppendLabel k) := nativeMeet_eq_contacts A a a r r
    (futureExit_contacts A ha loc outside parent first) (futureExit_contacts A ha loc outside parent second)
    hpair.1 hpair.2 i j
  have hCross (i : Fin k) (f : Bool) :
      meetLevel G.level (G.labels (appendLabel A (.inl i))) (G.labels (appendLabel A (.inr f))) =
        addressMeet H.skeleton (oldTerminal H i) a := by
    rw [hLab,hLab]
    change q (observationCommonLevel _
      (continuationGraftLabelsV4 B.arm cursor (.inl (W.labels i)))
      (continuationGraftLabelsV4 B.arm cursor (.inr (e f)))) = _
    rw [continuationGraftLabel_cross_meetV4]
    exact (structuralCrossMeetV4 J v i).trans (crossContact_kept K S.spin a ha v ha' i)
  have hNewMeet : meetLevel G.level (G.labels (appendLabel A (.inr false)))
      (G.labels (appendLabel A (.inr true))) = r := by
    rw [hLab,hLab]
    change q (observationCommonLevel _
      (continuationGraftLabelsV4 B.arm cursor (.inr (e false)))
      (continuationGraftLabelsV4 B.arm cursor (.inr (e true)))) = _
    rw [continuationGraftLabel_fresh_meetV4]
    exact (congrArg q hmeet).trans hq₂
  have hAll (i j : Fin A.arity) :
      meetLevel A.after.original.level (A.after.original.labels i) (A.after.original.labels j) =
        meetLevel G.level (G.labels i) (G.labels j) := by
    obtain ⟨i,rfl⟩ := appendLabel_surjective A i
    obtain ⟨j,rfl⟩ := appendLabel_surjective A j
    change labeledNativeMeet A i j = _
    rw [hTable]
    rcases i with i | i <;> rcases j with j | j
    · rw [hLab,hLab]
      change _ = q (observationCommonLevel _
        (continuationGraftLabelsV4 B.arm cursor (.inl (W.labels i)))
        (continuationGraftLabelsV4 B.arm cursor (.inl (W.labels j))))
      rw [continuationGraftLabel_old_meetV4]
      exact (oldContacts_kept K S.spin i j).symm
    · cases j <;> exact (hCross i _).symm
    · cases i
      · rw [meetLevel_commV3]
        exact (keptAddressMeet_comm K S.spin a ha v ha' j).trans (hCross j false).symm
      · rw [meetLevel_commV3]
        exact (keptAddressMeet_comm K S.spin a ha v ha' j).trans (hCross j true).symm
    · cases i <;> cases j
      · simp only [meetLevel,observationCommonLevel_self,G.schedule.2.1]
      · exact hNewMeet.symm
      · rw [meetLevel_commV3]
        exact hNewMeet.symm
      · simp only [meetLevel,observationCommonLevel_self,G.schedule.2.1]
  rw [rowTestValue_eq_of_meets D hR _ _ hAll]
  let κ := (nativeFuturePairKernelV4 R (q cursor.depth) (q p)).comap
    (nativeGraftEntranceV4 R q cursor) (measurable_nativeGraftEntranceV4 R q cursor)
  let μ := rawLaw R q W.tree
  let _ := nativeFuturePairKernelV4_markov R hR (q cursor.depth) (q p) (W.schedule.1 hp)
  let _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ _
  let _ : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 N R hR).2.2.2.2.2.2.2
    W.depth q W.tree W.schedule.2.1 W.schedule.1 W.schedule.2.2
  let spin (x : RawSample N W.tree) := fun i : Fin k => spinAt (W.labels i) x.2
  let f (x : RawSample N W.tree × (SourceSpin D × SourceSpin D)) := P (spin x.1) * (F x.2.1 * F x.2.2)
  have hSpin : Measurable spin := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin W.tree (W.labels i)).comp measurable_snd
  have hf : Measurable f := ((measurable_of_finite P).comp (hSpin.comp measurable_fst)).mul
    (((measurable_of_finite F).comp measurable_snd.fst).mul ((measurable_of_finite F).comp measurable_snd.snd))
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x : (Fin k → SourceSpin D) × (SourceSpin D × SourceSpin D) =>
    ‖P x.1 * (F x.2.1 * F x.2.2)‖)).bddAbove
  have hF : Integrable f (μ ⊗ₘ κ) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (.of_forall fun x => hC ⟨(spin x.1,x.2),rfl⟩)
  have hLaw : (rawLaw R G.level G.tree).map B.read = μ ⊗ₘ κ :=
    nativeDelayedSpinAppendV4_law R hR q W.schedule.2.1 W.schedule.1 cursor p hp
  have hTest : rowTestValue D R G (nativePairPayoffV4 D A P F) =
      ∫ x, f (B.read x) ∂rawLaw R G.level G.tree := by
    unfold rowTestValue nativePairPayoffV4
    apply integral_congr_ae
    filter_upwards [] with x
    have ho (i : Fin k) : spinAt (G.labels (A.keep.spin i)) x.2 = spin (B.read x).1 i := by
      change spinAt (G.labels (appendLabel A (.inl i))) x.2 = _
      rw [hLab]
      exact continuationGraftLabel_old_spinV4 B.arm B.readArm cursor (W.labels i) x.2
    have h₁ : spinAt (G.labels A.first) x.2 = (B.read x).2.1 := by
      change spinAt (G.labels (appendLabel A (.inr false))) x.2 = _
      rw [hLab]
      exact continuationGraftLabel_new_spinV4 B.arm B.readArm cursor (e false) Prod.fst he₀ x.2
    have h₂ : spinAt (G.labels A.second) x.2 = (B.read x).2.2 := by
      change spinAt (G.labels (appendLabel A (.inr true))) x.2 = _
      rw [hLab]
      exact continuationGraftLabel_new_spinV4 B.arm B.readArm cursor (e true) Prod.snd he₁ x.2
    exact congrArg₂ (· * ·) (congrArg P (funext ho))
      (congrArg₂ (· * ·) (congrArg F h₁) (congrArg F h₂))
  rw [hTest, ← integral_map B.measurable_read.aemeasurable hf.aestronglyMeasurable, hLaw,
    Measure.integral_compProd hF]
  refine Eq.trans ?_ (futurePairConditionalPayoff_resolutionV4 D R hR H a b ha S r har.le P F)
  unfold futurePairConditionalPayoffV4
  apply integral_congr_ae
  filter_upwards [] with x
  change (∫ y, P (spin x) * (F y.1 * F y.2) ∂κ x) = _
  rw [integral_const_mul]
  change P (spin x) * (∫ y, F y.1 * F y.2 ∂κ x) =
    P (spin x) * sourceFutureSquare R x.1 (K.point a).2 r (sourceAddressField R J (K.point a) x) F
  have hLevel : q cursor.depth = J.skeleton.level v := J.nativeCursor_level v
  have har' : J.skeleton.level v ≤ r := (hLevel.symm.trans hq₁).le.trans har.le
  dsimp only [κ]
  rw [Kernel.comap_apply, nativeGraftEntranceV4, nativeCursor_entrance_eq_sourceAddressFieldV4 R J v x,
    hLevel, hq₂, nativeFuturePairKernelV4_integral R hR x.1 _ _ har', ha']

end SKUpper.Marked
