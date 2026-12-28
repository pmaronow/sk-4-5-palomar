module
public import SX.Short.Statements.Higher
import EnergyTrimNamed
import HeatPairTrialMarginal
import HeatCubicEndpointFamily
import HeatCubicSlotFubini
import PlacementMultiplicity
import UpperMeshTruncation
import UShortTrialVariance
import UShortResponseDepth

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.Placement Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Sites
open Cavity History Thermal SKSharp.Path BudgetScale UpperFlank
open scoped Classical Topology

noncomputable section

private theorem jointPast_levels {h : ℕ} (v : Fin h → Level) :
    (jointPast v).map Prod.fst = List.ofFn v := by
  rw [jointPast, List.map_ofFn]
  rfl

private theorem comb_ordered_weak {X : Type} (x y : X) (p : Level) (L : Observations X) (q : Level)
    (h : List.Pairwise (· ≤ ·) (q :: (L.map Prod.fst ++ [p]))) :
    Deletion.Ordered q (combTree x y p L) := by
  induction L generalizing q with
  | nil => simpa [comb_empty, Scalar.scalarPairTree, twig, Deletion.Ordered, Deletion.OrderedForest] using h
  | cons z L ih =>
    obtain ⟨r, a, b⟩ := z
    rw [comb_cons]
    exact ⟨(List.pairwise_cons.mp h).1 r (by simp), trivial, trivial,
      ih r (List.pairwise_cons.mp h).2, trivial⟩

private theorem joint_ordered_weak {D : Trial} {h : ℕ} {t : JointTimes h}
    (ht : t ∈ jointDomain D h (· ≤ ·)) :
    Deletion.Ordered 0 (jointTree t) := by
  unfold jointTree
  apply comb_ordered_weak
  rw [jointPast_levels]
  exact List.pairwise_cons.mpr ⟨fun _ _ => bot_le, ht.1⟩

private theorem shape_count {X : Type} (T : CompactTree X) (x : X) :
    (shapeLabels (shapeOf T).1).count x = T.labels.count x := by
  rw [← labels_realize _ (shapeOf T).2, realize_shapeOf]

private theorem named_trim_forward {X : Type} {D : Trial} (ht : 0 < D.ρ)
    (T U : CompactTree X) (ho : T.forward 0) (M : Finset X)
    (hn : T.labels.Nodup) (hT : ∀ x ∈ M, x ∈ T.labels) (hU : U.labels = M.val)
    (he : T.trimKeep (fun x => x ∈ M) = some U)
    (F : Assignment (Configuration D.N) M → ℝ) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun y => F (fun x => y x)) =
      U.namedEval (trialCompleted D ht) D.profile.val D.s (fun y => F (fun x => y x)) := by
  let B := trialCompleted D ht
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let u := (shapeOf U).1
  let r := (shapeOf U).2
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ := outcomeSingleton (S := Configuration D.N) u
  let _ := kernel_markov B D.profile.val 0 t q
  let _ := kernel_markov B D.profile.val 0 u r
  change (∫ y, F (readNames M t y) ∂spinLaw B D.profile.val D.s t q) =
    ∫ y, F (readNames M u y) ∂spinLaw B D.profile.val D.s u r
  rw [spinLaw, spinLaw, Measure.comp_eq_comp_const_apply, Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp Integrable.of_finite, Kernel.integral_comp Integrable.of_finite]
  exact integral_congr_ae (.of_forall (kernel_named_trim B D.profile.val 0 T U ho M F he
    (fun x hx => (shape_count T x).trans (Multiset.count_eq_one_of_mem hn (hT x hx)))
    (fun x hx => (shape_count U x).trans
      (hU.symm ▸ Multiset.count_eq_one_of_mem M.nodup hx))))

mutual
  private theorem trim_tree_reduced {X : Type} (keep : X → Prop) (T : CompactTree X)
      {U : CompactTree X} (h : T.trimKeep keep = some U) : U.Reduced := by
    cases T with
    | leaf A =>
      change (if A.filter keep = 0 then none else some (CompactTree.leaf (A.filter keep))) = some U at h
      split at h
      · contradiction
      · next hn => cases h; exact hn
    | fork q P =>
      have hP := trim_forest_reduced keep P
      rw [Deletion.trim_fork] at h
      cases he : P.trimKeep keep with
      | nil => rw [he, Deletion.contract] at h; contradiction
      | cons V Q =>
        rw [he] at hP h
        cases Q with
        | nil => cases h; exact hP.1
        | cons W Q => cases h; exact ⟨by simp [CompactForest.length]; omega, hP⟩
  termination_by structural T

  private theorem trim_forest_reduced {X : Type} (keep : X → Prop) (P : CompactForest X) :
      ReducedForest (P.trimKeep keep) := by
    cases P with
    | nil => trivial
    | cons T Q =>
      rw [CompactForest.trimKeep]
      cases he : T.trimKeep keep with
      | none => exact trim_forest_reduced keep Q
      | some U => exact ⟨trim_tree_reduced keep T he, trim_forest_reduced keep Q⟩
  termination_by structural P
end

private theorem filtered_labels {X : Type} (keep : X → Prop) (L : Multiset X) (M : Finset X)
    (hn : L.Nodup) (hm : ∀ z, z ∈ M ↔ z ∈ L ∧ keep z) :
    L.filter keep = M.val := by
  apply le_antisymm
  · exact (Multiset.le_iff_subset (hn.filter _)).mpr
      (fun z hz => (hm z).mpr (Multiset.mem_filter.mp hz))
  · exact (Multiset.le_iff_subset M.nodup).mpr
      (fun z hz => Multiset.mem_filter.mpr ((hm z).mp hz))

private theorem trim_to_twig {X : Type} (keep : X → Prop) (T : CompactTree X)
    (hn : T.labels.Nodup) (x : X) (hx : x ∈ T.labels)
    (hk : ∀ z ∈ T.labels, keep z ↔ z = x) : T.trimKeep keep = some (twig x) := by
  obtain ⟨U,he⟩ := Spine.trim_some_of_mem T keep hx ((hk x hx).mpr rfl)
  have hL := T.trimKeep_labels keep
  rw [he, Option.elim_some] at hL
  have hF : T.labels.filter keep = {x} := filtered_labels keep T.labels {x} hn (by
    intro z
    rw [Finset.mem_singleton]
    exact ⟨fun e => e.symm ▸ ⟨hx, (hk x hx).mpr rfl⟩,
      fun hz => (hk z hz.1).mp hz.2⟩)
  rw [he, reduced_singleton (trim_tree_reduced keep T he) x (hL.trans hF)]

private theorem trim_plug_inside {X : Type} (keep : X → Prop) (S : Spine X) {T U : CompactTree X}
    (hS : ∀ x ∈ S.labels, ¬keep x) (hU : T.trimKeep keep = some U) :
    (S.plug T).trimKeep keep = some U := by
  induction S with
  | hole => exact hU
  | fork p L S R ih =>
    have hL : L.trimKeep keep = .nil :=
      CompactForest.trimKeep_eq_nil_of_none_kept keep L
        (fun x hx => hS x (by simp [Spine.labels, hx]))
    have hR : R.trimKeep keep = .nil :=
      CompactForest.trimKeep_eq_nil_of_none_kept keep R
        (fun x hx => hS x (by simp [Spine.labels, hx]))
    rw [Spine.plug, Deletion.trim_fork, Spine.trim_append, CompactForest.trimKeep, hL, hR,
      ih (fun x hx => hS x (by simp [Spine.labels, hx]))]
    rfl

private theorem trimmed_child {X : Type} (keep : X → Prop) (P : CompactForest X)
    {T U : CompactTree X} (hT : T ∈ P.trees) (he : T.trimKeep keep = some U) :
    U ∈ (P.trimKeep keep).trees := by
  obtain ⟨L,R,rfl⟩ := CompactForest.locate_tree T P hT
  rw [Spine.trim_append, CompactForest.trimKeep, he, Spine.forestTrees_append]
  simp [CompactForest.trees]

private theorem forest_two_of_mem {X : Type} (P : CompactForest X) {U V : CompactTree X}
    (hU : U ∈ P.trees) (hV : V ∈ P.trees) (hne : U ≠ V) (hP : P.length ≤ 2) :
    P = .cons U (.cons V .nil) ∨ P = .cons V (.cons U .nil) := by
  cases P with
  | nil => simp [CompactForest.trees] at hU
  | cons A P =>
    cases P with
    | nil =>
      simp only [CompactForest.trees, List.mem_singleton] at hU hV
      exact (hne (hU.trans hV.symm)).elim
    | cons B P =>
      have hnil : P = .nil := by
        cases P with
        | nil => rfl
        | cons C Q => simp only [CompactForest.length] at hP; omega
      subst P
      simp only [CompactForest.trees, List.mem_cons, List.not_mem_nil, or_false] at hU hV
      rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hne rfl).elim

private theorem trim_pair_forward_shape {X : Type} (T : CompactTree X)
    (hn : T.labels.Nodup) {x y : X} (hxy : x ≠ y) (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hs : ¬T.shareLeaf x y) :
    ∃ U, T.trimKeep (fun z => z ∈ ({x,y} : Finset X)) = some U ∧
      Rearranged U (Heat.Spine.pairSlot (T.sharedLevel x y) x y) := by
  let M : Finset X := {x,y}
  let keep := fun z => z ∈ M
  obtain ⟨S,p,P,A,B,hT,hA,hB,hAB,hxA,hyB,hp⟩ := T.splitPair_fork hn hx hy hs
  have hxP := (CompactForest.label_mem_trees P x).mpr ⟨A,hA,hxA⟩
  have hyP := (CompactForest.label_mem_trees P y).mpr ⟨B,hB,hyB⟩
  rw [hT, Spine.plug_labels] at hn
  obtain ⟨_,hP,hd⟩ := Multiset.nodup_add.mp hn
  change (forestLabels P).Nodup at hP
  have hS : ∀ z ∈ S.labels, ¬keep z := by
    intro z hz hk
    apply Multiset.disjoint_left.mp hd hz
    change z ∈ forestLabels P
    simp only [keep, M, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hxP
    · exact hyP
  have hchild (C : CompactTree X) (hC : C ∈ P.trees) : C.labels.Nodup := by
    obtain ⟨L,R,h⟩ := CompactForest.locate_tree C P hC
    rw [h, Spine.append_labels, forestLabels] at hP
    exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hP).2.1).1
  have hyA : y ∉ A.labels := fun hz => hAB (CompactForest.unique_label_child hP hA hB hz hyB)
  have hxB : x ∉ B.labels := fun hz => hAB (CompactForest.unique_label_child hP hA hB hxA hz)
  have htA := trim_to_twig keep A (hchild A hA) x hxA (by
    intro z hz
    simp only [keep, M, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.resolve_right (fun e => hyA (e ▸ hz)), Or.inl⟩)
  have htB := trim_to_twig keep B (hchild B hB) y hyB (by
    intro z hz
    simp only [keep, M, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.resolve_left (fun e => hxB (e ▸ hz)), Or.inr⟩)
  have hlen := reducedForest_length_le_card (trim_forest_reduced keep P)
  rw [CompactForest.trimKeep_labels] at hlen
  have hfilter := filtered_labels keep (forestLabels P) M hP (by
      intro z
      refine ⟨fun hz => ⟨?_,hz⟩, And.right⟩
      simp only [M, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxP
      · exact hyP)
  rw [hfilter] at hlen
  have hlen' : (P.trimKeep keep).length ≤ 2 := by simpa [M, hxy] using hlen
  have hne : twig x ≠ twig y := by
    intro he
    apply hxy
    simpa [twig] using he
  obtain hP' | hP' := forest_two_of_mem _ (trimmed_child keep P hA htA)
    (trimmed_child keep P hB htB) hne hlen'
  · refine ⟨Heat.Spine.pairSlot p x y, ?_, ?_⟩
    · rw [hT]
      apply trim_plug_inside keep S hS
      rw [Deletion.trim_fork, hP']
      rfl
    · rw [hp]
      exact Rearranged.refl _
  · refine ⟨Heat.Spine.pairSlot p y x, ?_, ?_⟩
    · rw [hT]
      apply trim_plug_inside keep S hS
      rw [Deletion.trim_fork, hP']
      rfl
    · rw [hp]
      exact Rearranged.swap p .nil (.cons (twig y) .nil) (.cons (twig x) .nil) .nil

private theorem named_pair_forward {X : Type} {D : Trial} (ht : 0 < D.ρ)
    (T : CompactTree X) (ho : T.forward 0) (hn : T.labels.Nodup)
    {x y : X} (hxy : x ≠ y) (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hs : ¬T.shareLeaf x y) (F : PairSpin D → ℝ) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun z => F (z x, z y)) =
      ∫ z, F z.2 ∂replicaLaw D (T.sharedLevel x y) := by
  let M : Finset X := {x,y}
  let q := T.sharedLevel x y
  let P := Spine.pairSlot q x y
  have hxM : x ∈ M := Finset.mem_insert_self ..
  have hyM : y ∈ M := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hM (z : X) (hz : z ∈ M) : z ∈ T.labels := by
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hP : P.labels = M.val := by
    change (Scalar.scalarPairTree x y q).labels = M.val
    rw [Scalar.scalarPairTree_labels]
    simp [M, hxy]
  obtain ⟨U,hU,hUP⟩ := trim_pair_forward_shape T hn hxy hx hy hs
  have hUl : U.labels = M.val := hUP.labels.trans hP
  let G (v : Assignment (Configuration D.N) M) := F (v ⟨x,hxM⟩, v ⟨y,hyM⟩)
  refine (named_trim_forward ht T U ho M hn hM hUl hU G).trans ?_
  refine (hUP.namedEval_eq _ _ _ (hUl.symm ▸ M.nodup) _).trans ?_
  have hFork := Spine.trialNamedEndpoint_pairFork D ht q hxy M hxM hyM F
  rw [Spine.namedTrialEndpoint, endpointValue] at hFork
  rw [CompactShape.clip_eq _ _ _
    (Spine.pairSlot_ordered (show (0 : Level) ≤ q from bot_le) x y), mapClocks_id] at hFork
  simpa only [CompactTree.namedEval, P, G, read_mem _ hxM, read_mem _ hyM] using hFork

section Comb

variable {X : Type}

private def pnames (x y : X) (b : List (ClockLevel × X × X)) : List X :=
  (b.flatMap fun w => [w.2.1, w.2.2]) ++ [x, y]

private theorem pnames_cons (x y : X) (q : ClockLevel) (c d : X)
    (b : List (ClockLevel × X × X)) :
    pnames x y ((q, c, d) :: b) = c :: d :: pnames x y b := by
  simp [pnames]

private theorem plabels_eq (x y : X) (p : ClockLevel) (b : List (ClockLevel × X × X)) :
    (combTree x y p b).labels = (pnames x y b : Multiset X) := by
  have h2 : (x ::ₘ y ::ₘ 0 : Multiset X) = (([x, y] : List X) : Multiset X) := rfl
  rw [comb_labels, h2]
  simp only [pnames, Multiset.coe_add]

private theorem pnodup_head (x y : X) (q : ClockLevel) (c d : X)
    (b : List (ClockLevel × X × X))
    (h : (pnames x y ((q, c, d) :: b)).Nodup) :
    c ≠ d ∧ c ∉ pnames x y b ∧ d ∉ pnames x y b ∧ (pnames x y b).Nodup := by
  rw [pnames_cons] at h
  obtain ⟨hcd, h2⟩ := List.nodup_cons.mp h
  obtain ⟨hd, h3⟩ := List.nodup_cons.mp h2
  exact ⟨fun e => hcd (e ▸ List.mem_cons_self), fun hc => hcd (List.mem_cons_of_mem _ hc), hd, h3⟩

private theorem pmem_labels (x y : X) (p : ClockLevel) (b : List (ClockLevel × X × X)) (z : X) :
    z ∈ (combTree x y p b).labels ↔ z ∈ pnames x y b := by
  rw [plabels_eq, Multiset.mem_coe]

private theorem pmem_of_mem (x y : X) (q : ClockLevel) (c d : X)
    (b : List (ClockLevel × X × X)) (h : (q, c, d) ∈ b) :
    c ∈ pnames x y b ∧ d ∈ pnames x y b := by
  have hc : c ∈ b.flatMap fun w => [w.2.1, w.2.2] :=
    List.mem_flatMap.mpr ⟨(q, c, d), h, by simp⟩
  have hd : d ∈ b.flatMap fun w => [w.2.1, w.2.2] :=
    List.mem_flatMap.mpr ⟨(q, c, d), h, by simp⟩
  exact ⟨List.mem_append_left _ hc, List.mem_append_left _ hd⟩

private theorem psharedLevel_mem (x y : X) (p : ClockLevel) :
    ∀ (b : List (ClockLevel × X × X)) (q : ClockLevel) (c d : X),
      (q, c, d) ∈ b → (pnames x y b).Nodup →
      (combTree x y p b).sharedLevel c d = q := by
  intro b
  induction b with
  | nil => intro q c d h; simp at h
  | cons z b ih =>
    intro q c d hm hnd
    obtain ⟨q', c', d'⟩ := z
    obtain ⟨hcd', hc', hd', hN⟩ := pnodup_head x y q' c' d' b hnd
    rw [comb_cons]
    rcases List.mem_cons.mp hm with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest,
        CompactTree.twig, CompactTree.labels, pmem_labels, hc', hd',
        hcd', Ne.symm hcd']
    · obtain ⟨hcN, hdN⟩ := pmem_of_mem x y q c d b h
      have hcc : c ≠ c' := fun e => hc' (e ▸ hcN)
      have hcd2 : c ≠ d' := fun e => hd' (e ▸ hcN)
      have hdc : d ≠ c' := fun e => hc' (e ▸ hdN)
      have hdd : d ≠ d' := fun e => hd' (e ▸ hdN)
      have hI := ih q c d h hN
      simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest,
        CompactTree.twig, CompactTree.labels, pmem_labels, hI, hcN, hdN,
        hcc, hcd2, hdc, hdd]

private theorem pnot_shareLeaf_comb (x y : X) (p : ClockLevel) :
    ∀ (b : List (ClockLevel × X × X)) (a c : X), a ≠ c →
      ¬ (combTree x y p b).shareLeaf a c := by
  intro b
  induction b with
  | nil =>
    intro a c hac h
    simp only [comb_empty, Scalar.scalarPairTree,
      CompactTree.shareLeaf, CompactTree.shareLeafForest,
      CompactTree.twig, Multiset.mem_cons,
      Multiset.notMem_zero, or_false] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hac (h1.trans h2.symm)
    · exact hac (h1.trans h2.symm)
  | cons z b ih =>
    intro a c hac h
    obtain ⟨q, c', d'⟩ := z
    rw [comb_cons] at h
    simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest,
      CompactTree.twig, Multiset.mem_cons,
      Multiset.notMem_zero, or_false] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
    · exact hac (h1.trans h2.symm)
    · exact hac (h1.trans h2.symm)
    · exact ih a c hac h3

end Comb

private theorem joint_pnames_nodup {j : ℕ} (v : Fin j → Level) :
    (pnames (Sum.inl (none, false) : Name (JointName j)) (Sum.inl (none, true))
      (jointPast v)).Nodup := by
  unfold pnames jointPast
  rw [List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      simp
    · rw [List.pairwise_ofFn]
      intro i i' hii'
      have hne : i ≠ i' := ne_of_lt hii'
      simp [Function.onFun]
      exact fun h => hne h.symm
  · intro a ha b hb
    simp only [List.mem_flatMap, List.mem_ofFn] at ha
    obtain ⟨w, ⟨i, rfl⟩, ha⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private theorem joint_nodup {j : ℕ} (x : JointTimes j) : (jointTree x).labels.Nodup := by
  unfold jointTree
  rw [plabels_eq, Multiset.coe_nodup]
  exact joint_pnames_nodup x.1

private theorem joint_mem {j : ℕ} (x : JointTimes j) (i : Fin j) (b : Bool) :
    (Sum.inl (some i, b) : Name (JointName j)) ∈ (jointTree x).labels := by
  unfold jointTree
  rw [pmem_labels]
  have h := pmem_of_mem (Sum.inl (none, false) : Name (JointName j)) (Sum.inl (none, true))
    (x.1 i) (Sum.inl (some i, false)) (Sum.inl (some i, true)) (jointPast x.1)
    (by simp [jointPast, List.mem_ofFn])
  cases b
  · exact h.1
  · exact h.2

private theorem joint_cut_share {j : ℕ} (x : JointTimes j) (i : Fin j) :
    (jointTree x).sharedLevel (Sum.inl (some i, false)) (Sum.inl (some i, true)) = x.1 i := by
  unfold jointTree
  refine psharedLevel_mem _ _ _ _ _ _ _ ?_ (joint_pnames_nodup x.1)
  simp [jointPast, List.mem_ofFn]

private theorem joint_not_share {j : ℕ} (x : JointTimes j) (i : Fin j) :
    ¬ (jointTree x).shareLeaf (Sum.inl (some i, false)) (Sum.inl (some i, true)) :=
  pnot_shareLeaf_comb _ _ _ _ _ _ (by simp)

private theorem joint_old_moment {D : Trial} (ht : 0 < D.ρ) {l : ℕ} (t : JointTimes l)
    (hdom : t ∈ jointDomain D l (· ≤ ·)) (i : Fin l) (W : ℝ) (K : ℕ) :
    jointExpect D ht (jointTree t) (fun y =>
      |(overlap D.N (y (some i, false)) (y (some i, true)) - expectedSelfOverlap D (t.1 i)) / W| ^ K) =
      replicaMoment D (t.1 i) W K := by
  have ho : (jointTree t).forward 0 := Sites.forward 0 _ (joint_ordered_weak hdom)
  have hxy : (Sum.inl (some i, false) : Name (JointName l)) ≠ Sum.inl (some i, true) := by simp
  have h := named_pair_forward ht (jointTree t) ho (joint_nodup t) hxy (joint_mem t i false)
    (joint_mem t i true) (joint_not_share t i)
    (fun p : PairSpin D => |(overlap D.N p.1 p.2 - expectedSelfOverlap D (t.1 i)) / W| ^ K)
  rw [joint_cut_share t i] at h
  exact h

private theorem jointExpect_repr (D : Trial) (ht : 0 < D.ρ) {O : Type}
    (T : CompactTree (Name O)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Finite Ω) (_ : MeasurableSingletonClass Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (Φ : Ω → (O → Configuration D.N)),
      ∀ G : (O → Configuration D.N) → ℝ, jointExpect D ht T G = ∫ σ, G (Φ σ) ∂μ :=
  ⟨Outcome (Configuration D.N) (shapeOf T).1,
    inferInstance, inferInstance,
    outcomeSingleton (S := Configuration D.N) (shapeOf T).1,
    spinLaw (trialCompleted D ht) D.profile.val D.s (shapeOf T).1 (shapeOf T).2,
    spinLaw_probability _ _ _ _ _,
    fun σ => old (readName (shapeOf T).1 σ),
    fun _ => rfl⟩

private theorem one_add_pow_le (x : ℝ) (hx : 0 ≤ x) (K : ℕ) :
    (1 + x) ^ K ≤ 2 ^ K * (1 + x ^ K) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ K ≤ 2 ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
      _ ≤ 2 ^ K * (1 + x ^ K) := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (pow_nonneg hx K))
  · calc (1 + x) ^ K ≤ (2 * x) ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
      _ = 2 ^ K * x ^ K := mul_pow _ _ _
      _ ≤ 2 ^ K * (1 + x ^ K) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem prod_le_sum_pow {l : ℕ} (hl : 0 < l) (b : Fin l → ℝ) (hb : ∀ j, 0 ≤ b j) :
    ∏ j, b j ≤ ∑ j, b j ^ l := by
  have hne : (Finset.univ : Finset (Fin l)).Nonempty := ⟨⟨0, hl⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ b hne
  calc ∏ j, b j ≤ ∏ _j : Fin l, b j₀ :=
        Finset.prod_le_prod₀ (fun j _ => hb j) (fun j _ => hj₀ j (Finset.mem_univ _))
    _ = b j₀ ^ l := by simp
    _ ≤ ∑ j, b j ^ l :=
        Finset.single_le_sum (f := fun j => b j ^ l) (fun j _ => pow_nonneg (hb j) l)
          (Finset.mem_univ j₀)

private theorem pointwise_high {l : ℕ} (hl : 0 < l) (a : Fin l → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (∏ j, (1 + a j)) ^ 4000 ≤ 2 ^ (4000 * l) * ∑ j, (1 + a j ^ (4000 * l)) := by
  rw [← Finset.prod_pow]
  refine (prod_le_sum_pow hl _ (fun j => pow_nonneg (by linarith [ha j]) _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← pow_mul]
  exact one_add_pow_le (a j) (ha j) _

private theorem high_moment {D : Trial} (ht : 0 < D.ρ) {l : ℕ} (hl : 0 < l) (t : JointTimes l)
    (hdom : t ∈ jointDomain D l (· ≤ ·)) (G : JointTest l D.N) {W c R : ℝ} (hW : 0 < W)
    (hc : 0 ≤ c)
    (hG : ∀ y, |G y| ≤ c * ∏ j, (1 + |overlap D.N (y (some j, false)) (y (some j, true)) -
      expectedSelfOverlap D (t.1 j)| / W))
    (hM : ∀ j, replicaMoment D (t.1 j) W (4000 * l) ≤ R) :
    jointExpect D ht (jointTree t) (fun y => |G y| ^ 4000) ≤
      c ^ 4000 * (2 ^ (4000 * l) * (l * (1 + R))) := by
  let K := 4000 * l
  let X : Fin l → (JointName l → Configuration D.N) → ℝ := fun j y =>
    |(overlap D.N (y (some j, false)) (y (some j, true)) - expectedSelfOverlap D (t.1 j)) / W|
  have hX (j : Fin l) (y : JointName l → Configuration D.N) :
      |overlap D.N (y (some j, false)) (y (some j, true)) - expectedSelfOverlap D (t.1 j)| / W =
        X j y := by
    simp only [X, abs_div, abs_of_pos hW]
  have hMom (j : Fin l) : jointExpect D ht (jointTree t) (fun y => X j y ^ K) ≤ R := by
    have h := joint_old_moment ht t hdom j W K
    exact (le_of_eq h).trans (hM j)
  obtain ⟨Ω, _, _, _, μ, _, Φ, hr⟩ := jointExpect_repr D ht (jointTree t)
  have := Fintype.ofFinite Ω
  rw [hr]
  simp only [hr] at hMom
  have hpt (σ : Ω) : |G (Φ σ)| ^ 4000 ≤
      c ^ 4000 * (2 ^ K * ∑ j, (1 + X j (Φ σ) ^ K)) := by
    have h1 := hG (Φ σ)
    simp only [hX] at h1
    calc |G (Φ σ)| ^ 4000 ≤ (c * ∏ j, (1 + X j (Φ σ))) ^ 4000 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 _
      _ = c ^ 4000 * (∏ j, (1 + X j (Φ σ))) ^ 4000 := mul_pow _ _ _
      _ ≤ c ^ 4000 * (2 ^ K * ∑ j, (1 + X j (Φ σ) ^ K)) :=
          mul_le_mul_of_nonneg_left (pointwise_high hl _ (fun j => abs_nonneg _))
            (pow_nonneg hc _)
  calc ∫ σ, |G (Φ σ)| ^ 4000 ∂μ
      ≤ ∫ σ, c ^ 4000 * (2 ^ K * ∑ j, (1 + X j (Φ σ) ^ K)) ∂μ :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = c ^ 4000 * (2 ^ K * ∑ j, (1 + ∫ σ, X j (Φ σ) ^ K ∂μ)) := by
        rw [integral_const_mul, integral_const_mul,
          integral_finsetSum _ (fun j _ => Integrable.of_finite)]
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_add (integrable_const _) Integrable.of_finite, integral_const]
        simp
    _ ≤ c ^ 4000 * (2 ^ K * ∑ _j : Fin l, (1 + R)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => by linarith [hMom j]) (by positivity)) (pow_nonneg hc _)
    _ = c ^ 4000 * (2 ^ (4000 * l) * (l * (1 + R))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl

private theorem trimmed_all (s : ShortScope) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n,
      ∀ᵐ q ∂x.η₀, ∀ k : ℕ, 2 ≤ k → ((2*k:ℕ):ℝ) ≤ (root n)⁻¹ →
        replicaMoment x.D q x.W k ≤ (momentConstant s.top s.C*(k:ℝ)^7)^k := by
  filter_upwards [trial_trimmed_replica_moments s.beta s.c s.q s.interior] with n hMom
  intro x
  have hN : x.D.N = n := x.time.1
  have hρ : x.D.ρ = x.ρ := x.time.2.2.1
  have hA : x.A = x.ρ / hardStart n := by
    change x.D.ρ / hardStart x.D.N = _
    rw [hρ,hN]
  have hOρ : hardStart x.O.N ≤ x.O.ρ := by
    rw [x.time.1, x.time.2.2.1]
    exact x.hρ
  have hN₂ : 2 ≤ x.D.N := hN.symm ▸ x.size
  have hHalf : x.D.ρ ≤ 1/2 := hρ.symm ▸ x.ht
  obtain ⟨clock,mass⟩ := trialCenterClock x.O x.D hOρ hN₂ hHalf x.penalty
  have hCDF : Continuous (fun q : Level => cdf x.D q) := by
    rw [show (fun q : Level => cdf x.D q) = scalarFullCDF x.D ∘ varianceMap x.D from
      funext fun q => (mass.1 q).1.symm]
    exact mass.2.2.2.2.1.comp (varianceMap_continuous clock)
  let ν := baseBand x.O x.D s.top x.A x.i
  have hν := baseBand_le x.O x.D s.top x.A x.i
  let _ := freeMeasure_finite_reserve x.D
  let _ : IsFiniteMeasure ν := isFiniteMeasure_of_le (freeMeasure x.D)
    (hν.2.trans Measure.restrict_le_self)
  let _ := x.finiteBase
  have hCap : x.ρ / hardStart n ≤ (radius n)^(-(7/20:ℝ)) := by
    rw [← hA]
    exact x.cap
  have hHigh : (x.ρ / hardStart n)^(-(501/500:ℝ)) ≤ x.v := by
    rw [← hA]
    exact x.high
  have hBand : ∀ᵐ q ∂ν, q ∈ closedBand x.D s.top (x.ρ / hardStart n) x.v := by
    rw [← hA]
    exact baseBand_ae x.O x.D s.top x.A x.i hCDF
  let W := UpperFlank.width (radius n) (x.ρ / hardStart n)
  have hW : W = x.W := by
    change UpperFlank.width (radius n) (x.ρ / hardStart n) =
      UpperFlank.width (radius x.D.N) x.A
    rw [← hA, hN]
  have hTrim : x.η₀ ≤ trimmedMeasure ν W (W/flankFactor (x.ρ / hardStart n) x.v) := by
    rw [hW, ← hA]
    exact x.geometry.2.2.2.1
  have h := hMom x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty _ x.controls x.delta
    hCap x.v hHigh x.band (ν := ν) (ζ := x.η₀) hν.1 hBand hTrim
  filter_upwards [h] with q hq
  intro k hk hk₀
  have hq' : replicaMoment x.D q W k ≤ (momentConstant s.top s.C*(k:ℝ)^7)^k := hq k hk hk₀
  rwa [hW] at hq'

private theorem price_absorb (Mc : ℝ) (hMc : 0 ≤ Mc) (c0 : ℕ) (hc0 : Mc ≤ 2 ^ c0)
    (a m l k : ℕ) (hl : l ≤ m + 2)
    (hk : 4000 * a + 16001 + 8000 * c0 + 448000000 ≤ k) :
    ((2:ℝ) ^ (a * (m + 1) ^ 2)) ^ 4000 *
      (2 ^ (4000 * l) * (l * (1 + (Mc * ((4000 * l : ℕ) : ℝ) ^ 7) ^ (4000 * l)))) ≤
      Sides.price m k := by
  set K := 4000 * l with hKdef
  have hK : K ≤ 8000 * (m + 1) := by omega
  have hK7 : ((K : ℕ) : ℝ) ^ 7 ≤ 2 ^ (7 * K) := by
    rw [pow_mul']
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 7
    exact_mod_cast (Nat.lt_two_pow_self).le
  have hR : (Mc * ((K : ℕ) : ℝ) ^ 7) ^ K ≤ (2:ℝ) ^ ((c0 + 7 * K) * K) := by
    calc (Mc * ((K : ℕ) : ℝ) ^ 7) ^ K ≤ ((2:ℝ) ^ c0 * 2 ^ (7 * K)) ^ K :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul hc0 hK7 (by positivity) (by positivity)) K
      _ = (2:ℝ) ^ ((c0 + 7 * K) * K) := by rw [← pow_add, ← pow_mul]
  have hl2 : (l : ℝ) ≤ 2 ^ K := by
    have : l < 2 ^ K := lt_of_le_of_lt (by omega : l ≤ K) Nat.lt_two_pow_self
    exact_mod_cast this.le
  have h1R : 1 + (Mc * ((K : ℕ) : ℝ) ^ 7) ^ K ≤ 2 ^ (1 + (c0 + 7 * K) * K) := by
    rw [pow_add]
    have h1 : (1:ℝ) ≤ 2 ^ ((c0 + 7 * K) * K) := one_le_pow₀ (by norm_num)
    linarith
  have hprod : (l : ℝ) * (1 + (Mc * ((K : ℕ) : ℝ) ^ 7) ^ K) ≤
      2 ^ K * 2 ^ (1 + (c0 + 7 * K) * K) :=
    mul_le_mul hl2 h1R (by positivity) (by positivity)
  have hE : 4000 * (a * (m + 1) ^ 2) + (K + (K + (1 + (c0 + 7 * K) * K))) ≤ k * (m + 1) ^ 2 := by
    have hM1 : 1 ≤ (m + 1) := by omega
    have hMM : (m + 1) ≤ (m + 1) ^ 2 := by nlinarith
    have hKK : K * K ≤ 64000000 * (m + 1) ^ 2 := by nlinarith
    have hc0K : c0 * K ≤ 8000 * c0 * (m + 1) ^ 2 := by nlinarith
    have hKM : K ≤ 8000 * (m + 1) ^ 2 := by nlinarith
    have hOne : 1 ≤ (m + 1) ^ 2 := by nlinarith
    have hkM : (4000 * a + 16001 + 8000 * c0 + 448000000) * (m + 1) ^ 2 ≤ k * (m + 1) ^ 2 :=
      Nat.mul_le_mul_right _ hk
    nlinarith
  unfold Sides.price
  calc ((2:ℝ) ^ (a * (m + 1) ^ 2)) ^ 4000 *
        (2 ^ K * (l * (1 + (Mc * ((K : ℕ) : ℝ) ^ 7) ^ K)))
      ≤ ((2:ℝ) ^ (a * (m + 1) ^ 2)) ^ 4000 * (2 ^ K * (2 ^ K * 2 ^ (1 + (c0 + 7 * K) * K))) := by
        gcongr
    _ = (2:ℝ) ^ (4000 * (a * (m + 1) ^ 2) + (K + (K + (1 + (c0 + 7 * K) * K)))) := by
        rw [← pow_mul, mul_comm (a * (m + 1) ^ 2) 4000, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (k * (m + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) hE

private theorem case_rho_bound {s : ShortScope} {n : ℕ} (x : ShortCase s n) (hn : 0 < n) :
    x.ρ ≤ LowerTruncation.parameter n ^ 32 := by
  have hr := radius_pos hn
  have hcap := x.cap
  change x.O.ρ / radius x.O.N ^ 2 ≤ radius n ^ (-(7/20:ℝ)) at hcap
  rw [x.time.1, x.time.2.2.1] at hcap
  calc
    x.ρ ≤ radius n ^ (-(7/20:ℝ)) * radius n ^ 2 := (div_le_iff₀ (pow_pos hr 2)).mp hcap
    _ = radius n ^ (33/20:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]
      norm_num
    _ ≤ LowerTruncation.parameter n ^ 32 := by
      rw [LowerTruncation.parameter_sqrt, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hr (radius_le hn) (by norm_num)

private theorem tail_scale (C : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < n ∧
    C * LowerTruncation.parameter n ^ 2 ≤ radius n ^ (3/100:ℝ) := by
  have hCut : Tendsto (fun n => C * radius n ^ (1/800:ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0:ℝ) (1/800:ℝ) (Or.inr (by norm_num))).tendsto.comp
      smallRadius
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1/800:ℝ) ≠ 0), mul_zero] using
      h.const_mul C
  filter_upwards [eventually_gt_atTop (0:ℕ), hCut.eventually_le_const zero_lt_one] with n hn hc
  have hr := radius_pos hn
  refine ⟨hn, ?_⟩
  calc
    C * LowerTruncation.parameter n ^ 2 = (C * radius n ^ (1/800:ℝ)) * radius n ^ (3/100:ℝ) := by
      rw [LowerTruncation.parameter, ← Real.rpow_mul_natCast hr.le, mul_assoc, ← Real.rpow_add hr]
      norm_num
    _ ≤ radius n ^ (3/100:ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hr.le (3/100:ℝ))

private theorem order_root : ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, l ≤ shortResponseDepth n + 2 →
    ((2 * (4000 * l) : ℕ) : ℝ) ≤ (root n)⁻¹ := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    polylog_to_root (A := 80000) (by norm_num) 1] with n hn hRoot l hl
  have hd := shortResponseDepth_size hn
  have hℓ := ell_ge_one hn
  have h13 : (ell n) ^ (1/3:ℝ) ≤ ell n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hℓ (by norm_num : (1/3:ℝ) ≤ 1)
  have hl' : (l : ℝ) ≤ (shortResponseDepth n : ℝ) + 2 := by exact_mod_cast hl
  push_cast
  rw [pow_one] at hRoot
  nlinarith

public theorem ShortHighTail : SKSharp.ShortHighTailStatement := by
  unfold ShortHighTailStatement ShortThen
  intro Z _ s a
  obtain ⟨C, -, hMesh⟩ := SKSharp.Path.mesh_truncation s.beta
  have hMc : 0 ≤ momentConstant s.top s.C := (momentConstant_pos s.top s.C).le
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt (momentConstant s.top s.C) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (4000 * a + 16001 + 8000 * c0 + 448000000)] with k hk
  filter_upwards [hMesh 20, tail_scale C, trimmed_all s, order_root] with n mesh hs hMom hOrd
  obtain ⟨hn, hcut⟩ := hs
  intro x _ u hu f w hw hP
  have hN : x.D.N = n := x.time.1
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hMarks, hStage, _, _, hTwig, _⟩ := hP
    obtain ⟨hActive, _, hPastMeas, _, _⟩ := hMarks
    obtain ⟨_, _, hDom⟩ := hStage
    obtain ⟨B, hCaps⟩ := hu.caps
    let _ : IsFiniteMeasure u.ζ := hu.finite
    have hW : 0 < x.W := by
      change 0 < UpperFlank.width (radius x.D.N) x.A
      unfold UpperFlank.width
      have hA : 0 < x.A := zero_lt_one.trans_le x.one
      positivity [radius_pos x.D.positiveSize]
    have hlpos : 0 < u.len w := by
      unfold ShortRun.len ShortRun.seed
      split_ifs <;> omega
    have hlm : u.len w ≤ w.length + 2 := by
      unfold ShortRun.len ShortRun.seed
      split_ifs <;> omega
    have hld : u.len w ≤ shortResponseDepth n + 2 := by
      have hw' : w.length ≤ shortResponseDepth n := by
        have : x.d = shortResponseDepth n := by
          change shortResponseDepth x.D.N = _
          rw [hN]
        omega
      omega
    have hK2 : 2 ≤ 4000 * u.len w := by omega
    have hPast : ∀ᵐ z ∂u.χ, ∀ r, replicaMoment x.D (u.past w z r) x.W (4000 * u.len w) ≤
        (momentConstant s.top s.C * ((4000 * u.len w : ℕ) : ℝ) ^ 7) ^ (4000 * u.len w) := by
      apply ae_all_iff.mpr
      intro r
      have hζ := rankHistory_marginal hu.growth.rankMeas hu.growth.rankDom hu.growth.markDom
        (hActive r)
      have h := ae_of_ae_map (hPastMeas r).aemeasurable
        ((hMom x).filter_mono (ae_mono (hζ.trans hCaps.sub)))
      filter_upwards [h] with z hz
      exact hz _ hK2 (hOrd _ hld)
    intro b
    filter_upwards [hDom, hTwig, hPast] with z hd htw hp
    have hdom : u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) := hd.2.2.2.2.2.2.2 b
    have hG := htw.2.1
    have hBound := high_moment f.ht.1 hlpos (u.upper w b z) hdom (u.centered f w z) hW
      (by positivity) hG hp
    refine hBound.trans ?_
    exact price_absorb _ hMc c0 hc0.le a w.length (u.len w) k hlm hk
  ·
    have hEq : x.r = radius n := congrArg radius hN
    have hMeshBound := mesh x.ρ x.hρ (case_rho_bound x hn) x.O x.time
      x.ordinary x.μ x.penalty
    have hb : C * LowerTruncation.parameter n ^ 2 ≤ x.newClip := by
      change _ ≤ x.r ^ (3/100:ℝ)
      rwa [hEq]
    refine (show ∀ᵐ q ∂freeMeasure x.D, q ∈ freeSupport x.D from Measure.support_mem_ae).mono
      fun q hq => ?_
    let _ : IsProbabilityMeasure (replicaLaw x.D q) :=
      vectorConditionalReplicaLaw_probability _ _ _ _ _ _
    refine (measureReal_mono (μ := replicaLaw x.D q) (fun _ hw => hb.trans_lt hw)
      (measure_ne_top _ _)).trans ?_
    rw [hEq]
    exact hMeshBound q hq

end

end SKSharp.Short.Proofs
