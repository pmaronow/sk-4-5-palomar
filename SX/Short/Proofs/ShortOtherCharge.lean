module
public import SX.Short.Statements.Weights
import EnergyTrimNamed
import HeatPairTrialMarginal
import HeatCubicEndpointFamily
import HeatCubicSlotFubini
import HeatCubicSlotSum
import HeatCubicPanelIntegrate
import PlacementMultiplicity
import LowerReplicaMoments
import LowerReplicaJoint
import EnergyThermalSignedMoments
import UShortRankFamilyEnergy

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.Placement Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Sites
open Cavity History Thermal SKSharp.Path BudgetScale UpperFlank
open scoped Classical

noncomputable section
private theorem jointPast_levels {h : ℕ} (v : Fin h → Level) :
    (jointPast v).map Prod.fst = List.ofFn v := by
  rw [jointPast, List.map_ofFn]
  rfl

private theorem retime_comb {X : Type} (g : Times) (x y : X) (p : Level) (L : Observations X) :
    (combTree x y p L).retimeClocks g = combTree x y (g p) (L.map fun z => (g z.1, z.2)) := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨q, a, b⟩ := z
    rw [comb_cons, List.map_cons, comb_cons]
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, retimeTwig, ih]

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

private theorem fold_clock_fixed {h : ℕ} (v : Fin h → Level) (t : JointTimes h)
    (L : List (Fin h)) (σ : Times) (q : Level) (hq : ∀ i ∈ L, v i ≠ q) :
    (L.foldl (fun τ i => Function.update τ (v i) (t.1 i)) σ) q = σ q := by
  induction L generalizing σ with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons, ih _ (fun j hj => hq j (List.mem_cons_of_mem _ hj)),
      Function.update_of_ne (hq _ List.mem_cons_self).symm]

private theorem fold_clock_read {h : ℕ} (v : Fin h → Level) (t : JointTimes h)
    (hv : Function.Injective v) (L : List (Fin h)) (σ : Times) (i : Fin h) (hi : i ∈ L) :
    (L.foldl (fun τ j => Function.update τ (v j) (t.1 j)) σ) (v i) = t.1 i := by
  induction L generalizing σ with
  | nil => simp at hi
  | cons j L ih =>
    rw [List.foldl_cons]
    by_cases hi' : i ∈ L
    · exact ih _ hi'
    · have he := (List.mem_cons.mp hi).resolve_right hi'
      subst j
      rw [fold_clock_fixed v t L _ _ (fun j hj he => by
        have hji : j = i := hv he
        exact hi' (hji ▸ hj)), Function.update_self]

private theorem panel_fork {h a : ℕ} (c : ShortPanel h a) (q : Level) :
    q ∈ (jointTree (c.v,c.p)).forkNodes ↔ (∃ i, c.v i = q) ∨ q = c.p := by
  unfold jointTree
  rw [comb_forks, jointPast_levels, List.mem_ofFn]

private theorem panel_clocks {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (∀ i, c.clock t σ (c.v i) = t.1 i) ∧ c.clock t σ c.p = t.2 ∧
      c.clock t σ 0 = 0 ∧ c.clock t σ 1 = 1 := by
  have hv : Function.Injective c.v := List.nodup_ofFn.mp
    ((List.nodup_append.mp (c.ordered.imp (fun h => ne_of_lt h))).1)
  have hlt (i : Fin h) : c.v i < c.p :=
    (List.pairwise_append.mp c.ordered).2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (by simp)
  have hvi (i : Fin h) : c.v i ∈ Ioo (0 : Level) 1 :=
    c.interior _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hp : c.p ∈ Ioo (0 : Level) 1 := c.interior _ (by simp)
  have h01 : (0 : Level) ≠ 1 := by
    intro e
    have he := congrArg (fun p : Level => (p : ℝ)) e
    norm_num at he
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · simp only [ShortPanel.clock, Function.update_of_ne (hvi i).2.ne,
      Function.update_of_ne (hvi i).1.ne', Function.update_of_ne (hlt i).ne]
    exact fold_clock_read c.v t hv _ _ _ (by simp)
  · simp only [ShortPanel.clock, Function.update_of_ne hp.2.ne,
      Function.update_of_ne hp.1.ne', Function.update_self]
  · simp only [ShortPanel.clock, Function.update_of_ne h01, Function.update_self]
  · simp only [ShortPanel.clock, Function.update_self]

private theorem panel_base_retime {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (jointTree (c.v,c.p)).retimeClocks (c.clock t σ) = jointTree t := by
  obtain ⟨hv,hp,_,_⟩ := panel_clocks c t σ
  unfold jointTree
  rw [retime_comb, hp]
  congr 1
  rw [jointPast, List.map_ofFn, jointPast]
  congr 1
  funext i
  simp [hv i]

mutual
  private theorem weak_step {X : Type} (γ : Times) (x : X) (u q : Level) (T : CompactTree X)
      {e : Step (CompactTree X)} (he : e ∈ steps x u q T)
      (hT : Deletion.Ordered (γ q) (T.retimeClocks γ)) (hE : e.draw.Allows γ) :
      Deletion.Ordered (γ q) (e.result.retimeClocks γ) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · trivial
      · have hu : γ q < γ u := hE.1
        exact ⟨hu.le, trivial, trivial, trivial⟩
    | fork p P =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨e, he, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, weak_forest γ x u p P he hT.2 hE⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · have hu : γ q < γ u ∧ γ u < γ p := hE
        exact ⟨hu.1.le, ⟨hu.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem weak_forest {X : Type} (γ : Times) (x : X) (u q : Level) (P : CompactForest X)
      {e : Step (CompactForest X)} (he : e ∈ forestSteps x u q P)
      (hP : Deletion.OrderedForest (γ q) (P.retimeClocks γ)) (hE : e.draw.Allows γ) :
      Deletion.OrderedForest (γ q) (e.result.retimeClocks γ) := by
    cases P with
    | nil => simp [forestSteps] at he
    | cons T P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at he
      rcases he with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨weak_step γ x u q T he hP.1 hE, hP.2⟩
      · exact ⟨hP.1, weak_forest γ x u q P he hP.2 hE⟩
  termination_by structural P
end

private theorem weak_route {X : Type} (γ : Times) {q : Level} {L : List (X × Level)}
    {T : CompactTree X} {R : Route X} (hR : R ∈ routes q L T)
    (hT : Deletion.Ordered (γ q) (T.retimeClocks γ)) (hA : R.allowed γ) :
    Deletion.Ordered (γ q) (R.tree.retimeClocks γ) := by
  induction L generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hR
    subst R
    exact hT
  | cons z L ih =>
    obtain ⟨x,v⟩ := z
    rw [routes] at hR
    obtain ⟨e,he,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hR
    exact ih (R := S) hS (weak_step γ x v q T he hT (hA _ List.mem_cons_self))
      (fun d hd => hA d (List.mem_cons_of_mem _ hd))

private theorem panel_forward {D : Trial} {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) {t : JointTimes h} (ht : t ∈ jointDomain D h (· ≤ ·)) {σ : Times}
    (hL : c.legal R t σ) : Deletion.Ordered 0 (c.tree R t σ) := by
  have hb : Deletion.Ordered (c.clock t σ 0)
      ((jointTree (c.v,c.p)).retimeClocks (c.clock t σ)) := by
    rw [(panel_clocks c t σ).2.2.1, panel_base_retime]
    exact joint_ordered_weak ht
  have h := weak_route (c.clock t σ) hR hb hL
  rwa [(panel_clocks c t σ).2.2.1] at h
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

private theorem panel_clock_measurable {Z : Type} [MeasurableSpace Z] {h a : ℕ}
    (c : ShortPanel h a) {t : Z → JointTimes h} (ht : Measurable t) :
    Measurable (fun z : Z × Times => c.clock (t z.1) z.2) := by
  have hf (L : List (Fin h)) (γ : Z × Times → Times) (hγ : Measurable γ) :
      Measurable (fun z : Z × Times => L.foldl
        (fun τ i => Function.update τ (c.v i) ((t z.1).1 i)) (γ z)) := by
    induction L generalizing γ with
    | nil => exact hγ
    | cons i L ih =>
      exact ih _ ((measurable_update' (a := c.v i)).comp (hγ.prodMk
        ((measurable_pi_apply i).comp (ht.fst.comp measurable_fst))))
  unfold ShortPanel.clock
  exact (measurable_update' (a := 1)).comp
    (((measurable_update' (a := 0)).comp
      (((measurable_update' (a := c.p)).comp
        ((hf _ Prod.snd measurable_snd).prodMk (ht.snd.comp measurable_fst))).prodMk
        measurable_const)).prodMk measurable_const)

private theorem measurable_allowed {X : Type} (R : Route X) :
    MeasurableSet {γ : Times | R.allowed γ} := by
  have hd (d : Draw) : MeasurableSet {γ : Times | d.Allows γ} := by
    cases d with
    | stay => exact MeasurableSet.univ
    | join => exact MeasurableSet.univ
    | birth u a b =>
      exact (Draw.measurableDomain a b).preimage (measurable_id.prodMk (measurable_pi_apply u))
  have he : {γ : Times | R.allowed γ} = ⋂ d ∈ R.draws.toFinset, {γ : Times | d.Allows γ} := by
    ext γ
    simp [Route.allowed]
  rw [he]
  exact Finset.measurableSet_biInter _ (fun d _ => hd d)

private theorem slots_const_mul (ν : Measure ClockLevel) (L : List ClockLevel) (c : ℝ)
    (F : Times → ℝ) (σ : Times) :
    integrateSlots ν (fun τ => c * F τ) L σ = c * integrateSlots ν F L σ :=
  integrateSlots_factor ν L (fun _ => c) F (fun _ _ _ _ => rfl) σ

private theorem pay_two (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hm : ν.real univ ≤ 1)
    (l : List ClockLevel) (hl : l.Nodup) {p q : ClockLevel} (hp : p ∈ l) (hq : q ∈ l)
    (hpq : p ≠ q) (g f : ClockLevel → ℝ) (hg : ∀ r, 0 ≤ g r) (hf : ∀ r, 0 ≤ f r)
    (hgi : Integrable g ν) (hfi : Integrable f ν) (σ : Times) :
    integrateSlots ν (fun τ => g (τ p) * f (τ q)) l σ ≤ (∫ r, g r ∂ν) * ∫ r, f r ∂ν := by
  induction l generalizing σ with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons u l ih =>
    obtain ⟨hu, hl'⟩ := List.nodup_cons.mp hl
    have hG : 0 ≤ ∫ r, g r ∂ν := integral_nonneg hg
    have hF : 0 ≤ ∫ r, f r ∂ν := integral_nonneg hf
    have hnn (τ : Times) : 0 ≤ g (τ p) * f (τ q) := mul_nonneg (hg _) (hf _)
    by_cases hpl : p ∈ l
    · by_cases hql : q ∈ l
      · apply (integral_mono_of_nonneg (.of_forall fun r =>
          integrateSlots_nonneg ν l _ hnn (Function.update σ u r))
          (integrable_const ((∫ r, g r ∂ν) * ∫ r, f r ∂ν))
          (.of_forall fun r => ih hl' hpl hql (Function.update σ u r))).trans
        rw [integral_const, smul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hm (mul_nonneg hG hF)).trans_eq (one_mul _)
      · have hqu : q = u := (List.mem_cons.mp hq).resolve_right hql
        subst hqu
        have he (r : ClockLevel) : integrateSlots ν (fun τ => g (τ p) * f (τ q)) l
            (Function.update σ q r) = f r * integrateSlots ν (fun τ => g (τ p)) l
            (Function.update σ q r) := by
          have e : (fun τ : Times => g (τ p) * f (τ q)) = fun τ => f (τ q) * g (τ p) := by
            funext τ; ring
          rw [e, integrateSlots_factor ν l (fun τ => f (τ q)) (fun τ => g (τ p))
            (fun v hv τ r' => by
              rw [Function.update_of_ne (fun h : q = v => hql (h ▸ hv))]),
            Function.update_self]
        simp only [integrateSlots]
        simp_rw [he]
        refine (integral_mono_of_nonneg (.of_forall fun r => mul_nonneg (hf r)
          (integrateSlots_nonneg ν l _ (fun τ => hg _) _)) (hfi.mul_const (∫ r, g r ∂ν))
          (.of_forall fun r => mul_le_mul_of_nonneg_left
            (integrateSlots_pay_slot ν hm l hl' p hpl g hg hgi _) (hf r))).trans_eq ?_
        rw [integral_mul_const, mul_comm]
    · have hpu : p = u := (List.mem_cons.mp hp).resolve_right hpl
      subst hpu
      have hql : q ∈ l := (List.mem_cons.mp hq).resolve_left (Ne.symm hpq)
      have he (r : ClockLevel) : integrateSlots ν (fun τ => g (τ p) * f (τ q)) l
          (Function.update σ p r) = g r * integrateSlots ν (fun τ => f (τ q)) l
          (Function.update σ p r) := by
        rw [integrateSlots_factor ν l (fun τ => g (τ p)) (fun τ => f (τ q))
          (fun v hv τ r' => by
            rw [Function.update_of_ne (fun h : p = v => hpl (h ▸ hv))]),
          Function.update_self]
      simp only [integrateSlots]
      simp_rw [he]
      refine (integral_mono_of_nonneg (.of_forall fun r => mul_nonneg (hg r)
        (integrateSlots_nonneg ν l _ (fun τ => hf _) _)) (hgi.mul_const (∫ r, f r ∂ν))
        (.of_forall fun r => mul_le_mul_of_nonneg_left
          (integrateSlots_pay_slot ν hm l hl' q hql f hf hfi _) (hg r))).trans_eq ?_
      rw [integral_mul_const]

private theorem slot_bound (ν : Measure ClockLevel) [IsFiniteMeasure ν] (L : List ClockLevel)
    {l : ℕ} (F V : Times → ℝ) (H : Fin l → Times → ℝ) {c₀ c : ℝ}
    (hF : ∀ σ, 0 ≤ F σ) (hV : Regular V) (hH : ∀ i, Regular (H i))
    (hle : ∀ σ, F σ ≤ c₀ * V σ + c * ∑ i, H i σ) (σ : Times) :
    integrateSlots ν F L σ ≤
      c₀ * integrateSlots ν V L σ + c * ∑ i, integrateSlots ν (H i) L σ := by
  have hS : Regular (fun σ => ∑ i, H i σ) :=
    regular_finsetSum Finset.univ H (fun i _ => hH i)
  have hG : Regular (fun σ => c₀ * V σ + c * ∑ i, H i σ) :=
    (regular_mul (regular_const c₀) hV).add (regular_mul (regular_const c) hS)
  refine (integrateSlots_mono ν L F _ hF hG hle σ).trans_eq ?_
  rw [integrateSlots_add ν L _ _ (regular_mul (regular_const c₀) hV)
    (regular_mul (regular_const c) hS), slots_const_mul, slots_const_mul,
    integrateSlots_finsetSum ν L Finset.univ H (fun i _ => hH i)]

private theorem named_comb {D : Trial} {O : Type} (ht : 0 < D.ρ) (T : CompactTree (Name O))
    {l : ℕ} (f g : (Name O → Configuration D.N) → ℝ) (Q : Fin l → (Name O → Configuration D.N) → ℝ)
    (c₀ c : ℝ) (h : ∀ y, f y ≤ c₀ * g y + c * ∑ i, Q i y) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s f ≤
      c₀ * T.namedEval (trialCompleted D ht) D.profile.val D.s g +
        c * ∑ i, T.namedEval (trialCompleted D ht) D.profile.val D.s (Q i) := by
  let t := (shapeOf T).1
  let μ := spinLaw (trialCompleted D ht) D.profile.val D.s t (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ : IsProbabilityMeasure μ := spinLaw_probability _ _ _ _ _
  change (∫ y, f (readName t y) ∂μ) ≤ c₀ * (∫ y, g (readName t y) ∂μ) +
    c * ∑ i, ∫ y, Q i (readName t y) ∂μ
  rw [← integral_const_mul, ← integral_finsetSum _ (fun i _ => Integrable.of_finite),
    ← integral_const_mul, ← integral_add Integrable.of_finite Integrable.of_finite]
  exact integral_mono Integrable.of_finite Integrable.of_finite (fun y => h _)

private theorem named_nonneg {D : Trial} {O : Type} (ht : 0 < D.ρ) (T : CompactTree (Name O))
    (f : (Name O → Configuration D.N) → ℝ) (h : ∀ y, 0 ≤ f y) :
    0 ≤ T.namedEval (trialCompleted D ht) D.profile.val D.s f :=
  integral_nonneg fun _ => h _

private theorem named_abs_le {D : Trial} {O : Type} (ht : 0 < D.ρ) (T : CompactTree (Name O))
    (f : (Name O → Configuration D.N) → ℝ) {C : ℝ} (h : ∀ y, |f y| ≤ C) :
    |T.namedEval (trialCompleted D ht) D.profile.val D.s f| ≤ C := by
  let t := (shapeOf T).1
  let μ := spinLaw (trialCompleted D ht) D.profile.val D.s t (shapeOf T).2
  let _ : IsProbabilityMeasure μ := spinLaw_probability _ _ _ _ _
  change |∫ y, f (readName t y) ∂μ| ≤ C
  have hb := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f (readName t y))
    (.of_forall fun y => by simpa only [Real.norm_eq_abs] using h _)
  rw [probReal_univ, mul_one] at hb
  simpa only [Real.norm_eq_abs] using hb

private theorem clock_free {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs)
    {q : Level} (hq : q ∈ R.freeSlots) (t : JointTimes h) (σ : Times) :
    c.clock t σ q = σ q := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hq)
  have hU := c.valid.fresh.2 z hz
  have h1 : z.2 ≠ 1 := c.valid.slots_top z hz
  have hf : z.2 ∉ (jointTree (c.v,c.p)).forkNodes := hU.2
  rw [panel_fork] at hf
  push Not at hf
  simp only [ShortPanel.clock, Function.update_of_ne h1, Function.update_of_ne hU.1,
    Function.update_of_ne hf.2]
  exact fold_clock_fixed c.v t _ σ z.2 (fun i _ => hf.1 i)

private theorem vf_eq (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    replicaMoment D q 1 2 = replicaVariance D q := by
  unfold replicaMoment
  rw [← replica_centered_second D hρ q]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [div_one, sq_abs]
  rfl

private theorem vf_measurable (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (fun q => replicaMoment D q 1 2) := by
  have e : (fun q => replicaMoment D q 1 2) =
      fun q => ∫ z, centeredOverlap D q z^2 ∂replicaLaw D q := by
    funext q
    unfold replicaMoment
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [div_one, sq_abs]
    rfl
  rw [e]
  exact centered_replicaMoment_measurable D hρ 2

private theorem centered_abs_le_two (D : Trial) (a b : Configuration D.N) (q : Level) :
    |overlap D.N a b - expectedSelfOverlap D q| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (abs_vectorOverlap_le_one D.positiveSize a b)
    ((abs_of_nonneg (mean01 D _).1).trans_le (mean01 D _).2)).trans_eq (by norm_num))

private theorem vf_le (D : Trial) (q : Level) : replicaMoment D q 1 2 ≤ 4 := by
  let _ : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  unfold replicaMoment
  have hb := norm_integral_le_of_norm_le_const (μ := replicaLaw D q)
    (f := fun z => |(overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q) / 1|^2) (C := 4)
    (.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_pow, abs_abs, div_one]
      have h := centered_abs_le_two D z.2.1 z.2.2 q
      nlinarith [abs_nonneg (overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q)])
  rw [probReal_univ, mul_one] at hb
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb)

private theorem panel_fluct_sq {D : Trial} {h a : ℕ} (ht : 0 < D.ρ) (c : ShortPanel h a)
    {R : ShortRoute h} (hR : R ∈ c.rs) {j : ℕ} (hj : c.charged R j) {t : JointTimes h}
    (htd : t ∈ jointDomain D h (· ≤ ·)) {σ : Times} (hL : c.legal R t σ) :
    (c.tree R t σ).namedEval (trialCompleted D ht) D.profile.val D.s
      (fun y => (markedFluctuation D j (c.tree R t σ) y)^2) ≤
      replicaMoment D (σ (R.tree.sharedLevel (mark j false) (mark j true))) 1 2 := by
  let T := c.tree R t σ
  have hl : T.labels = (active (O := JointName h) (Finset.range a)).val :=
    (retime_labels _ _).trans (c.valid.route_labels hR)
  have hm (b : Bool) : mark j b ∈ T.labels := by
    rw [hl]
    exact (active_mark _ _ _).mpr hj.1
  by_cases hs : T.shareLeaf (mark j false) (mark j true)
  · have e : (fun y => (markedFluctuation D j T y)^2) = fun _ => (0:ℝ) := by
      funext y
      simp [markedFluctuation, hs]
    change T.namedEval _ _ _ (fun y => (markedFluctuation D j T y)^2) ≤ _
    rw [e]
    exact (le_of_eq (by simp [CompactTree.namedEval])).trans
      (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)
  have ho : T.forward 0 := Sites.forward 0 _ (panel_forward c hR htd hL)
  have hq : T.sharedLevel (mark j false) (mark j true) =
      σ (R.tree.sharedLevel (mark j false) (mark j true)) := by
    rw [show T.sharedLevel (mark j false) (mark j true) =
      c.clock t σ (R.tree.sharedLevel (mark j false) (mark j true)) from
      retime_sharedLevel _ (panel_clocks c t σ).2.2.2 _ _ _]
    exact clock_free c hR hj.2 t σ
  have he := named_pair_forward ht T ho (hl.symm ▸ (active _).nodup) (mark_distinct j)
    (hm false) (hm true) hs (fun y => (overlap D.N y.1 y.2 -
      expectedSelfOverlap D (T.sharedLevel (mark j false) (mark j true)))^2)
  rw [← hq]
  refine le_of_eq ?_
  simpa only [T, markedFluctuation, ite_eq_right hs, atPair, replicaMoment, div_one,
    sq_abs] using he

private def sq_test {D : Trial} {O : Type} (P : (Name O → Configuration D.N) → ℝ)
    (j : ℕ) (T : CompactTree (Name O)) (y : Name O → Configuration D.N) : ℝ :=
  P y * (markedFluctuation D j T y)^2

private def sq_endpoint {D : Trial} {O : Type} (P : (Name O → Configuration D.N) → ℝ)
    (j : ℕ) : EndpointObservable D.N (Name O) :=
  fun t q y => sq_test P j (CompactShape.realize t q) (readName t y)

private theorem sq_endpoint_measurable {D : Trial} {Z O : Type} [MeasurableSpace Z]
    (ht : 0 < D.ρ) (P : Z → (Name O → Configuration D.N) → ℝ)
    (hP : ∀ y, Measurable (fun z => P z y)) (j : ℕ) :
    TreeTestMeasurable (fun z => endpointValue (trialCompleted D ht) D.profile.val D.s id
      (sq_endpoint (P z) j)) := by
  apply endpointValue_family_measurable
  intro t y
  let _ := clockBorel t
  let _ := clockSecondCountable t
  have hmean : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hmark : Measurable (fun z : Z × clocks t =>
      markedFluctuation D j (CompactShape.realize t z.2) (readName t y)) := by
    simp only [markedFluctuation, shareLeaf_realize]
    split
    · exact measurable_const
    · exact measurable_const.sub
        ((hmean.comp (continuous_sharedLevel _ _ t)).measurable.comp measurable_snd)
  exact ((hP _).comp measurable_fst).mul (hmark.pow_const 2)

private theorem sq_endpoint_eq {D : Trial} {O : Type} (ht : 0 < D.ρ)
    (P : (Name O → Configuration D.N) → ℝ) (j : ℕ) (T : CompactTree (Name O))
    (ho : T.forward 0) :
    endpointValue (trialCompleted D ht) D.profile.val D.s id (sq_endpoint P j) T =
      T.namedEval (trialCompleted D ht) D.profile.val D.s (sq_test P j T) := by
  unfold endpointValue CompactTree.namedEval
  dsimp only
  rw [CompactShape.clip_eq _ _ _ ho, mapClocks_id]
  simp only [sq_endpoint, realize_shapeOf]

private def sq_value {D : Trial} {h a : ℕ} (ht : 0 < D.ρ) (c : ShortPanel h a)
    (R : ShortRoute h) (t : JointTimes h) (P : (Name (JointName h) → Configuration D.N) → ℝ)
    (j : ℕ) (σ : Times) : ℝ :=
  if c.legal R t σ then (c.tree R t σ).namedEval (trialCompleted D ht) D.profile.val D.s
    (sq_test P j (c.tree R t σ)) else 0

private theorem sq_family_measurable {Z : Type} [MeasurableSpace Z] {D : Trial} (ht : 0 < D.ρ)
    {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs) {t : Z → JointTimes h}
    (htm : Measurable t) (P : Z → (Name (JointName h) → Configuration D.N) → ℝ)
    (hP : ∀ y, Measurable (fun z => P z y)) (j : ℕ) :
    ∃ J : Z × Times → ℝ, Measurable J ∧ ∀ z, t z ∈ jointDomain D h (· ≤ ·) → ∀ σ,
      J (z,σ) = sq_value ht c R (t z) (P z) j σ := by
  let γ (z : Z × Times) := c.clock (t z.1) z.2
  have hγ : Measurable γ := panel_clock_measurable c htm
  let F (z : Z) := endpointValue (trialCompleted D ht) D.profile.val D.s id (sq_endpoint (P z) j)
  refine ⟨fun z => if c.legal R (t z.1) z.2 then F z.1 (R.tree.retimeClocks (γ z)) else 0,
    ?_, ?_⟩
  · exact Measurable.ite ((measurable_allowed R).preimage hγ)
      ((times_family_eval F (sq_endpoint_measurable ht P hP j) R.tree).comp
        (measurable_fst.prodMk hγ)) measurable_const
  · intro z hz σ
    unfold sq_value
    by_cases hL : c.legal R (t z) σ
    · have ho := Sites.forward 0 _ (panel_forward c hR hz hL)
      simp only [hL, ite_true, F, γ]
      exact sq_endpoint_eq ht (P z) j _ ho
    · simp only [hL, ite_false]

private theorem sq_value_nonneg {D : Trial} {h a : ℕ} (ht : 0 < D.ρ) (c : ShortPanel h a)
    (R : ShortRoute h) (t : JointTimes h) (P : (Name (JointName h) → Configuration D.N) → ℝ)
    (hP : ∀ y, 0 ≤ P y) (j : ℕ) (σ : Times) : 0 ≤ sq_value ht c R t P j σ := by
  unfold sq_value
  split
  · exact named_nonneg ht _ _ (fun y => mul_nonneg (hP y) (sq_nonneg _))
  · exact le_rfl

private theorem sq_value_abs_le {D : Trial} {h a : ℕ} (ht : 0 < D.ρ) (c : ShortPanel h a)
    (R : ShortRoute h) (t : JointTimes h) (P : (Name (JointName h) → Configuration D.N) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hP : ∀ y, |P y| ≤ B) (j : ℕ) (σ : Times) :
    |sq_value ht c R t P j σ| ≤ B * 4 := by
  unfold sq_value
  split
  · refine named_abs_le ht _ _ (fun y => ?_)
    rw [sq_test, abs_mul, abs_pow]
    have h2 := markedFluctuation_abs_le_two D (c.tree R t σ) j y
    exact mul_le_mul (hP y) (by nlinarith [abs_nonneg (markedFluctuation D j (c.tree R t σ) y)])
      (by positivity) hB
  · rw [abs_zero]
    positivity

private theorem sq_value_regular {Z : Type} [MeasurableSpace Z] {D : Trial} (ht : 0 < D.ρ)
    {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs) {t : Z → JointTimes h}
    (htm : Measurable t) (P : Z → (Name (JointName h) → Configuration D.N) → ℝ)
    (hP : ∀ y, Measurable (fun z => P z y)) (j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hPB : ∀ z y, |P z y| ≤ B) (z : Z) (hz : t z ∈ jointDomain D h (· ≤ ·)) :
    Regular (sq_value ht c R (t z) (P z) j) := by
  obtain ⟨J, hJ, he⟩ := sq_family_measurable ht c hR htm P hP j
  have hm : Measurable (fun σ => J (z,σ)) := hJ.comp (measurable_const.prodMk measurable_id)
  refine ⟨?_, B * 4, by positivity, fun σ => ?_⟩
  · have e : sq_value ht c R (t z) (P z) j = fun σ => J (z,σ) := funext fun σ => (he z hz σ).symm
    rw [e]
    exact hm
  · rw [Real.norm_eq_abs]
    exact sq_value_abs_le ht c R (t z) (P z) hB (hPB z) j σ

private theorem prod_le_sum_pow {l : ℕ} (hl : 0 < l) (y : Fin l → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∏ i, y i ≤ ∑ i, y i ^ l := by
  have hne : (Finset.univ : Finset (Fin l)).Nonempty := ⟨⟨0, hl⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ y hne
  calc ∏ i, y i ≤ ∏ _i : Fin l, y i₀ := by
        gcongr with i hi
        all_goals first
          | exact hmax _ (Finset.mem_univ _)
          | exact hy _
          | (intro i _; exact hy i)
    _ = y i₀ ^ l := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ i, y i ^ l :=
        Finset.single_le_sum (f := fun i => y i ^ l) (fun i _ => pow_nonneg (hy i) l)
          (Finset.mem_univ i₀)

private theorem one_add_pow_le {s : ℝ} (hs : 0 ≤ s) {l e : ℕ} (hle : l ≤ e) :
    (1+s)^l ≤ 2^l * (1 + s^e) := by
  rcases le_total s 1 with h | h
  · calc (1+s)^l ≤ 2^l := pow_le_pow_left₀ (by linarith) (by linarith) l
      _ ≤ 2^l*(1+s^e) := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hs e])
  · calc (1+s)^l ≤ (2*s)^l := pow_le_pow_left₀ (by linarith) (by linarith) l
      _ = 2^l * s^l := mul_pow _ _ _
      _ ≤ 2^l * (1+s^e) := mul_le_mul_of_nonneg_left
          (by linarith [pow_le_pow_right₀ h hle]) (by positivity)

private theorem prod_bound {l : ℕ} (hl : 0 < l) (X : Fin l → ℝ) {W : ℝ} (hW : 0 < W) :
    ∏ i, (1 + |X i|/W) ≤ 2^l * ((l:ℝ) + ∑ i, |X i / W|^(2*l)) := by
  have hs (i : Fin l) : |X i|/W = |X i / W| := by rw [abs_div, abs_of_pos hW]
  refine (prod_le_sum_pow hl _ (fun i => by positivity)).trans ?_
  calc ∑ i, (1 + |X i|/W)^l ≤ ∑ i, 2^l * (1 + |X i / W|^(2*l)) :=
        Finset.sum_le_sum fun i _ => by
          rw [hs]
          exact one_add_pow_le (abs_nonneg _) (by omega)
    _ = 2^l * ((l:ℝ) + ∑ i, |X i / W|^(2*l)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp

private theorem abs_le_star {X ε : ℝ} (hε : 0 < ε) : |X| ≤ ε + X^2/ε := by
  have h : |X| * ε ≤ ε^2 + X^2 := by
    nlinarith [sq_nonneg (|X| - ε), sq_abs X, abs_nonneg X]
  have e : ε + X^2/ε = (ε^2 + X^2)/ε := by field_simp
  rw [e, le_div_iff₀ hε]
  exact h

private theorem sqrt_le_star {V ε : ℝ} (hε : 0 < ε) (hV : 0 ≤ V) : Real.sqrt V ≤ ε + V/ε := by
  have h := abs_le_star (X := Real.sqrt V) hε
  rwa [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hV] at h

private theorem nat_le_two_pow (a : ℕ) : (a:ℝ) ≤ 2^a := by
  exact_mod_cast (Nat.lt_two_pow_self).le

private theorem num_pos (a k m l : ℕ) (hl : l ≤ m+2) (hk : 4*a+8 ≤ k) :
    (2:ℝ)^(a*(m+1)^2) * 2^l * l * (2*a + 2^(a*(m+1)^2)) ≤ 2^(k*(m+1)^2) := by
  set n := (m+1)^2 with hn
  have hn1 : 1 ≤ n := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hln : l ≤ 2*n := by
    have : m+1 ≤ n := by rw [hn, sq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
    omega
  have h1 : (l:ℝ) ≤ 2^(2*n) := (nat_le_two_pow l).trans (pow_le_pow_right₀ one_le_two hln)
  have h2 : (2:ℝ)^l ≤ 2^(2*n) := pow_le_pow_right₀ one_le_two hln
  have h3 : (2*a:ℝ) + 2^(a*n) ≤ 2^(a+2+a*n) := by
    have ha : (2*a:ℝ) ≤ 2^(a+1) := by
      rw [pow_succ]; nlinarith [nat_le_two_pow a]
    have hx : (1:ℝ) ≤ 2^(a+1) := one_le_pow₀ one_le_two
    have hy : (1:ℝ) ≤ 2^(a*n) := one_le_pow₀ one_le_two
    rw [show a+2+a*n = 1 + (a+1) + a*n by ring, pow_add, pow_add]
    nlinarith
  have hexp : a*n + 2*n + 2*n + (a+2+a*n) ≤ k*n := by nlinarith
  calc (2:ℝ)^(a*n) * 2^l * l * (2*a + 2^(a*n))
      ≤ 2^(a*n) * 2^(2*n) * 2^(2*n) * 2^(a+2+a*n) := by
        gcongr
    _ = 2^(a*n + 2*n + 2*n + (a+2+a*n)) := by simp only [← pow_add]
    _ ≤ 2^(k*n) := pow_le_pow_right₀ one_le_two hexp

private theorem num_zero (a k l : ℕ) (hl : l ≤ 2) (hk : 4*a+8 ≤ k) :
    (2:ℝ)^a * (4*a + 2*l*a^2 + l*2^a) ≤ 2^k := by
  have ha := nat_le_two_pow a
  have hl' : (l:ℝ) ≤ 2 := by exact_mod_cast hl
  have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hp : (1:ℝ) ≤ 2^a := one_le_pow₀ one_le_two
  have hb : (4*a + 2*l*a^2 + l*2^a : ℝ) ≤ 16 * (2^a)^2 := by
    have : (a:ℝ)^2 ≤ (2^a)^2 := pow_le_pow_left₀ ha0 ha 2
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  calc (2:ℝ)^a * (4*a + 2*l*a^2 + l*2^a) ≤ 2^a * (16 * (2^a)^2) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2^(3*a+4) := by ring
    _ ≤ 2^k := pow_le_pow_right₀ one_le_two (by omega)

private theorem weight_regular {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (w : Word) (o : Option Level) (z : Z) :
    Regular (u.Weight w o z) := by
  cases o with
  | none => exact regular_const _
  | some t =>
    refine ⟨?_, |(u.δ w.length z)⁻¹|, abs_nonneg _, fun σ => ?_⟩
    · change Measurable (fun σ : Times => if σ t ∈ u.window w z then (u.δ w.length z)⁻¹ else 0)
      exact Measurable.ite (measurableSet_Icc.preimage (measurable_pi_apply t))
        measurable_const measurable_const
    · change ‖(if σ t ∈ u.window w z then (u.δ w.length z)⁻¹ else 0)‖ ≤ _
      split
      · rw [Real.norm_eq_abs]
      · simp

private theorem weight_nonneg {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (w : Word) (o : Option Level) (z : Z)
    (hδ : 0 < u.δ w.length z) (hd : 0 ≤ x.density) (σ : Times) : 0 ≤ u.Weight w o z σ := by
  cases o with
  | none => exact hd
  | some t =>
    change 0 ≤ (if σ t ∈ u.window w z then (u.δ w.length z)⁻¹ else 0)
    split
    · exact (inv_pos.mpr hδ).le
    · exact le_rfl

private theorem weight_joint {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (w : Word) (o : Option Level)
    (hp : ∀ b, Measurable (u.p w.length b))
    (hδ : AEStronglyMeasurable (fun z => (u.δ w.length z)⁻¹) u.χ) :
    ∃ V : Z × Times → ℝ, Measurable V ∧ ∀ᵐ z ∂u.χ, ∀ σ, V (z,σ) = u.Weight w o z σ := by
  cases o with
  | none => exact ⟨fun _ => x.density, measurable_const, ae_of_all _ fun _ _ => rfl⟩
  | some t =>
    refine ⟨fun y => if y.2 t ∈ Icc (u.p w.length false y.1) (u.p w.length true y.1)
      then hδ.mk _ y.1 else 0, ?_, ?_⟩
    · refine Measurable.ite ?_ (hδ.measurable_mk.comp measurable_fst) measurable_const
      exact (measurableSet_le (α := Level) ((hp false).comp measurable_fst)
        ((measurable_pi_apply t).comp measurable_snd)).inter
        (measurableSet_le (α := Level) ((measurable_pi_apply t).comp measurable_snd)
          ((hp true).comp measurable_fst))
    · filter_upwards [hδ.ae_eq_mk] with z hz σ
      change _ = (if σ t ∈ u.window w z then (u.δ w.length z)⁻¹ else 0)
      simp only [hz]

private theorem weight_pay {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (w : Word) (o : Option Level)
    (L : List Level) (hL : L.Nodup) {q : Level} (hq : q ∈ L) (hoL : ∀ t ∈ o, t ∈ L)
    (hqo : q ∉ o) (f : Level → ℝ) (hf : ∀ r, 0 ≤ f r) (hfi : Integrable f (freeMeasure x.D))
    (hd : 0 ≤ x.density) (z : Z) (hδ : 0 < u.δ w.length z)
    (hwin : (freeMeasure x.D).real (u.window w z) / u.δ w.length z ≤ 2*x.density) :
    integrateSlots (freeMeasure x.D) (fun σ => u.Weight w o z σ * f (σ q)) L id ≤
      2*x.density*∫ r, f r ∂freeMeasure x.D := by
  let _ := freeMeasure_finite_reserve x.D
  have hm : (freeMeasure x.D).real univ ≤ 1 := Moving.subprob le_rfl
  have hF : 0 ≤ ∫ r, f r ∂freeMeasure x.D := integral_nonneg hf
  cases o with
  | none =>
    change integrateSlots (freeMeasure x.D) (fun σ => x.density * f (σ q)) L id ≤ _
    rw [slots_const_mul]
    calc x.density * integrateSlots (freeMeasure x.D) (fun σ => f (σ q)) L id
        ≤ x.density * ∫ r, f r ∂freeMeasure x.D :=
          mul_le_mul_of_nonneg_left (integrateSlots_pay_slot _ hm L hL q hq f hf hfi _) hd
      _ ≤ 2*x.density*∫ r, f r ∂freeMeasure x.D := by nlinarith
  | some t =>
    have ht : t ∈ L := hoL t rfl
    have htq : t ≠ q := fun e => hqo (e ▸ rfl)
    let g := (u.window w z).indicator (fun _ => (u.δ w.length z)⁻¹)
    have hg : ∀ r, u.splitMass w r z = g r := fun r => by
      simp only [ShortRun.splitMass, g, Set.indicator]
      split_ifs <;> rfl
    have hg0 : ∀ r, 0 ≤ g r := fun r => by
      rw [← hg]
      unfold ShortRun.splitMass
      split
      · exact (inv_pos.mpr hδ).le
      · exact le_rfl
    have hgi : Integrable g (freeMeasure x.D) := (integrable_const _).indicator measurableSet_Icc
    have hint : ∫ r, g r ∂freeMeasure x.D ≤ 2*x.density := by
      rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, ← div_eq_mul_inv]
      exact hwin
    have e : (fun σ : Times => u.Weight w (some t) z σ * f (σ q)) =
        fun σ => g (σ t) * f (σ q) := funext fun σ => by
      change u.splitMass w (σ t) z * _ = _
      rw [hg]
    rw [e]
    exact (pay_two _ hm L hL ht hq htq g f hg0 hf hgi hfi id).trans
      (mul_le_mul_of_nonneg_right hint hF)

private theorem point_bound {D : Trial} {h a : ℕ} (ht : 0 < D.ρ) (c : ShortPanel h a)
    {R : ShortRoute h} (hR : R ∈ c.rs) {j : ℕ} (hj : c.charged R j) {t : JointTimes h}
    (htd : t ∈ jointDomain D h (· ≤ ·)) (P : (Name (JointName h) → Configuration D.N) → ℝ)
    {l : ℕ} (Q : Fin l → (Name (JointName h) → Configuration D.N) → ℝ) {c₀ c' : ℝ}
    (hc₀ : 0 ≤ c₀) (hP : ∀ y, P y ≤ c₀ + c' * ∑ i, Q i y) (σ : Times) :
    sq_value ht c R t P j σ ≤
      c₀ * replicaMoment D (σ (R.tree.sharedLevel (mark j false) (mark j true))) 1 2 +
      c' * ∑ i, sq_value ht c R t (Q i) j σ := by
  unfold sq_value
  by_cases hL : c.legal R t σ
  · simp only [hL, ite_true]
    refine (named_comb ht _ _ (fun y => (markedFluctuation D j (c.tree R t σ) y)^2)
      (fun i => sq_test (Q i) j (c.tree R t σ)) c₀ c' (fun y => ?_)).trans ?_
    · unfold sq_test
      calc P y * markedFluctuation D j (c.tree R t σ) y ^ 2
          ≤ (c₀ + c' * ∑ i, Q i y) * markedFluctuation D j (c.tree R t σ) y ^ 2 :=
            mul_le_mul_of_nonneg_right (hP y) (sq_nonneg _)
        _ = c₀ * markedFluctuation D j (c.tree R t σ) y ^ 2 +
            c' * ∑ i, Q i y * markedFluctuation D j (c.tree R t σ) y ^ 2 := by
            rw [add_mul, mul_assoc, Finset.sum_mul]
    · exact add_le_add_left (mul_le_mul_of_nonneg_left (panel_fluct_sq ht c hR hj htd hL) hc₀) _
  · simp only [hL, ite_false, Finset.sum_const_zero, mul_zero, add_zero]
    exact mul_nonneg hc₀ (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)

private theorem z_bound {D : Trial} {h a : ℕ} (ht : 0 < D.ρ) (c : ShortPanel h a)
    {R : ShortRoute h} (hR : R ∈ c.rs) {j : ℕ} (hj : c.charged R j) {t : JointTimes h}
    (htd : t ∈ jointDomain D h (· ≤ ·)) (Wt : Times → ℝ) (hW : Regular Wt)
    (hW0 : ∀ σ, 0 ≤ Wt σ) (P : (Name (JointName h) → Configuration D.N) → ℝ)
    (hP0 : ∀ y, 0 ≤ P y) {l : ℕ} (Q : Fin l → (Name (JointName h) → Configuration D.N) → ℝ)
    (hQ : ∀ i, Regular (sq_value ht c R t (Q i) j)) {c₀ c' : ℝ} (hc₀ : 0 ≤ c₀)
    (hP : ∀ y, P y ≤ c₀ + c' * ∑ i, Q i y) (L : List Level) :
    integrateSlots (freeMeasure D) (fun σ => Wt σ * sq_value ht c R t P j σ) L id ≤
      c₀ * integrateSlots (freeMeasure D) (fun σ => Wt σ *
        replicaMoment D (σ (R.tree.sharedLevel (mark j false) (mark j true))) 1 2) L id +
      c' * ∑ i, integrateSlots (freeMeasure D) (fun σ => Wt σ * sq_value ht c R t (Q i) j σ)
        L id := by
  let _ := freeMeasure_finite_reserve D
  let q := R.tree.sharedLevel (mark j false) (mark j true)
  have hV : Regular (fun σ : Times => replicaMoment D (σ q) 1 2) :=
    ⟨(vf_measurable D ht).comp (measurable_pi_apply q), 4, by norm_num, fun σ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ replicaMoment D (σ q) 1 2 from
        integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)]
      exact vf_le D _⟩
  refine slot_bound (freeMeasure D) L _ _ _ (fun σ => mul_nonneg (hW0 σ)
    (sq_value_nonneg ht c R t P hP0 j σ)) (regular_mul hW hV) (fun i => regular_mul hW (hQ i))
    (fun σ => ?_) id
  have hb := point_bound ht c hR hj htd P Q hc₀ hP σ
  calc Wt σ * sq_value ht c R t P j σ
      ≤ Wt σ * (c₀ * replicaMoment D (σ q) 1 2 + c' * ∑ i, sq_value ht c R t (Q i) j σ) :=
        mul_le_mul_of_nonneg_left hb (hW0 σ)
    _ = c₀ * (Wt σ * replicaMoment D (σ q) 1 2) +
        c' * ∑ i, Wt σ * sq_value ht c R t (Q i) j σ := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun i _ => by ring

private theorem cost_of_bound {Z : Type} [MeasurableSpace Z] (χ : Measure Z) [IsFiniteMeasure χ]
    (I : Z → ℝ) (hI : AEStronglyMeasurable I χ) {l : ℕ} (A : Z → ℝ) (hA : Integrable A χ)
    (Js : Fin l → Z → ℝ) (hJs : ∀ i, Integrable (Js i) χ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ z ∂χ, 0 ≤ I z ∧ I z ≤ A z + c * ∑ i, Js i z) {BA BJ : ℝ}
    (hBA : ∫ z, A z ∂χ ≤ BA) (hBJ : ∀ i, listAbs χ (Js i) ≤ BJ) :
    Integrable I χ ∧ listAbs χ I ≤ BA + c * (l * BJ) := by
  let U := fun z => A z + c * ∑ i, |Js i z|
  have hU : Integrable U χ :=
    hA.add ((integrable_finsetSum _ fun i _ => (hJs i).abs).const_mul c)
  have hIU : ∀ᵐ z ∂χ, |I z| ≤ U z := by
    filter_upwards [h] with z hz
    rw [abs_of_nonneg hz.1]
    exact hz.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => le_abs_self _) hc))
  have hInt : Integrable I χ := hU.mono' hI (by simpa only [Real.norm_eq_abs] using hIU)
  refine ⟨hInt, ?_⟩
  unfold listAbs
  calc ∫ z, |I z| ∂χ ≤ ∫ z, U z ∂χ := integral_mono_ae hInt.abs hU hIU
    _ = ∫ z, A z ∂χ + c * ∑ i, ∫ z, |Js i z| ∂χ := by
        rw [integral_add hA ((integrable_finsetSum _ fun i _ => (hJs i).abs).const_mul c),
          integral_const_mul, integral_finsetSum _ fun i _ => (hJs i).abs]
    _ ≤ BA + c * ∑ _i : Fin l, BJ := by
        gcongr with i
        exact hBJ i
    _ = BA + c * (l * BJ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem width_pos {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 < x.W := by
  change 0 < UpperFlank.width (radius x.D.N) x.A
  unfold UpperFlank.width
  have hA : 0 < x.A := zero_lt_one.trans_le x.one
  positivity [radius_pos x.D.positiveSize]

private theorem star_pos {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 < x.star := by
  have hA : 0 < x.A := zero_lt_one.trans_le x.one
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  unfold ShortCase.star
  positivity

private theorem density_nonneg {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    0 ≤ x.density := by
  have hA : 0 < x.A := zero_lt_one.trans_le x.one
  change 0 ≤ upperSlope x.A x.v
  unfold upperSlope
  positivity

private theorem depth_ge {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (w : Word) : 1 ≤ u.depthLoss w := by
  unfold ShortRun.depthLoss
  have h1 := Real.log_nonneg x.one
  have h2 : 0 ≤ Real.log ((u.j:ℝ)+1) := Real.log_nonneg (by
    have := Nat.cast_nonneg (α := ℝ) u.j
    linarith)
  have h3 := Nat.cast_nonneg (α := ℝ) w.length
  linarith

private theorem mass_le_one_of_map {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {D : Trial} {p : Z → Level} (hp : Measurable p) (h : μ.map p ≤ freeMeasure D) :
    μ.real univ ≤ 1 := by
  have h' := Moving.subprob h
  simpa only [measureReal_def, Measure.map_apply hp MeasurableSet.univ, preimage_univ] using h'

private theorem arith_pos {K l dens DL st r12 Vt a Pa Pk : ℝ} (hK : 0 ≤ K) (hl : 0 ≤ l)
    (hd : 0 ≤ dens) (hDL : 1 ≤ DL) (hr : 0 ≤ r12) (hVt : Vt ≤ a*st^2) (ha : 0 ≤ a)
    (hnum : K * l * (2*a + Pa) ≤ Pk) :
    K*l*(2*dens*Vt) + K*(l*(Pa*dens*DL*(st^2+r12))) ≤ Pk*dens*DL*(st^2+r12) := by
  have hE : 0 ≤ dens*DL*(st^2+r12) := by positivity
  have h1 : 2*dens*Vt ≤ 2*a*(dens*DL*(st^2+r12)) := by
    have : dens*Vt ≤ dens*(a*st^2) := mul_le_mul_of_nonneg_left hVt hd
    have h2 : a*st^2 ≤ a*(DL*(st^2+r12)) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg st]) ha
    nlinarith [mul_le_mul_of_nonneg_left h2 hd]
  calc K*l*(2*dens*Vt) + K*(l*(Pa*dens*DL*(st^2+r12)))
      ≤ K*l*(2*a*(dens*DL*(st^2+r12))) + K*(l*(Pa*dens*DL*(st^2+r12))) := by
        gcongr
    _ = (K*l*(2*a+Pa))*(dens*DL*(st^2+r12)) := by ring
    _ ≤ Pk*(dens*DL*(st^2+r12)) := mul_le_mul_of_nonneg_right hnum hE
    _ = Pk*dens*DL*(st^2+r12) := by ring

private theorem arith_zero {θ l dens DL st r12 Vt a Pa Pk : ℝ} (hθ : 0 ≤ θ) (hl : 0 ≤ l)
    (hd : 0 ≤ dens) (hDL : 1 ≤ DL) (hst : 0 < st) (hr : 0 ≤ r12) (hVt0 : 0 ≤ Vt)
    (hVt : Vt ≤ a*st^2) (ha : 0 ≤ a) (hPa : 0 ≤ Pa)
    (hnum : Pa * (4*a + 2*l*a^2 + l*Pa) ≤ Pk) :
    Pa*θ*(2*st + l*Vt/st)*(2*dens*Vt) + Pa*θ/st*(l*(Pa*dens*DL*(st^4+r12))) ≤
      Pk*dens*DL*(θ*(st^3 + r12/st)) := by
  set P3 := st^3 + r12/st with hP3
  have hP3s : st^3 ≤ P3 := by
    have : 0 ≤ r12/st := div_nonneg hr hst.le
    linarith
  have hq : Vt/st ≤ a*st := by
    rw [div_le_iff₀ hst]
    nlinarith
  have h1 : (2*st + l*(Vt/st))*(2*dens*Vt) ≤ (4*a + 2*l*a^2)*dens*st^3 := by
    have hA : 2*st + l*(Vt/st) ≤ 2*st + l*(a*st) := by gcongr
    have hB : 2*dens*Vt ≤ 2*dens*(a*st^2) := by gcongr
    calc (2*st + l*(Vt/st))*(2*dens*Vt) ≤ (2*st + l*(a*st))*(2*dens*(a*st^2)) :=
          mul_le_mul hA hB (by positivity) (by positivity)
      _ = (4*a + 2*l*a^2)*dens*st^3 := by ring
  have h2 : (4*a + 2*l*a^2)*dens*st^3 ≤ (4*a + 2*l*a^2)*(dens*DL*P3) := by
    have : dens*st^3 ≤ dens*DL*P3 := by
      have h3 : st^3 ≤ DL*P3 := by nlinarith [pow_pos hst 3]
      nlinarith [mul_le_mul_of_nonneg_left h3 hd]
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 4*a + 2*l*a^2 by positivity)]
  have e1 : Pa*θ*(2*st + l*Vt/st)*(2*dens*Vt) =
      Pa*θ*((2*st + l*(Vt/st))*(2*dens*Vt)) := by ring
  have e2 : Pa*θ/st*(l*(Pa*dens*DL*(st^4+r12))) = Pa*θ*(l*Pa)*(dens*DL*P3) := by
    rw [hP3]
    field_simp
  have hE : 0 ≤ dens*DL*P3 := by
    have : 0 ≤ P3 := (pow_nonneg hst.le 3).trans hP3s
    positivity
  rw [e1, e2]
  calc Pa*θ*((2*st + l*(Vt/st))*(2*dens*Vt)) + Pa*θ*(l*Pa)*(dens*DL*P3)
      ≤ Pa*θ*((4*a + 2*l*a^2)*(dens*DL*P3)) + Pa*θ*(l*Pa)*(dens*DL*P3) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)) le_rfl
    _ = θ*(dens*DL*P3)*(Pa*(4*a + 2*l*a^2 + l*Pa)) := by ring
    _ ≤ θ*(dens*DL*P3)*Pk := mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = Pk*dens*DL*(θ*P3) := by ring

private def oldQ {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (w : Word) (b : Bool) (e : ℕ) (z : Z) (i : Fin (u.len w))
    (y : Name (JointName (u.len w)) → Configuration x.D.N) : ℝ :=
  |(overlap x.D.N (y (.inl (some i,false))) (y (.inl (some i,true))) -
    expectedSelfOverlap x.D (ShortPanel.localMark (u.upper w b z) (some i))) / x.W|^e

set_option maxHeartbeats 1000000 in
private theorem pos_case {Z : Type} [MeasurableSpace Z] {s : ShortScope} {n : ℕ}
    {x : ShortCase s n} (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    {a k : ℕ} (hak : 4*a+8 ≤ k) (hm : ¬ w.length = 0) (hCross : u.CrossNorm f w a)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (hOff : u.off w d T)
    (o : Option Level) (hAllowed : u.allowed w T o) (j : ℕ) (hj : j ∈ Finset.range 2)
    (b : Bool) (hNot : ¬ u.near w d T o j) (hch : d.charged T j) (hR : T ∈ d.rs)
    (hW : 0 < x.W) (hdens : 0 ≤ x.density) [IsFiniteMeasure u.χ] (hχ : u.χ.real univ ≤ 1)
    (hImeas : AEStronglyMeasurable (fun z => integrateSlots (freeMeasure x.D)
      (fun σ => u.Weight w o z σ * u.readPair f w d T b j z σ) T.freeSlots id) u.χ)
    (hgood : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) ∧
      0 < u.δ w.length z ∧
      integrateSlots (freeMeasure x.D) (fun σ => u.Weight w o z σ *
        replicaMoment x.D (σ (T.tree.sharedLevel (mark j false) (mark j true))) 1 2)
        T.freeSlots id ≤ 2*x.density*∫ q, replicaMoment x.D q 1 2 ∂freeMeasure x.D)
    (hQreg : ∀ e z i, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) →
      Regular (sq_value f.ht.1 d T (u.upper w b z) (oldQ u w b e z i) j))
    (hTwig : ∀ᵐ z ∂u.χ, shortTwigTest x.D (u.past w z) (u.centered f w z) w.length a
      x.W u.S u.Θ)
    (hVbd : ∫ q, replicaMoment x.D q 1 2 ∂freeMeasure x.D ≤ a * x.star^2)
    (hVt0 : 0 ≤ ∫ q, replicaMoment x.D q 1 2 ∂freeMeasure x.D)
    (hl2 : u.len w ≤ w.length + 2) (hl0 : 0 < u.len w) :
    u.payAt w T o (u.readPair f w d T b j) (u.otherRate w k) := by
  let _ := freeMeasure_finite_reserve x.D
  set Vt := ∫ q, replicaMoment x.D q 1 2 ∂freeMeasure x.D with hVt
  have hce := fun i => (hCross d T hOff o hAllowed j hj hNot b (some i)).1 (2*u.len w)
    (by omega) (even_two_mul (u.len w)) (by omega)
  set K : ℝ := (2:ℝ)^(a*(w.length+1)^2) * 2^(u.len w) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ᵐ z ∂u.χ, 0 ≤ integrateSlots (freeMeasure x.D)
        (fun σ => u.Weight w o z σ * u.readPair f w d T b j z σ) T.freeSlots id ∧
      integrateSlots (freeMeasure x.D)
        (fun σ => u.Weight w o z σ * u.readPair f w d T b j z σ) T.freeSlots id ≤
      K*(u.len w)*(2*x.density*Vt) + K * ∑ i, integrateSlots (freeMeasure x.D)
        (fun σ => u.Weight w o z σ * u.distant f w d T (some i) j (2*u.len w) b z σ)
        T.freeSlots id := by
    filter_upwards [hgood, hTwig] with z hz htw
    have hP : ∀ y, |u.centered f w z (old y)| ≤
        K*(u.len w) + K * ∑ i, oldQ u w b (2*u.len w) z i y := by
      intro y
      refine (htw.2.1 (old y)).trans ?_
      have hpb := prod_bound hl0 (fun i => overlap x.D.N (old y (some i,false))
        (old y (some i,true)) - expectedSelfOverlap x.D (u.past w z i)) hW
      calc _ ≤ (2:ℝ)^(a*(w.length+1)^2) * (2^(u.len w) * (((u.len w : ℕ) : ℝ) +
              ∑ i, oldQ u w b (2*u.len w) z i y)) :=
            mul_le_mul_of_nonneg_left hpb (by positivity)
        _ = K*(u.len w) + K * ∑ i, oldQ u w b (2*u.len w) z i y := by rw [hK]; ring
    have hb := z_bound f.ht.1 d hR hch hz.1 (u.Weight w o z) (weight_regular u w o z)
      (weight_nonneg u w o z hz.2.1 hdens) (fun y => |u.centered f w z (old y)|)
      (fun _ => abs_nonneg _) (oldQ u w b (2*u.len w) z)
      (fun i => hQreg (2*u.len w) z i hz.1) (by positivity) hP T.freeSlots
    refine ⟨integrateSlots_nonneg _ _ _ (fun σ => mul_nonneg
      (weight_nonneg u w o z hz.2.1 hdens σ)
      (sq_value_nonneg f.ht.1 d T _ _ (fun _ => abs_nonneg _) j σ)) _, hb.trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left hz.2.2 (by positivity)) le_rfl
  obtain ⟨hInt, hAbs⟩ := cost_of_bound u.χ _ hImeas (fun _ => K*(u.len w)*(2*x.density*Vt))
    (integrable_const _) _ (fun i => (hce i).1) hK0 hpt
    (BA := K*(u.len w)*(2*x.density*Vt)) (by
      rw [integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) hχ) (fun i => (hce i).2)
  refine ⟨hInt, hAbs.trans ?_⟩
  have hrate : u.otherRate w k = u.rateBase w k * (x.star^2 + x.r^12) := by
    simp only [ShortRun.otherRate, hm, ite_false]
  rw [hrate]
  unfold ShortRun.rateBase
  have hnum := num_pos a k w.length (u.len w) hl2 hak
  exact arith_pos hK0 (Nat.cast_nonneg _) hdens (depth_ge u w) (by positivity) hVbd
    (Nat.cast_nonneg _) (by simpa only [Sides.price, hK] using hnum)

set_option maxHeartbeats 1000000 in
private theorem zero_case {Z : Type} [MeasurableSpace Z] {s : ShortScope} {n : ℕ}
    {x : ShortCase s n} (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    {a k : ℕ} (hak : 4*a+8 ≤ k) (hm : w.length = 0) (hCross : u.CrossNorm f w a)
    (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)) (hOff : u.off w d T)
    (o : Option Level) (hAllowed : u.allowed w T o) (j : ℕ) (hj : j ∈ Finset.range 2)
    (b : Bool) (hNot : ¬ u.near w d T o j) (hch : d.charged T j) (hR : T ∈ d.rs)
    (hW : 0 < x.W) (hdens : 0 ≤ x.density) [IsFiniteMeasure u.χ] (hχ : u.χ.real univ ≤ 1)
    (hImeas : AEStronglyMeasurable (fun z => integrateSlots (freeMeasure x.D)
      (fun σ => u.Weight w o z σ * u.readPair f w d T b j z σ) T.freeSlots id) u.χ)
    (hgood : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) ∧
      0 < u.δ w.length z ∧
      integrateSlots (freeMeasure x.D) (fun σ => u.Weight w o z σ *
        replicaMoment x.D (σ (T.tree.sharedLevel (mark j false) (mark j true))) 1 2)
        T.freeSlots id ≤ 2*x.density*∫ q, replicaMoment x.D q 1 2 ∂freeMeasure x.D)
    (hQreg : ∀ e z i, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) →
      Regular (sq_value f.ht.1 d T (u.upper w b z) (oldQ u w b e z i) j))
    (hTwig : ∀ᵐ z ∂u.χ, shortTwigTest x.D (u.past w z) (u.centered f w z) w.length a
      x.W u.S u.Θ)
    (hPastMeas : ∀ i, Measurable (fun z => u.past w z i))
    (hmap : ∀ i, u.χ.map (fun z => u.past w z i) ≤ freeMeasure x.D)
    (hVint : Integrable (fun q => replicaMoment x.D q 1 2) (freeMeasure x.D))
    (hV0 : ∀ q, 0 ≤ replicaMoment x.D q 1 2)
    (hVbd : ∫ q, replicaMoment x.D q 1 2 ∂freeMeasure x.D ≤ a * x.star^2)
    (hVt0 : 0 ≤ ∫ q, replicaMoment x.D q 1 2 ∂freeMeasure x.D)
    (hl2 : u.len w ≤ w.length + 2) :
    u.payAt w T o (u.readPair f w d T b j) (u.otherRate w k) := by
  let _ := freeMeasure_finite_reserve x.D
  set Vt := ∫ q, replicaMoment x.D q 1 2 ∂freeMeasure x.D with hVt
  have hc2 := fun i => (hCross d T hOff o hAllowed j hj hNot b (some i)).2
  have hstar := star_pos x
  have hH : 0 < x.H := by
    have hA : 0 < x.A := zero_lt_one.trans_le x.one
    change 0 < rankWidth x.r x.A
    unfold rankWidth
    positivity [radius_pos x.D.positiveSize]
  have hS : 0 < u.S := by unfold ShortRun.S; split_ifs <;> positivity
  have hΘ : 0 < u.Θ := by unfold ShortRun.Θ; split_ifs <;> positivity
  set K0 : ℝ := 2^a * u.Θ / u.S with hK0def
  have hK0 : 0 ≤ K0 := by positivity
  let c₀ := fun z => K0 * (2*x.star + (∑ i, replicaMoment x.D (u.past w z i) 1 2)/x.star)
  have hc₀ : ∀ z, 0 ≤ c₀ z := fun z => by
    have : 0 ≤ ∑ i, replicaMoment x.D (u.past w z i) 1 2 := Finset.sum_nonneg fun i _ => hV0 _
    positivity
  have hVold : ∀ i, Integrable (fun z => replicaMoment x.D (u.past w z i) 1 2) u.χ := fun i =>
    (hVint.mono_measure (hmap i)).comp_measurable (hPastMeas i)
  have hVoldI : ∀ i, ∫ z, replicaMoment x.D (u.past w z i) 1 2 ∂u.χ ≤ Vt := fun i => by
    rw [← integral_map (hPastMeas i).aemeasurable
      (vf_measurable x.D f.ht.1).aestronglyMeasurable]
    exact integral_mono_measure (hmap i) (ae_of_all _ hV0) hVint
  have hJt : ∀ z i, integrateSlots (freeMeasure x.D) (fun σ => u.Weight w o z σ *
      (x.W^2 * u.distant f w d T (some i) j 2 b z σ)) T.freeSlots id =
      x.W^2 * integrateSlots (freeMeasure x.D) (fun σ => u.Weight w o z σ *
        u.distant f w d T (some i) j 2 b z σ) T.freeSlots id := fun z i => by
    rw [← slots_const_mul]
    congr 1
    funext σ
    ring
  have hpt : ∀ᵐ z ∂u.χ, 0 ≤ integrateSlots (freeMeasure x.D)
        (fun σ => u.Weight w o z σ * u.readPair f w d T b j z σ) T.freeSlots id ∧
      integrateSlots (freeMeasure x.D)
        (fun σ => u.Weight w o z σ * u.readPair f w d T b j z σ) T.freeSlots id ≤
      c₀ z * (2*x.density*Vt) + (K0/x.star) * ∑ i, integrateSlots (freeMeasure x.D)
        (fun σ => u.Weight w o z σ * (x.W^2 * u.distant f w d T (some i) j 2 b z σ))
        T.freeSlots id := by
    filter_upwards [hgood, hTwig] with z hz htw
    obtain ⟨j', hj'⟩ := htw.2.2 hm
    have hP : ∀ y, |u.centered f w z (old y)| ≤
        c₀ z + (K0/x.star*x.W^2) * ∑ i, oldQ u w b 2 z i y := by
      intro y
      set X := overlap x.D.N (old y (some j',false)) (old y (some j',true)) -
        expectedSelfOverlap x.D (u.past w z j') with hXdef
      have h1 : u.S * |u.centered f w z (old y)| ≤
          2^a * u.Θ * (|X| + replicaMoment x.D (u.past w z j') 1 1) := hj' (old y)
      have hG : |u.centered f w z (old y)| ≤
          K0 * (|X| + replicaMoment x.D (u.past w z j') 1 1) := by
        rw [hK0def, div_mul_eq_mul_div, le_div_iff₀ hS]
        linarith
      have hq : oldQ u w b 2 z j' y = X^2/x.W^2 := by
        show |X / x.W|^2 = X^2/x.W^2
        rw [sq_abs, div_pow]
      have hX : |X| ≤ x.star + (x.W^2/x.star) * oldQ u w b 2 z j' y := by
        rw [hq]
        have e : x.W^2/x.star * (X^2/x.W^2) = X^2/x.star := by field_simp
        rw [e]
        exact abs_le_star hstar
      have hR1 : replicaMoment x.D (u.past w z j') 1 1 ≤
          x.star + (∑ i, replicaMoment x.D (u.past w z i) 1 2)/x.star := by
        refine (Energy.replicaMoment_jensen x.D _ 1 1).trans ?_
        refine (sqrt_le_star hstar (hV0 _)).trans ?_
        gcongr
        exact Finset.single_le_sum (f := fun i => replicaMoment x.D (u.past w z i) 1 2)
          (fun i _ => hV0 _) (Finset.mem_univ j')
      have hQ : oldQ u w b 2 z j' y ≤ ∑ i, oldQ u w b 2 z i y :=
        Finset.single_le_sum (f := fun i => oldQ u w b 2 z i y)
          (fun i _ => by unfold oldQ; positivity) (Finset.mem_univ j')
      have hWs : 0 ≤ x.W^2/x.star := by positivity
      calc |u.centered f w z (old y)|
          ≤ K0 * (|X| + replicaMoment x.D (u.past w z j') 1 1) := hG
        _ ≤ K0 * ((x.star + (x.W^2/x.star) * ∑ i, oldQ u w b 2 z i y) +
            (x.star + (∑ i, replicaMoment x.D (u.past w z i) 1 2)/x.star)) := by
          gcongr
          exact hX.trans (by gcongr)
        _ = c₀ z + (K0/x.star*x.W^2) * ∑ i, oldQ u w b 2 z i y := by
          simp only [c₀]
          ring
    have hb := z_bound f.ht.1 d hR hch hz.1 (u.Weight w o z) (weight_regular u w o z)
      (weight_nonneg u w o z hz.2.1 hdens) (fun y => |u.centered f w z (old y)|)
      (fun _ => abs_nonneg _) (oldQ u w b 2 z) (fun i => hQreg 2 z i hz.1) (hc₀ z) hP
      T.freeSlots
    refine ⟨integrateSlots_nonneg _ _ _ (fun σ => mul_nonneg
      (weight_nonneg u w o z hz.2.1 hdens σ)
      (sq_value_nonneg f.ht.1 d T _ _ (fun _ => abs_nonneg _) j σ)) _, hb.trans ?_⟩
    refine add_le_add (mul_le_mul_of_nonneg_left hz.2.2 (hc₀ z)) (le_of_eq ?_)
    simp only [hJt, ← Finset.mul_sum]
    change _ = K0 / x.star * (x.W^2 * ∑ i, integrateSlots (freeMeasure x.D)
      (fun σ => u.Weight w o z σ * sq_value f.ht.1 d T (u.upper w b z) (oldQ u w b 2 z i) j σ)
      T.freeSlots id)
    ring
  have hA : Integrable (fun z => c₀ z * (2*x.density*Vt)) u.χ := by
    have h := (((integrable_const (2*x.star)).add
      ((integrable_finsetSum Finset.univ fun i _ => hVold i).div_const x.star)).const_mul
      K0).mul_const (2*x.density*Vt)
    exact h.congr (ae_of_all _ fun z => rfl)
  obtain ⟨hInt, hAbs⟩ := cost_of_bound u.χ _ hImeas (fun z => c₀ z * (2*x.density*Vt)) hA
    _ (fun i => (hc2 i).1) (by positivity : 0 ≤ K0/x.star) hpt
    (BA := K0*(2*x.star + (u.len w)*Vt/x.star)*(2*x.density*Vt)) (by
      rw [integral_mul_const]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simp only [c₀]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hK0
      rw [integral_add (integrable_const _)
        ((integrable_finsetSum Finset.univ fun i _ => hVold i).div_const x.star),
        integral_const, smul_eq_mul, integral_div,
        integral_finsetSum _ (fun i _ => hVold i)]
      have hs : ∑ i, ∫ z, replicaMoment x.D (u.past w z i) 1 2 ∂u.χ ≤ (u.len w)*Vt := by
        refine (Finset.sum_le_sum fun i _ => hVoldI i).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : u.χ.real univ * (2*x.star) ≤ 2*x.star :=
        mul_le_of_le_one_left (by positivity) hχ
      have h3 : (∑ i, ∫ z, replicaMoment x.D (u.past w z i) 1 2 ∂u.χ)/x.star ≤
          (u.len w)*Vt/x.star := div_le_div_of_nonneg_right hs hstar.le
      linarith) (fun i => (hc2 i).2)
  refine ⟨hInt, hAbs.trans ?_⟩
  have hl2' : u.len w ≤ 2 := by omega
  have hnum := num_zero a k (u.len w) hl2' hak
  have key := arith_zero (θ := u.Θ/u.S) (l := (u.len w : ℝ)) (dens := x.density)
    (DL := u.depthLoss w) (st := x.star) (r12 := x.r^12) (Vt := Vt) (a := (a:ℝ))
    (Pa := (2:ℝ)^a) (Pk := (2:ℝ)^k) (by positivity) (Nat.cast_nonneg _) hdens (depth_ge u w)
    hstar (by positivity) hVt0 hVbd (Nat.cast_nonneg _) (by positivity) hnum
  refine le_of_eq_of_le ?_ (key.trans_eq ?_)
  · simp only [ShortRun.rateBase, Sides.price, hm, hK0def]
    ring
  · simp only [ShortRun.otherRate, ShortRun.rateBase, Sides.price, hm, ↓reduceIte]
    ring

set_option maxHeartbeats 1000000 in
private theorem other_charge {Z : Type} [MeasurableSpace Z] {s : ShortScope} {n : ℕ}
    {x : ShortCase s n} (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x) (w : Word)
    {a k : ℕ} (hak : 4*a+8 ≤ k) (hLocal : u.Local f w a) (hMass : u.BothMass w)
    (hCross : u.CrossNorm f w a) (hSupport : x.Support Z a) : u.PairCharge f w false k := by
  intro d T hOff o hAllowed j hj hNear b
  obtain ⟨hMarks, hStage, _, hG, hTwig, _⟩ := hLocal
  obtain ⟨hActive, _, hPastMeas, _, _⟩ := hMarks
  obtain ⟨hUpper, _, hDom⟩ := hStage
  obtain ⟨hδi, hWin, _⟩ := hMass
  obtain ⟨⟨hVi, hVle⟩, _, _⟩ := hSupport
  obtain ⟨B, hCaps⟩ := hu.caps
  let _ : IsFiniteMeasure u.ζ := hu.finite
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  let _ := freeMeasure_finite_reserve x.D
  have hFree : x.η₀ ≤ freeMeasure x.D :=
    x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  have hNot : ¬ u.near w d T o j := fun h => Bool.false_ne_true (hNear.mp h)
  have hch : d.charged T j := by
    by_contra h
    exact hNot (Or.inl h)
  have hq₀o : T.tree.sharedLevel (mark j false) (mark j true) ∉ o := fun h => hNot (Or.inr h)
  have hR : T ∈ d.rs := hOff.1
  have hLn : T.freeSlots.Nodup := freeSlots_unique d.valid.fresh hR
  have hW := width_pos x
  have hdens := density_nonneg x
  have hPmeas := (hUpper b).1
  have hχ : u.χ.real univ ≤ 1 :=
    mass_le_one_of_map hPmeas (((hUpper b).2.trans hCaps.sub).trans hFree)
  have hup : Measurable (u.upper w b) := (measurable_pi_iff.mpr hPastMeas).prodMk hPmeas

  let V := fun q : Level => replicaMoment x.D q 1 2
  have hVeq : V = replicaVariance x.D := funext (vf_eq x.D f.ht.1)
  have hVint : Integrable V (freeMeasure x.D) := by rw [hVeq]; exact hVi
  have hV0 : ∀ q, 0 ≤ V q := fun q => integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hVbd : ∫ q, V q ∂freeMeasure x.D ≤ a * x.star^2 := by rw [hVeq]; exact hVle
  have hVt0 : 0 ≤ ∫ q, V q ∂freeMeasure x.D := integral_nonneg hV0
  have hgood : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) ∧
      0 < u.δ w.length z ∧
      integrateSlots (freeMeasure x.D) (fun σ => u.Weight w o z σ *
        V (σ (T.tree.sharedLevel (mark j false) (mark j true)))) T.freeSlots id ≤
        2*x.density*∫ q, V q ∂freeMeasure x.D := by
    filter_upwards [hDom, hWin] with z hz hw
    have hδ : 0 < u.δ w.length z := (upperShift_pos (radius_pos x.D.positiveSize)
      (zero_lt_one.trans_le x.one) _).trans_le hz.1
    exact ⟨hz.2.2.2.2.2.2.2 b, hδ, weight_pay u w o T.freeSlots hLn hch.2 hAllowed hq₀o V hV0
      hVint hdens z hδ hw⟩

  let G' := fun z y => (hG y).mk (fun z => u.centered f w z y) z
  have hGe : ∀ᵐ z ∂u.χ, u.centered f w z = G' z :=
    (ae_all_iff.mpr (fun y => (hG y).ae_eq_mk)).mono (fun _ hz => funext hz)
  obtain ⟨J, hJ, hJe⟩ := sq_family_measurable f.ht.1 d hR hup
    (fun z y => |G' z (old y)|) (fun y => ((hG (old y)).measurable_mk).abs) j
  obtain ⟨Wv, hWv, hWve⟩ := weight_joint u w o (fun b => (hUpper b).1) hδi.aestronglyMeasurable
  have hImeas : AEStronglyMeasurable (fun z => integrateSlots (freeMeasure x.D)
      (fun σ => u.Weight w o z σ * u.readPair f w d T b j z σ) T.freeSlots id) u.χ := by
    have hm := (measurable_integrateSlots_family (freeMeasure x.D) T.freeSlots
      (fun y => Wv y * J y) (hWv.mul hJ)).comp
      (measurable_id.prodMk (measurable_const (a := (id : Times))))
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hgood, hGe, hWve] with z hz hg hwv
    apply congrArg (fun F => integrateSlots (freeMeasure x.D) F T.freeSlots id)
    funext σ
    change Wv (z,σ) * J (z,σ) = _
    rw [hwv σ, hJe z hz.1 σ]
    change _ = u.Weight w o z σ * sq_value f.ht.1 d T (u.upper w b z)
      (fun y => |u.centered f w z (old y)|) j σ
    rw [hg]

  have hmean : Continuous (expectedSelfOverlap x.D) :=
    continuous_vectorMeanOverlap x.D.profile.val x.D.β (oldTime x.D) x.D.s (oldTimeBound x.D)
  have hQm : ∀ e i y, Measurable (fun z => oldQ u w b e z i y) := fun e i y =>
    ((measurable_const.sub (hmean.measurable.comp (hPastMeas i))).div_const _).abs.pow_const e
  have hQb : ∀ e z i y, |oldQ u w b e z i y| ≤ (2/x.W)^e := fun e z i y => by
    unfold oldQ
    rw [abs_pow, abs_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ e
    rw [abs_div, abs_of_pos hW]
    exact div_le_div_of_nonneg_right (centered_abs_le_two _ _ _ _) hW.le
  have hQreg : ∀ e z i, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) →
      Regular (sq_value f.ht.1 d T (u.upper w b z) (oldQ u w b e z i) j) :=
    fun e z i hz => sq_value_regular f.ht.1 d hR hup (fun z => oldQ u w b e z i) (hQm e i) j
      (by positivity) (fun z y => hQb e z i y) z hz
  have hQd : ∀ e z i σ, u.distant f w d T (some i) j e b z σ =
      sq_value f.ht.1 d T (u.upper w b z) (oldQ u w b e z i) j σ := fun _ _ _ _ => rfl
  have hseed2 : u.seed ≤ 2 := by unfold ShortRun.seed; split <;> norm_num
  have hseed1 : 1 ≤ u.seed := by unfold ShortRun.seed; split <;> norm_num
  have hl2 : u.len w ≤ w.length + 2 := by unfold ShortRun.len; omega
  have hl0 : 0 < u.len w := by unfold ShortRun.len; omega
  have hmap : ∀ i, u.χ.map (fun z => u.past w z i) ≤ freeMeasure x.D := fun i =>
    ((rankHistory_marginal hu.growth.rankMeas hu.growth.rankDom hu.growth.markDom
      (hActive i)).trans hCaps.sub).trans hFree
  show u.payAt w T o (u.readPair f w d T b j) (u.otherRate w k)
  by_cases hm : w.length = 0
  · exact zero_case u f w hak hm hCross d T hOff o hAllowed j hj b hNot hch hR hW hdens hχ
      hImeas hgood hQreg hTwig hPastMeas hmap hVint hV0 hVbd hVt0 hl2
  · exact pos_case u f w hak hm hCross d T hOff o hAllowed j hj b hNot hch hR hW hdens hχ
      hImeas hgood hQreg hTwig hVbd hVt0 hl2 hl0

end

public theorem ShortOtherCharge : SKSharp.ShortOtherChargeStatement := by
  unfold SKSharp.ShortOtherChargeStatement SKSharp.ShortThen
  intro Z _ s a
  filter_upwards [Filter.eventually_ge_atTop (4*a+8)] with k hk
  refine Filter.Eventually.of_forall fun n => ?_
  intro x _ u hu f w _ hdata
  rcases hdata with ⟨⟨hLocal, hMass⟩, ⟨hCross, hSupport⟩⟩
  exact other_charge u hu f w hk hLocal hMass hCross hSupport

end SKSharp.Short.Proofs
