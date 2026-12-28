module
public import SX.Short.Statements.Higher
import EnergyTrimNamed
import HeatPairTrialMarginal
import HeatCubicEndpointFamily
import HeatCubicSlotFubini
import PlacementMultiplicity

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

private theorem panel_trim_old {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times) :
    (c.tree R t σ).trimKeep (fun z => z ∈ emptyNames (JointName h)) = some (jointTree t) := by
  let M := emptyNames (JointName h)
  have hbase : (jointTree (c.v,c.p)).trimKeep (fun z => z ∈ M) =
      some (jointTree (c.v,c.p)) := by
    apply CompactTree.trimKeep_all_reduced _ _ (comb_reduced _ _ _ _)
    intro z hz
    change z ∈ M.val
    change z ∈ (jointTree (c.v,c.p)).labels at hz
    rwa [← c.valid.names]
  have hnew : ∀ z ∈ c.tags, z.1 ∉ M := by
    intro z hz
    apply avoids_old (Finset.range a)
    rw [← c.valid.tags_eq]
    exact List.mem_map_of_mem hz
  have he := (route_prune hnew hR).trans hbase
  change (R.tree.retimeClocks (c.clock t σ)).trimKeep (fun z => z ∈ M) = _
  rw [CompactTree.retime_trim, he, Option.map_some, panel_base_retime]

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

private theorem panel_old_marginal {D : Trial} {h a : ℕ} (ht : 0 < D.ρ)
    (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times)
    (ho : (c.tree R t σ).forward 0) (G : JointTest h D.N) :
    jointExpect D ht (c.tree R t σ) G = jointExpect D ht (jointTree t) G := by
  let M := emptyNames (JointName h)
  have hRlabels : (c.tree R t σ).labels = (active (O := JointName h) (Finset.range a)).val :=
    (retime_labels _ _).trans (c.valid.route_labels hR)
  have hOld : (jointTree t).labels = M.val := by
    rw [← panel_base_retime c t σ, retime_labels]
    exact c.valid.names
  exact named_trim_forward ht _ _ ho M (hRlabels.symm ▸ (active _).nodup)
    (fun z hz => hRlabels.symm ▸ active_mono (Finset.empty_subset _) hz)
    hOld (panel_trim_old c hR t σ)
    (fun v => G (fun o => v ⟨Sum.inl o, active_original ∅ o⟩))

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

private theorem panel_tag_level {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs)
    (hLive : c.live R) {i : ℕ} (hi : i ∈ Finset.range a) (hfree : ¬c.charged R i)
    (t : JointTimes h) (σ : Times) :
    let q := (c.tree R t σ).sharedLevel (mark i false) (mark i true)
    (∃ j, t.1 j = q) ∨ q = t.2 := by
  let q₀ := R.tree.sharedLevel (mark i false) (mark i true)
  have hl := c.valid.route_labels hR
  have hm (b : Bool) : mark i b ∈ R.tree.labels := by
    rw [hl]
    exact (active_mark _ _ _).mpr hi
  have hn : R.tree.labels.Nodup := hl.symm ▸ (active _).nodup
  have hf : q₀ ∈ (jointTree (c.v,c.p)).forkNodes := by
    have hq := CompactTree.sharedLevel_mem hn (hm false) (hm true) (hLive i hi)
    exact ((route_has_slot hR q₀).mp hq).resolve_left (fun h => hfree ⟨hi,h⟩)
  have hq : (c.tree R t σ).sharedLevel (mark i false) (mark i true) = c.clock t σ q₀ :=
    retime_sharedLevel _ (panel_clocks c t σ).2.2.2 _ _ _
  rw [hq]
  obtain ⟨hv,hp,_,_⟩ := panel_clocks c t σ
  rcases (panel_fork c q₀).mp hf with ⟨j,hj⟩ | hj
  · exact Or.inl ⟨j, hj ▸ (hv j).symm⟩
  · exact Or.inr (hj ▸ hp)

private theorem panel_pair_moment {D : Trial} {h a : ℕ} (ht : 0 < D.ρ)
    (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs) (hLive : c.live R)
    {i : ℕ} (hi : i ∈ Finset.range a) (t : JointTimes h) (σ : Times)
    (ho : (c.tree R t σ).forward 0) (W : ℝ) :
    let T := c.tree R t σ
    T.namedEval (trialCompleted D ht) D.profile.val D.s
      (fun y => |markedFluctuation D i T y / W|^4) =
      replicaMoment D (T.sharedLevel (mark i false) (mark i true)) W 4 := by
  let T := c.tree R t σ
  have hl : T.labels = (active (O := JointName h) (Finset.range a)).val :=
    (retime_labels _ _).trans (c.valid.route_labels hR)
  have hm (b : Bool) : mark i b ∈ T.labels := by
    rw [hl]
    exact (active_mark _ _ _).mpr hi
  have hs : ¬T.shareLeaf (mark i false) (mark i true) := by
    simpa only [T, ShortPanel.tree, retime_shareLeaf] using hLive i hi
  have he := named_pair_forward ht T ho (hl.symm ▸ (active _).nodup) (mark_distinct i)
    (hm false) (hm true) hs (fun y =>
      |(overlap D.N y.1 y.2 - expectedSelfOverlap D (T.sharedLevel (mark i false) (mark i true))) / W|^4)
  simpa only [T, markedFluctuation, ite_eq_right hs, atPair, replicaMoment] using he

private def young_test {D : Trial} {O : Type} (G : (O → Configuration D.N) → ℝ)
    (i j : ℕ) (T : CompactTree (Name O)) (y : Name O → Configuration D.N) : ℝ :=
  |G (old y)| * |markedFluctuation D i T y| * (markedFluctuation D j T y)^2

private theorem fourth_abs (a : ℝ) : |a|^4 = a^4 := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, ← pow_mul]

private theorem young_fourth (a b c : ℝ) : a*b*c^2 ≤ (a^4+b^4+2*c^4)/4 := by
  nlinarith only [sq_nonneg (a*b-c^2), sq_nonneg (a^2-b^2)]

private theorem named_young_bound {D : Trial} {O : Type} (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i j : ℕ) (T : CompactTree (Name O)) {W C : ℝ}
    (hW : 0 < W) (hG : jointExpect D ht T (fun y => (G y)^4) ≤ C)
    (hi : T.namedEval (trialCompleted D ht) D.profile.val D.s
      (fun y => |markedFluctuation D i T y / W|^4) ≤ C)
    (hj : T.namedEval (trialCompleted D ht) D.profile.val D.s
      (fun y => |markedFluctuation D j T y / W|^4) ≤ C) :
    |T.namedEval (trialCompleted D ht) D.profile.val D.s (young_test G i j T)| ≤ C*W^3 := by
  let t := (shapeOf T).1
  let μ := spinLaw (trialCompleted D ht) D.profile.val D.s t (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ : IsProbabilityMeasure μ := spinLaw_probability _ _ _ _ _
  let g (y : Outcome (Configuration D.N) t) := |G (old (readName t y))|
  let A (y : Outcome (Configuration D.N) t) := |markedFluctuation D i T (readName t y) / W|
  let B (y : Outcome (Configuration D.N) t) := |markedFluctuation D j T (readName t y) / W|

  have hg : (∫ y, g y ^ 4 ∂μ) ≤ C := by
    simpa only [g, fourth_abs, t, μ, jointExpect, CompactTree.namedEval] using hG
  have hI : (∫ y, A y ^ 4 ∂μ) ≤ C := hi
  have hJ : (∫ y, B y ^ 4 ∂μ) ≤ C := hj
  have h := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite
    (fun y => young_fourth (g y) (A y) (B y))
  simp only [integral_div, integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul] at h
  have hY : (∫ y, g y * A y * (B y)^2 ∂μ) ≤ C := by linarith
  have he (y : Outcome (Configuration D.N) t) :
      young_test G i j T (readName t y) = W^3 * (g y * A y * (B y)^2) := by
    simp only [young_test, g, A, B, abs_div, abs_of_pos hW]
    field_simp
    rw [sq_abs]
  change |∫ y, young_test G i j T (readName t y) ∂μ| ≤ C*W^3
  simp only [he, integral_const_mul]
  rw [abs_of_nonneg (mul_nonneg (by positivity)
    (integral_nonneg fun _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)))]
  exact (mul_le_mul_of_nonneg_left hY (by positivity)).trans_eq (mul_comm _ _)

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

private def young_endpoint {D : Trial} {O : Type} (G : (O → Configuration D.N) → ℝ)
    (i j : ℕ) : EndpointObservable D.N (Name O) :=
  fun t q y => young_test G i j (CompactShape.realize t q) (readName t y)

private theorem young_endpoint_measurable {D : Trial} {Z O : Type} [MeasurableSpace Z]
    (ht : 0 < D.ρ) (G : Z → (O → Configuration D.N) → ℝ)
    (hG : ∀ y, Measurable (fun z => G z y)) (i j : ℕ) :
    TreeTestMeasurable (fun z => endpointValue (trialCompleted D ht) D.profile.val D.s id
      (young_endpoint (G z) i j)) := by
  apply endpointValue_family_measurable
  intro t y
  let _ := clockBorel t
  let _ := clockSecondCountable t
  have hmean : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hmark (k : ℕ) : Measurable (fun z : Z × clocks t =>
      markedFluctuation D k (CompactShape.realize t z.2) (readName t y)) := by
    simp only [markedFluctuation, shareLeaf_realize]
    split
    · exact measurable_const
    · exact measurable_const.sub
        ((hmean.comp (continuous_sharedLevel _ _ t)).measurable.comp measurable_snd)
  exact (((hG _).comp measurable_fst).abs.mul (hmark i).abs).mul ((hmark j).pow_const 2)

private theorem young_endpoint_eq {D : Trial} {O : Type} (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i j : ℕ) (T : CompactTree (Name O)) (ho : T.forward 0) :
    endpointValue (trialCompleted D ht) D.profile.val D.s id (young_endpoint G i j) T =
      T.namedEval (trialCompleted D ht) D.profile.val D.s (young_test G i j T) := by
  unfold endpointValue CompactTree.namedEval
  dsimp only
  rw [CompactShape.clip_eq _ _ _ ho, mapClocks_id]
  simp only [young_endpoint, realize_shapeOf]

private theorem charge_aestronglyMeasurable {Z : Type} [MeasurableSpace Z] {s : ShortScope}
    {n : ℕ} {x : ShortCase s n} (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    {a : ℕ} (c : ShortPanel (u.len w) a) {R : ShortRoute (u.len w)} (hR : R ∈ c.rs)
    (b : Bool) (i j : ℕ) (ht : Measurable (u.upper w b))
    (hDomain : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (hG : ∀ y, AEStronglyMeasurable (fun z => u.centered f w z y) u.χ) :
    AEStronglyMeasurable (fun z => integrateSlots (freeMeasure x.D)
      (u.charge f w c R b i j z) R.freeSlots id) u.χ := by
  let _ := freeMeasure_finite_reserve x.D
  let G (z : Z) (y : JointName (u.len w) → Configuration x.D.N) :=
    (hG y).mk (fun z => u.centered f w z y) z
  have hm (y) : Measurable (fun z => G z y) := (hG y).measurable_mk
  have he : ∀ᵐ z ∂u.χ, u.centered f w z = G z :=
    (ae_all_iff.mpr (fun y => (hG y).ae_eq_mk)).mono (fun _ hz => funext hz)
  let γ (z : Z × Times) := c.clock (u.upper w b z.1) z.2
  have hγ : Measurable γ := panel_clock_measurable c ht

  let F (z : Z) := endpointValue (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s id
    (young_endpoint (G z) i j)
  let J (z : Z × Times) :=
    if c.legal R (u.upper w b z.1) z.2 then F z.1 (R.tree.retimeClocks (γ z)) else 0
  have hJ : Measurable J := Measurable.ite ((measurable_allowed R).preimage hγ)
    ((times_family_eval F (young_endpoint_measurable f.ht.1 G hm i j) R.tree).comp
      (measurable_fst.prodMk hγ)) measurable_const
  have hSlots := (measurable_integrateSlots_family (freeMeasure x.D) R.freeSlots J hJ).comp
    (measurable_id.prodMk (measurable_const (a := (id : Times))))
  refine hSlots.aestronglyMeasurable.congr ?_
  filter_upwards [hDomain, he] with z hz hg
  apply congrArg (fun L => integrateSlots (freeMeasure x.D) L R.freeSlots id)
  funext σ
  change J (z,σ) = u.charge f w c R b i j z σ
  by_cases hL : c.legal R (u.upper w b z) σ
  · have ho := Sites.forward 0 _ (panel_forward c hR hz hL)
    simp only [J, ShortRun.charge, hL, ite_true, F, γ, hg]
    exact young_endpoint_eq f.ht.1 (G z) i j _ ho
  · simp only [J, ShortRun.charge, hL, ite_false]

private def fourth_cap (s : ShortScope) : ℝ := (momentConstant s.top s.C * (4:ℝ)^7)^4

private theorem trimmed_fourth (s : ShortScope) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n,
      ∀ᵐ q ∂x.η₀, replicaMoment x.D q x.W 4 ≤ fourth_cap s := by
  have hRoot : ∀ᶠ n : ℕ in atTop, (8:ℝ) ≤ (root n)⁻¹ := by
    simpa only [pow_zero, mul_one] using (polylog_to_root (A := 8) (by norm_num) 0)
  filter_upwards [trial_trimmed_replica_moments s.beta s.c s.q s.interior, hRoot]
    with n hMom hRoot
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
  have hq4 : replicaMoment x.D q W 4 ≤ fourth_cap s := hq 4 (by norm_num) (by simpa using hRoot)
  simpa only [hW] using hq4

private theorem mass_le_one_of_map {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {D : Trial} {p : Z → Level} (hp : Measurable p) (h : μ.map p ≤ freeMeasure D) :
    μ.real univ ≤ 1 := by
  have h' := Moving.subprob h
  simpa only [measureReal_def, Measure.map_apply hp MeasurableSet.univ, preimage_univ] using h'

private theorem panel_charge_bound {Z : Type} [MeasurableSpace Z] {s : ShortScope} {n : ℕ}
    {x : ShortCase s n} (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    {a : ℕ} (c : ShortPanel (u.len w) a) {R : ShortRoute (u.len w)} (hR : R ∈ c.rs)
    (hLive : c.live R) {i j : ℕ} (hi : i ∈ Finset.range a) (hj : j ∈ Finset.range a)
    (hi₀ : ¬c.charged R i) (hj₀ : ¬c.charged R j) (b : Bool) (z : Z) {C : ℝ}
    (hC : 0 ≤ C) (hW : 0 < x.W)
    (hDomain : u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (hOld : jointExpect x.D f.ht.1 (jointTree (u.upper w b z))
      (fun y => (u.centered f w z y)^4) ≤ C)
    (hPast : ∀ r, replicaMoment x.D (u.past w z r) x.W 4 ≤ C)
    (hCurrent : replicaMoment x.D (u.p w.length b z) x.W 4 ≤ C) (σ : Times) :
    |u.charge f w c R b i j z σ| ≤ C*x.W^3 := by
  let t := u.upper w b z
  let T := c.tree R t σ
  by_cases hL : c.legal R t σ
  · have ho : T.forward 0 := Sites.forward 0 _ (panel_forward c hR hDomain hL)
    have hG := panel_old_marginal f.ht.1 c hR t σ ho (fun y => (u.centered f w z y)^4)
    have hPair {e : ℕ} (he : e ∈ Finset.range a) (he₀ : ¬c.charged R e) :
        T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
          (fun y => |markedFluctuation x.D e T y / x.W|^4) ≤ C := by
      rw [panel_pair_moment f.ht.1 c hR hLive he t σ ho x.W]
      obtain ⟨r,hr⟩ | hr := panel_tag_level c hR hLive he he₀ t σ
      · rw [← hr]
        exact hPast r
      · rw [hr]
        exact hCurrent
    simp only [ShortRun.charge, ← show t = u.upper w b z from rfl, hL, ite_true]
    exact named_young_bound f.ht.1 (u.centered f w z) i j T hW
      (hG.trans_le hOld) (hPair hi hi₀) (hPair hj hj₀)
  · simp only [ShortRun.charge, ← show t = u.upper w b z from rfl, hL, ite_false, abs_zero]
    positivity

private theorem young_cost {Z : Type} [MeasurableSpace Z] {s : ShortScope} {n : ℕ}
    {x : ShortCase s n} (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x) (w : Word)
    {a k : ℕ} (ha : a ≤ k) (hC : fourth_cap s ≤ Sides.price w.length k)
    (hMom : ∀ᵐ q ∂x.η₀, replicaMoment x.D q x.W 4 ≤ fourth_cap s)
    (hLocal : u.Local f w a) : u.Young f w k false := by
  obtain ⟨hMarks,hStage,_,hG,_,hOld⟩ := hLocal
  obtain ⟨hActive,_,hPastMeas,_,_⟩ := hMarks
  obtain ⟨hUpper,_,hDom⟩ := hStage
  obtain ⟨B,hCaps⟩ := hu.caps
  let _ : IsFiniteMeasure u.ζ := hu.finite
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  let _ := freeMeasure_finite_reserve x.D
  have hFree : x.η₀ ≤ freeMeasure x.D :=
    x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  have hW : 0 < x.W := by
    change 0 < UpperFlank.width (radius x.D.N) x.A
    unfold UpperFlank.width
    have hA : 0 < x.A := zero_lt_one.trans_le x.one
    positivity [radius_pos x.D.positiveSize]
  have hPrice : Sides.price w.length a ≤ Sides.price w.length k :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ ha)
  have hPast : ∀ᵐ z ∂u.χ, ∀ r, replicaMoment x.D (u.past w z r) x.W 4 ≤ fourth_cap s := by
    apply ae_all_iff.mpr
    intro r
    have hζ := rankHistory_marginal hu.growth.rankMeas hu.growth.rankDom hu.growth.markDom (hActive r)
    exact ae_of_ae_map (hPastMeas r).aemeasurable (hMom.filter_mono (ae_mono (hζ.trans hCaps.sub)))
  intro p _ c R hMixed i hi hi₀ j hj _ hj₀ b
  have hj' : ¬c.charged R j := fun h => Bool.false_ne_true (hj₀.mp h)
  have hPmeas := (hUpper b).1
  have hPdom := (hUpper b).2.trans hCaps.sub
  have hCurrent := ae_of_ae_map hPmeas.aemeasurable (hMom.filter_mono (ae_mono hPdom))
  have ht : Measurable (u.upper w b) := (measurable_pi_iff.mpr hPastMeas).prodMk hPmeas
  have hDomain : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) :=
    hDom.mono (fun _ hz => hz.2.2.2.2.2.2.2 b)
  let C := Sides.price w.length k*x.W^3
  have hC₀ : 0 ≤ C := mul_nonneg (Sides.price_pos _ _).le (pow_nonneg hW.le _)
  have hB : ∀ᵐ z ∂u.χ, ‖integrateSlots (freeMeasure x.D)
      (u.charge f w c R b i j z) R.freeSlots id‖ ≤ C := by
    filter_upwards [hDomain, hOld b, hPast, hCurrent] with z hd hg hp hc
    have hb (σ : Times) : ‖u.charge f w c R b i j z σ‖ ≤ C := by
      rw [Real.norm_eq_abs]
      exact panel_charge_bound u f w c hMixed.1 hMixed.2.1 hi hj hi₀ hj' b z
        (Sides.price_pos _ _).le hW hd (hg.1.trans hPrice) (fun r => (hp r).trans hC) (hc.trans hC) σ
    exact (integrateSlots_norm_le _ _ _ hC₀ hb _).trans
      (mul_le_of_le_one_left hC₀ (pow_le_one₀ measureReal_nonneg (Moving.subprob le_rfl)))
  refine ⟨Integrable.of_bound (charge_aestronglyMeasurable u f w c hMixed.1 b i j ht hDomain hG)
    C hB, ?_⟩
  have hχ := mass_le_one_of_map hPmeas (hPdom.trans hFree)
  have hb := norm_integral_le_of_norm_le_const (μ := u.χ) (f := fun z =>
    |integrateSlots (freeMeasure x.D) (u.charge f w c R b i j z) R.freeSlots id|) (by
      filter_upwards [hB] with z hz
      simpa only [Real.norm_eq_abs, abs_abs] using hz)
  change listAbs u.χ _ ≤ C
  unfold listAbs
  exact ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb)).trans
    (mul_le_of_le_one_right hC₀ hχ)

public theorem ShortLocalYoung : SKSharp.ShortLocalYoungStatement := by
  unfold ShortLocalYoungStatement ShortThen
  intro Z _ s a
  obtain ⟨K,hK⟩ := exists_nat_ge (fourth_cap s)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop K] with k ha hk
  filter_upwards [trimmed_fourth s] with n hMom
  intro x _ u hu f w _ hP
  have hC : fourth_cap s ≤ Sides.price w.length k :=
    hK.trans (Sides.Small.of_nat (d := w.length) (hk.trans
      (Nat.le_mul_of_pos_right k (Nat.succ_pos _)))).2
  exact young_cost u hu f w ha hC (hMom x) hP

end

end SKSharp.Short.Proofs
