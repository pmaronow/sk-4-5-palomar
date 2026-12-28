module
public import SX.Short.Statements.Weights
import EnergyTrimNamed
import HeatPairTrialMarginal
import HeatCubicEndpointFamily
import HeatCubicSlotCharge
import HeatCubicSlotSum
import HeatCubicSlotFubini
import HeatFarFubini
import PlacementMultiplicity
import ShortMixedStampedRun
import UNearMaskReceipts
import UShortRankFamilyEnergy
import LowerReplicaJoint

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.Placement Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Sites
open Cavity History Thermal UpperFlank
open scoped Classical

noncomputable section

private abbrev prescribed {h : ℕ} (t : JointTimes h) := List.ofFn t.1 ++ [t.2]

private theorem mem_prescribed {h : ℕ} (t : JointTimes h) (q : Level) :
    q ∈ prescribed t ↔ ∃ i, q = ShortPanel.localMark t i := by
  simp only [prescribed, List.mem_append, List.mem_ofFn, List.mem_singleton]
  constructor
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨some i, rfl⟩
    · exact ⟨none, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Or.inr rfl
    | some i => exact Or.inl ⟨i, rfl⟩

private theorem joint_forks {h : ℕ} (t : JointTimes h) (q : Level) :
    q ∈ (jointTree t).forkNodes ↔ q ∈ prescribed t := by
  unfold jointTree
  rw [comb_forks]
  simp [prescribed, jointPast, List.map_ofFn, Function.comp_def]

private theorem fold_clock_at {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h)
    (hi : Function.Injective c.v) (i : Fin h) (l : List (Fin h)) (σ : Times)
    (hm : i ∈ l ∨ σ (c.v i) = t.1 i) :
    (l.foldl (fun τ j => Function.update τ (c.v j) (t.1 j)) σ) (c.v i) = t.1 i := by
  induction l generalizing σ with
  | nil => simpa using hm
  | cons j l ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases h : i = j
    · subst j
      exact Or.inr (Function.update_self _ _ _)
    · rw [Function.update_of_ne (fun he => h (hi he))]
      simpa only [List.mem_cons, h, false_or] using hm

private theorem fold_clock_fixed {h : ℕ} (v : Fin h → Level) (t : JointTimes h)
    (L : List (Fin h)) (σ : Times) (q : Level) (hq : ∀ i ∈ L, v i ≠ q) :
    (L.foldl (fun τ i => Function.update τ (v i) (t.1 i)) σ) q = σ q := by
  induction L generalizing σ with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons, ih _ (fun j hj => hq j (List.mem_cons_of_mem _ hj)),
      Function.update_of_ne (hq _ List.mem_cons_self).symm]

private theorem clock_stamp {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times)
    (i : Option (Fin h)) :
    c.clock t σ (ShortPanel.localMark (c.v, c.p) i) = ShortPanel.localMark t i := by
  have hmem (i : Option (Fin h)) : ShortPanel.localMark (c.v, c.p) i ∈ prescribed (c.v, c.p) :=
    (mem_prescribed _ _).2 ⟨i, rfl⟩
  have hi (i : Option (Fin h)) := c.interior _ (hmem i)
  have hvp (j : Fin h) : c.v j < c.p :=
    (List.pairwise_append.mp c.ordered).2.2 _ (List.mem_ofFn.mpr ⟨j, rfl⟩) _ (by simp)
  have hinj : Function.Injective c.v := by
    have hv := List.pairwise_ofFn.mp (List.pairwise_append.mp c.ordered).1
    intro j k he
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · exact ((hv hjk).ne he).elim
    · exact hjk
    · exact ((hv hjk).ne he.symm).elim
  have h0 : ShortPanel.localMark (c.v, c.p) i ≠ 0 := (hi i).1.ne'
  have h1 : ShortPanel.localMark (c.v, c.p) i ≠ 1 := (hi i).2.ne
  unfold ShortPanel.clock
  rw [Function.update_of_ne h1, Function.update_of_ne h0]
  cases i with
  | none => exact Function.update_self _ _ _
  | some j =>
    change Function.update ((List.finRange h).foldl
      (fun τ i => Function.update τ (c.v i) (t.1 i)) σ : Times) c.p t.2 (c.v j) = t.1 j
    rw [Function.update_of_ne (hvp j).ne]
    exact fold_clock_at c t hinj j _ σ (Or.inl (List.mem_finRange j))

private theorem clock_top {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 1 = 1 := Function.update_self _ _ _

private theorem clock_zero {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 0 = 0 := by
  unfold ShortPanel.clock
  rw [Function.update_of_ne (by norm_num : (0 : ClockLevel) ≠ 1), Function.update_self]

private theorem free_clock {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs)
    {r : Level} (hr : r ∈ R.freeSlots) (t : JointTimes h) (σ : Times) :
    c.clock t σ r = σ r := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hr)
  have h0 : z.2 ≠ 0 := (c.valid.fresh.2 z hz).1
  have hf := (c.valid.fresh.2 z hz).2
  have h1 : z.2 ≠ 1 := c.valid.slots_top z hz
  have hv : ∀ i ∈ List.finRange h, c.v i ≠ z.2 := fun i _ he =>
    hf (he ▸ (joint_forks (c.v, c.p) _).mpr ((mem_prescribed _ _).mpr ⟨some i, rfl⟩))
  have hp : z.2 ≠ c.p := fun he =>
    hf (he ▸ (joint_forks (c.v, c.p) _).mpr ((mem_prescribed _ _).mpr ⟨none, rfl⟩))
  unfold ShortPanel.clock
  rw [Function.update_of_ne h1, Function.update_of_ne h0, Function.update_of_ne hp]
  exact fold_clock_fixed c.v t _ σ _ hv

private theorem comb_weak {X : Type} (x y : X) (p : Level) (γ : Times)
    (l : List (Level × X × X)) (a : Level)
    (h : List.Pairwise (· ≤ ·) (a :: (l.map (γ ∘ Prod.fst) ++ [γ p]))) :
    Deletion.Ordered a ((combTree x y p l).retimeClocks γ) := by
  induction l generalizing a with
  | nil =>
    have hp : a ≤ γ p := by simpa using h
    simp [comb_empty, Scalar.scalarPairTree, CompactTree.retimeClocks,
      CompactForest.retimeClocks, twig, Deletion.Ordered, Deletion.OrderedForest, hp]
  | cons z l ih =>
    obtain ⟨q, c, d⟩ := z
    have hq : a ≤ γ q := (List.pairwise_cons.mp h).1 _ (by simp)
    have hl := (List.pairwise_cons.mp h).2
    rw [comb_cons]
    exact ⟨hq, trivial, trivial, ih (γ q) hl, trivial⟩

mutual
  private theorem step_weak {X : Type} (σ : Times) (x : X) (u a : Level) (T : CompactTree X)
      {S : Step (CompactTree X)} (hS : S ∈ steps x u a T)
      (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (h : S.draw.Allows σ) :
      Deletion.Ordered (σ a) (S.result.retimeClocks σ) := by
    cases T with
    | leaf M =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · trivial
      · have ha : σ a < σ u := (show σ u ∈ Ioc (σ a) 1 from h).1
        exact ⟨ha.le, trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hS
      rcases hS with ⟨S, hS, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, forest_step_weak σ x u p cs hS hT.2 h⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · have ha : σ u ∈ Ioo (σ a) (σ p) := h
        exact ⟨ha.1.le, ⟨ha.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forest_step_weak {X : Type} (σ : Times) (x : X) (u a : Level)
      (cs : CompactForest X) {S : Step (CompactForest X)} (hS : S ∈ forestSteps x u a cs)
      (hT : Deletion.OrderedForest (σ a) (cs.retimeClocks σ)) (h : S.draw.Allows σ) :
      Deletion.OrderedForest (σ a) (S.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hS
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
      · exact ⟨step_weak σ x u a T hS hT.1 h, hT.2⟩
      · exact ⟨hT.1, forest_step_weak σ x u a cs hS hT.2 h⟩
  termination_by structural cs
end

private theorem route_weak {X : Type} (σ : Times) {a : Level} {l : List (X × Level)}
    {T : CompactTree X} {R : Route X} (hR : R ∈ routes a l T)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (h : R.allowed σ) :
    Deletion.Ordered (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T R with
  | nil =>
    obtain rfl : R = ⟨[], T⟩ := by simpa [routes] using hR
    exact hT
  | cons z l ih =>
    obtain ⟨x, u⟩ := z
    rw [routes] at hR
    obtain ⟨S, hS, hRS⟩ := List.mem_flatMap.mp hR
    obtain ⟨R', hR', rfl⟩ := List.mem_map.mp hRS
    exact ih (R := R') hR' (step_weak σ x u a T hS hT (h _ List.mem_cons_self))
      (fun d hd => h d (List.mem_cons_of_mem _ hd))

private theorem panel_ordered {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times)
    (ht : (prescribed t).Pairwise (· ≤ ·)) (hl : c.legal R t σ) :
    Deletion.Ordered 0 (c.tree R t σ) := by
  let γ := c.clock t σ
  have hp : γ c.p = t.2 := clock_stamp c t σ none
  have hv (i : Fin h) : γ (c.v i) = t.1 i := clock_stamp c t σ (some i)
  have he : (jointPast c.v).map (γ ∘ Prod.fst) = List.ofFn t.1 := by
    simp only [jointPast, List.map_ofFn, Function.comp_def, hv]
  have hOld : Deletion.Ordered 0 ((jointTree (c.v, c.p)).retimeClocks γ) :=
    comb_weak _ _ c.p γ _ 0 (by
      rw [he, hp]
      exact List.pairwise_cons.mpr ⟨fun q _ => q.property.1, ht⟩)
  have hz : γ 0 = 0 := clock_zero c t σ
  exact hz ▸ route_weak γ hR (hz.symm ▸ hOld) hl

private theorem uncharged_mark {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (hR : R ∈ c.rs) (hl : c.live R) (i : ℕ) (hi : i ∈ Finset.range a)
    (hn : ¬c.charged R i) :
    ∃ k : Option (Fin h), ∀ t σ,
      (c.tree R t σ).sharedLevel (mark i false) (mark i true) = ShortPanel.localMark t k := by
  have hLabels := c.valid.route_labels hR
  have hm (b : Bool) : mark i b ∈ R.tree.labels := by
    rw [hLabels]
    exact (active_mark _ _ _).2 hi
  let q := R.tree.sharedLevel (mark i false) (mark i true)
  have hq := sharedLevel_mem (hLabels ▸ (active (O := JointName h) (Finset.range a)).nodup)
    (hm false) (hm true) (hl i hi)
  have ho := ((route_has_slot hR q).mp hq).resolve_left (fun h => hn ⟨hi, h⟩)
  obtain ⟨k, hk⟩ := (mem_prescribed (c.v, c.p) q).mp ((joint_forks _ _).mp ho)
  refine ⟨k, fun t σ => ?_⟩
  unfold ShortPanel.tree
  rw [retime_sharedLevel _ (clock_top c t σ)]
  change c.clock t σ q = ShortPanel.localMark t k
  rw [hk, clock_stamp]

private theorem measurable_clock {Z : Type} [MeasurableSpace Z] {h a : ℕ}
    (c : ShortPanel h a) (t : Z → JointTimes h)
    (ht : ∀ i, Measurable (fun z => ShortPanel.localMark (t z) i)) :
    Measurable (fun p : Z × Times => c.clock (t p.1) p.2) := by
  have upd {q : ClockLevel} {v : Z × Times → ClockLevel} {g : Z × Times → Times}
      (hg : Measurable g) (hv : Measurable v) :
      Measurable (fun p => Function.update (g p) q (v p)) :=
    (measurable_update' (a := q)).comp (hg.prodMk hv)
  have fold (l : List (Fin h)) (g : Z × Times → Times) (hg : Measurable g) :
      Measurable (fun p : Z × Times =>
        l.foldl (fun τ i => Function.update τ (c.v i) ((t p.1).1 i)) (g p)) := by
    induction l generalizing g with
    | nil => exact hg
    | cons i l ih => exact ih _ (upd hg ((ht (some i)).comp measurable_fst))
  exact upd (upd (upd (fold _ _ measurable_snd) ((ht none).comp measurable_fst))
    measurable_const) measurable_const

private theorem measurable_allowed {X : Type} (R : Route X) :
    MeasurableSet {γ : Times | R.allowed γ} := by
  have hd (d : Draw) : MeasurableSet {γ : Times | d.Allows γ} := by
    cases d with
    | stay | join => simp [Draw.Allows]
    | birth q a b =>
      exact (Draw.measurableDomain a b).preimage (measurable_id.prodMk (measurable_pi_apply q))
  unfold Route.allowed
  induction R.draws with
  | nil => simp
  | cons d l ih =>
    simp only [List.forall_mem_cons, Set.ofPred_and]
    exact (hd d).inter ih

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
    (hs : ¬T.shareLeaf x y) (F : Path.PairSpin D → ℝ) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun z => F (z x, z y)) =
      ∫ z, F z.2 ∂replicaLaw D (T.sharedLevel x y) := by
  let M : Finset X := {x,y}
  let q := T.sharedLevel x y
  let P := Heat.Spine.pairSlot q x y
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
  have hFork := Heat.Spine.trialNamedEndpoint_pairFork D ht q hxy M hxM hyM F
  rw [Heat.Spine.namedTrialEndpoint, endpointValue] at hFork
  rw [CompactShape.clip_eq _ _ _
    (Heat.Spine.pairSlot_ordered (show (0 : Level) ≤ q from bot_le) x y), mapClocks_id] at hFork
  simpa only [CompactTree.namedEval, P, G, read_mem _ hxM, read_mem _ hyM] using hFork

private theorem power_read {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs) {j : ℕ}
    (hj : j ∈ Finset.range a) (hs : ¬R.tree.shareLeaf (mark j false) (mark j true))
    (t : JointTimes h) (ht : (prescribed t).Pairwise (· ≤ ·)) (σ : Times)
    (hl : c.legal R t σ) (e : ℝ) :
    (c.tree R t σ).namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
      (fun y => |markedFluctuation x.D j (c.tree R t σ) y|^e) =
      x.rMoment e ((c.tree R t σ).sharedLevel (mark j false) (mark j true)) := by
  let T := c.tree R t σ
  have ho : T.forward 0 := Sites.forward 0 _ (panel_ordered c R hR t σ ht hl)
  have hl' : T.labels = (active (O := JointName h) (Finset.range a)).val :=
    (retime_labels _ _).trans (c.valid.route_labels hR)
  have hm (b : Bool) : mark j b ∈ T.labels := by
    rw [hl']
    exact (active_mark _ _ _).mpr hj
  have hs' : ¬T.shareLeaf (mark j false) (mark j true) := by
    simpa only [T, ShortPanel.tree, retime_shareLeaf] using hs
  have he := named_pair_forward f.ht.1 T ho (hl'.symm ▸ (active _).nodup) (mark_distinct j)
    (hm false) (hm true) hs' (fun y =>
      |overlap x.D.N y.1 y.2 - expectedSelfOverlap x.D (T.sharedLevel (mark j false) (mark j true))|^e)
  simpa only [T, markedFluctuation, ite_eq_right hs', atPair, ShortCase.rMoment,
    centeredOverlap] using he

private theorem rmoment_measurable (D : Trial) (hρ : 0 < D.ρ) {e : ℝ} (he : 0 ≤ e) :
    Measurable (fun q : Level => ∫ z, |centeredOverlap D q z|^e ∂replicaLaw D q) := by
  let J := physicalLaw D
  let Ω := Configuration D.N
  let K := terminalKernel D
  let F (q : Level) (σ τ : Ω) := |overlap D.N σ τ-expectedSelfOverlap D q|^e
  let G (q : Level) (z : Sample D) :=
    ∑ σ : Ω, ∑ τ : Ω, jointSpinWeight D q z σ*jointSpinWeight D q z τ*F q σ τ
  have hJ : IsProbabilityMeasure J := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hjoint := jointSpinVersion_of_shiftedRestart shiftedRestartSpinContinuity_of_deps D hρ
  have hG : Measurable (Function.uncurry G) := by
    have hg : Measurable (fun z : Level × Sample D => expectedSelfOverlap D z.1) :=
      (continuous_vectorMeanOverlap _ _ _ _ _).measurable.comp measurable_fst
    have hF (σ τ : Ω) : Measurable (fun z : Level × Sample D => F z.1 σ τ) :=
      (measurable_const.sub hg).abs.pow_const e
    change Measurable (fun z : Level × Sample D =>
      ∑ σ : Ω, ∑ τ : Ω, jointSpinWeight D z.1 z.2 σ*jointSpinWeight D z.1 z.2 τ*F z.1 σ τ)
    exact Finset.measurable_sum _ (fun σ _ => Finset.measurable_sum _ (fun τ _ =>
      ((hjoint.1 σ).mul (hjoint.1 τ)).mul (hF σ τ)))
  have he' (q : Level) :
      (∫ z, |centeredOverlap D q z|^e ∂replicaLaw D q) = ∫ z, G q z ∂J := by
    have hK : IsMarkovKernel (K q) := vectorConditionalTerminalSpinKernel_markov
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    have hP : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    have hI : Integrable (fun z => |centeredOverlap D q z|^e) (replicaLaw D q) :=
      Integrable.of_bound ((centeredOverlap_measurable D q).abs.pow_const e).aestronglyMeasurable
        ((2:ℝ)^e) (.of_forall fun z => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _)
            (by simpa only [Real.norm_eq_abs] using centeredOverlap_bound D q z) he)
    change (∫ z : ForkSample D, |centeredOverlap D q z|^e ∂(J ⊗ₘ (K q ×ₖ K q))) = _
    have hI' : Integrable (fun z : ForkSample D => |centeredOverlap D q z|^e)
        (J ⊗ₘ (K q ×ₖ K q)) := hI
    rw [Measure.integral_compProd (μ:=J) (κ:=K q ×ₖ K q) hI']
    apply integral_congr_ae
    have hw : ∀ᵐ z ∂J, ∀ σ : Ω, jointSpinWeight D q z σ = (K q z).real {σ} :=
      ae_all_iff.mpr (hjoint.2 q)
    filter_upwards [hw] with z hz
    change (∫ y : Ω × Ω, F q y.1 y.2 ∂((K q ×ₖ K q) z)) = G q z
    rw [Kernel.prod_apply,integral_fintype Integrable.of_finite,Fintype.sum_prod_type]
    unfold G
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    rw [← Set.singleton_prod_singleton,measureReal_prod_prod,hz,hz,smul_eq_mul]
  simp_rw [he']
  exact (hG.stronglyMeasurable.integral_prod_right' (ν:=J)).measurable

private theorem rmoment_bound {s : ShortScope} {n : ℕ} (x : ShortCase s n) {e : ℝ}
    (he : 0 ≤ e) (q : Level) : 0 ≤ x.rMoment e q ∧ x.rMoment e q ≤ 2^e := by
  let _ : IsProbabilityMeasure (replicaLaw x.D q) := vectorConditionalReplicaLaw_probability
    x.D.profile.val x.D.β (oldTime x.D) x.D.s (oldTimeBound x.D) q
  unfold ShortCase.rMoment
  refine ⟨integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _, ?_⟩
  have h := integral_mono_of_nonneg (μ := replicaLaw x.D q)
    (f := fun z => |centeredOverlap x.D q z|^e)
    (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) (integrable_const ((2:ℝ)^e))
    (.of_forall fun z => Real.rpow_le_rpow (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using centeredOverlap_bound x.D q z) he)
  simpa only [integral_const, probReal_univ, one_smul] using h

private theorem slot_const (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hm : ν.real univ ≤ 1)
    (L : List ClockLevel) (F : Times → ℝ) {C : ℝ} (hC : 0 ≤ C) (hF0 : ∀ σ, 0 ≤ F σ)
    (hF : ∀ σ, F σ ≤ C) (σ : Times) : integrateSlots ν F L σ ≤ C := by
  have hreg : Regular (fun _ : Times => C) :=
    ⟨measurable_const, C, hC, fun _ => (Real.norm_of_nonneg hC).le⟩
  have h1 := integrateSlots_mono ν L F (fun _ => C) hF0 hreg hF σ
  have h2 := integrateSlots_norm_le ν L (fun _ => C) hC (fun _ => (Real.norm_of_nonneg hC).le) σ
  have h3 : ν.real univ ^ L.length * C ≤ C :=
    mul_le_of_le_one_left hC (pow_le_one₀ measureReal_nonneg hm)
  rw [Real.norm_eq_abs] at h2
  exact h1.trans ((le_abs_self _).trans (h2.trans h3))

private theorem slot_one (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hm : ν.real univ ≤ 1)
    (L : List ClockLevel) (hL : L.Nodup) (q : ClockLevel) (hq : q ∈ L) (g : ClockLevel → ℝ)
    (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C) (hgb : ∀ r, 0 ≤ g r ∧ g r ≤ C)
    (F : Times → ℝ) (hF0 : ∀ σ, 0 ≤ F σ) (hF : ∀ σ, F σ ≤ g (σ q)) :
    integrateSlots ν F L id ≤ ∫ r, g r ∂ν := by
  have hn (r : ClockLevel) : ‖g r‖ ≤ C := by
    rw [Real.norm_of_nonneg (hgb r).1]
    exact (hgb r).2
  have hreg : Regular (fun σ : Times => g (σ q)) :=
    ⟨hg.comp (measurable_pi_apply q), C, hC, fun σ => hn _⟩
  exact (integrateSlots_mono ν L F _ hF0 hreg hF id).trans
    (integrateSlots_pay_slot ν hm L hL q hq g (fun r => (hgb r).1)
      (Integrable.of_bound hg.aestronglyMeasurable C (.of_forall hn)) id)

private theorem slots_aesm {Z : Type} [MeasurableSpace Z] (χ : Measure Z)
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (L : List ClockLevel)
    (F : Z → Times → ℝ) (J : Z × Times → ℝ) (hJ : Measurable J)
    (he : ∀ᵐ z ∂χ, ∀ σ, J (z, σ) = F z σ) :
    AEStronglyMeasurable (fun z => integrateSlots ν (F z) L id) χ := by
  have hm := (measurable_integrateSlots_family ν L J hJ).comp
    (measurable_id.prodMk (measurable_const (a := (id : Times))))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [he] with z hz
  exact congrArg (fun G => integrateSlots ν G L id) (funext hz)

private theorem pay_mark {Z : Type} [MeasurableSpace Z] (χ : Measure Z) (η : Measure Level)
    (I : Z → ℝ) (hI : AEStronglyMeasurable I χ) (m : Z → Level) (hm : Measurable m)
    (hmap : χ.map m ≤ η) (M : Level → ℝ) (hM0 : ∀ q, 0 ≤ M q) {K L : ℝ} (hK : 0 ≤ K)
    (hBill : ShortBill η M L) (hb : ∀ᵐ z ∂χ, 0 ≤ I z ∧ I z ≤ K * M (m z)) :
    Integrable I χ ∧ listAbs χ I ≤ K * L := by
  have hMi : Integrable M (χ.map m) := hBill.1.mono_measure hmap
  have hMm : Integrable (fun z => M (m z)) χ :=
    (integrable_map_measure hMi.aestronglyMeasurable hm.aemeasurable).mp hMi
  have hInt : Integrable I χ := (hMm.const_mul K).mono' hI
    (hb.mono fun z hz => by rw [Real.norm_of_nonneg hz.1]; exact hz.2)
  refine ⟨hInt, ?_⟩
  unfold listAbs
  calc ∫ z, |I z| ∂χ ≤ ∫ z, K * M (m z) ∂χ :=
        integral_mono_ae hInt.abs (hMm.const_mul K)
          (hb.mono fun z hz => by
            show |I z| ≤ K * M (m z)
            rw [abs_of_nonneg hz.1]; exact hz.2)
    _ = K * ∫ q, M q ∂(χ.map m) := by
        rw [integral_const_mul, integral_map hm.aemeasurable hMi.aestronglyMeasurable]
    _ ≤ K * ∫ q, M q ∂η :=
        mul_le_mul_of_nonneg_left (integral_mono_measure hmap (.of_forall hM0) hBill.1) hK
    _ ≤ K * L := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        exact (integral_mono hBill.1 hBill.1.abs (fun q => le_abs_self _)).trans hBill.2

private theorem pay_split {Z : Type} [MeasurableSpace Z] (χ : Measure Z) [IsFiniteMeasure χ]
    (ν : Measure Level) [IsFiniteMeasure ν] (I : Z → ℝ) (hI : AEStronglyMeasurable I χ)
    (S : Level → Z → ℝ) (g : Z → ℝ) (hg : Measurable g) (hgi : Integrable g χ)
    (lo hi : Z → Level) (hlo : Measurable lo) (hhi : Measurable hi)
    (hS : ∀ᵐ z ∂χ, ∀ r, S r z = if r ∈ Icc (lo z) (hi z) then g z else 0)
    (F : Set Level) (hF : MeasurableSet F) (hWin : ∀ᵐ z ∂χ, Icc (lo z) (hi z) ⊆ F)
    (M : Level → ℝ) (hM : Measurable M) {C : ℝ} (hMb : ∀ q, 0 ≤ M q ∧ M q ≤ C)
    {B L : ℝ} (hBill : ∀ r, ShortBill χ (S r) B) (hShell : ShortBill (ν.restrict F) M L)
    (hb : ∀ᵐ z ∂χ, 0 ≤ I z ∧ I z ≤ ∫ r, S r z * M r ∂ν) :
    Integrable I χ ∧ listAbs χ I ≤ B * L := by
  let H : Z × Level → ℝ := fun p => (if p.2 ∈ Icc (lo p.1) (hi p.1) then g p.1 else 0) * M p.2
  have hset : MeasurableSet {p : Z × Level | p.2 ∈ Icc (lo p.1) (hi p.1)} := by
    have h1 : MeasurableSet {p : Z × Level | lo p.1 ≤ p.2} :=
      measurableSet_le (hlo.comp measurable_fst) measurable_snd
    have h2 : MeasurableSet {p : Z × Level | p.2 ≤ hi p.1} :=
      measurableSet_le measurable_snd (hhi.comp measurable_fst)
    exact h1.inter h2
  have hHm : Measurable H :=
    (Measurable.ite hset (hg.comp measurable_fst) measurable_const).mul (hM.comp measurable_snd)
  have hHb (p : Z × Level) : ‖H p‖ ≤ |g p.1| * C := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hMb _).1]
    refine mul_le_mul ?_ (hMb _).2 (hMb _).1 (abs_nonneg _)
    split_ifs
    · exact le_rfl
    · simp
  have hHi : Integrable H (χ.prod ν) :=
    (hgi.abs.mul_prod (integrable_const C)).mono' hHm.aestronglyMeasurable (.of_forall hHb)
  have hG : Integrable (fun z => ∫ r, H (z, r) ∂ν) χ := hHi.integral_prod_left
  have hEq : ∀ᵐ z ∂χ, (∫ r, S r z * M r ∂ν) = ∫ r, H (z, r) ∂ν := by
    filter_upwards [hS] with z hz
    exact integral_congr_ae (.of_forall fun r => by simp only [H, hz r])
  have hInt : Integrable I χ := hG.mono' hI (by
    filter_upwards [hb, hEq] with z hz he
    rw [Real.norm_of_nonneg hz.1, ← he]
    exact hz.2)
  refine ⟨hInt, ?_⟩
  have hMi : Integrable M ν :=
    Integrable.of_bound hM.aestronglyMeasurable C
      (.of_forall fun q => by rw [Real.norm_of_nonneg (hMb q).1]; exact (hMb q).2)
  have hInner (r : Level) : (∫ z, H (z, r) ∂χ) ≤ F.indicator (fun q => B * M q) r := by
    have hc : (∫ z, H (z, r) ∂χ) = (∫ z, S r z ∂χ) * M r := by
      rw [← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [hS] with z hz
      simp only [H, hz r]
    rw [hc]
    by_cases hr : r ∈ F
    · rw [Set.indicator_of_mem hr]
      refine mul_le_mul_of_nonneg_right ?_ (hMb r).1
      exact (integral_mono (hBill r).1 (hBill r).1.abs (fun z => le_abs_self _)).trans
        (hBill r).2
    · rw [Set.indicator_of_notMem hr]
      have h0 : ∀ᵐ z ∂χ, S r z = 0 := by
        filter_upwards [hS, hWin] with z hz hw
        have hn : r ∉ Icc (lo z) (hi z) := fun hm => hr (hw hm)
        rw [hz r]
        simp only [hn, ite_false]
      rw [integral_eq_zero_of_ae h0, zero_mul]
  unfold listAbs
  calc ∫ z, |I z| ∂χ ≤ ∫ z, ∫ r, H (z, r) ∂ν ∂χ := by
        refine integral_mono_ae hInt.abs hG ?_
        filter_upwards [hb, hEq] with z hz he
        rw [abs_of_nonneg hz.1, ← he]
        exact hz.2
    _ = ∫ r, ∫ z, H (z, r) ∂χ ∂ν := integral_integral_swap hHi
    _ ≤ ∫ r, F.indicator (fun q => B * M q) r ∂ν :=
        integral_mono hHi.integral_prod_right ((hMi.const_mul B).indicator hF) hInner
    _ = B * ∫ q, M q ∂(ν.restrict F) := by rw [integral_indicator hF, integral_const_mul]
    _ ≤ B * L := by
        refine mul_le_mul_of_nonneg_left ?_ ?_
        · exact (integral_mono hShell.1 hShell.1.abs (fun q => le_abs_self _)).trans hShell.2
        · exact (listAbs_nonneg _ _).trans (hBill 0).2

private theorem price_ge (m k a : ℕ) (hk : 3*a ≤ k) : 3*(a:ℝ) ≤ Sides.price m k := by
  unfold Sides.price
  have h1 : (k:ℝ) < 2^k := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2:ℝ)^k ≤ 2^(k*(m+1)^2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right k (by positivity))
  have h3 : (3*(a:ℝ)) ≤ k := by exact_mod_cast hk
  linarith

section Run

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]

private abbrev runMark (u : ShortRun x Z) (w : Word) (b : Bool) (i : Option (Fin (u.len w)))
    (z : Z) : Level := ShortPanel.localMark (u.upper w b z) i

private theorem local_marginals (u : ShortRun x Z) (hu : u.Valid) (w : Word)
    (hM : u.Marks w) (hS : u.Stage w) (b : Bool) :
    ∀ i, Measurable (runMark u w b i) ∧ u.χ.map (runMark u w b i) ≤ x.η₀ := by
  let _ : IsFiniteMeasure u.ζ := hu.finite
  obtain ⟨c, hc⟩ := hu.caps
  intro i
  cases i with
  | none => exact ⟨(hS.1 b).1, (hS.1 b).2.trans hc.sub⟩
  | some i =>
    exact ⟨hM.2.2.1 i, (rankHistory_marginal hu.growth.rankMeas hu.growth.rankDom
      hu.growth.markDom (hM.1 i)).trans hc.sub⟩

private theorem power_representative (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (c : ShortPanel (u.len w) 2) {R : ShortRoute (u.len w)} (hR : R ∈ c.rs) (b : Bool) (j : ℕ)
    (ht : ∀ i, Measurable (runMark u w b i)) :
    ∃ P : Z × Times → ℝ, Measurable P ∧ ∀ z, (prescribed (u.upper w b z)).Pairwise (· ≤ ·) →
      ∀ σ, P (z, σ) = u.powerOnly f w c R b j z σ := by
  let e := u.pairExp w
  let γ (p : Z × Times) := c.clock (u.upper w b p.1) p.2
  have hγ : Measurable γ := measurable_clock c (u.upper w b) ht
  let E : EndpointObservable x.D.N (Name (JointName (u.len w))) :=
    fun T q y => |markedFluctuation x.D j (CompactShape.realize T q) (readName T y)|^e
  let Ev := endpointValue (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s id E
  have hE : TreeTestMeasurable (fun _ : Unit => Ev) := by
    apply endpointValue_family_measurable
    intro T y
    let _ := clockBorel T
    let _ := clockSecondCountable T
    have hmean : Continuous (expectedSelfOverlap x.D) :=
      continuous_vectorMeanOverlap x.D.profile.val x.D.β (oldTime x.D) x.D.s (oldTimeBound x.D)
    simp only [E, markedFluctuation, shareLeaf_realize]
    split
    · exact measurable_const
    · exact (measurable_const.sub ((hmean.comp (continuous_sharedLevel _ _ T)).measurable.comp
        measurable_snd)).abs.pow_const e
  have hEv : Measurable (fun p : Z × Times => Ev (R.tree.retimeClocks (γ p))) :=
    (times_family_eval (fun _ : Unit => Ev) hE R.tree).comp
      ((measurable_const (a := ())).prodMk hγ)
  refine ⟨fun p => if c.legal R (u.upper w b p.1) p.2 then Ev (R.tree.retimeClocks (γ p)) else 0,
    Measurable.ite ((measurable_allowed R).preimage hγ) hEv measurable_const, ?_⟩
  intro z hz σ
  simp only [ShortRun.powerOnly]
  split_ifs with hl
  · have ho := Sites.forward 0 _ (panel_ordered c R hR _ σ hz hl)
    change endpointValue (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s id E
      (c.tree R (u.upper w b z) σ) = _
    unfold endpointValue CompactTree.namedEval
    dsimp only
    rw [CompactShape.clip_eq _ _ _ ho, mapClocks_id]
    simp only [E, realize_shapeOf]
    rfl
  · rfl

set_option maxHeartbeats 1000000 in
private theorem run_near (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x) (w : Word)
    (a k : ℕ) (hk : 3*a ≤ k) (hLocal : u.Local f w a) (hMass : u.BothMass w)
    (hShell : u.Shell w a) : u.NearNorm f w k := by
  obtain ⟨hM, hS, _⟩ := hLocal
  intro c R hOff o hAllow j hj hNear b
  obtain ⟨hR, hOffPair⟩ := hOff
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  let ν := freeMeasure x.D
  let _ : IsFiniteMeasure ν := freeMeasure_finite_reserve x.D
  have hνm : ν.real univ ≤ 1 := Moving.subprob le_rfl
  have hL : R.freeSlots.Nodup := freeSlots_unique c.valid.fresh hR
  have hLive : c.live R := fun i hi => (hOffPair i hi).1
  have hs : ¬R.tree.shareLeaf (mark j false) (mark j true) := (hOffPair j hj).1
  have he : u.pairExp w ∈ ({194/65, 8/3} : Finset ℝ) := by
    unfold ShortRun.pairExp
    split <;> simp
  have he0 : 0 ≤ u.pairExp w := by
    unfold ShortRun.pairExp
    split <;> norm_num
  let M := x.rMoment (u.pairExp w)
  have hMm : Measurable M := rmoment_measurable x.D f.ht.1 he0
  have hMb := rmoment_bound x he0
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hA1 : 1 ≤ x.A := x.one
  have hA : 0 < x.A := zero_lt_one.trans_le hA1
  have hv : 0 < x.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA _) x.high
  have hdens : 0 ≤ x.density := mul_nonneg (Real.rpow_nonneg hA.le _) (Real.sqrt_nonneg _)
  have hrad : 0 ≤ x.radiusV := mul_nonneg hr.le (Real.rpow_nonneg (mul_nonneg hA.le hv.le) _)
  let Y := x.v * x.radiusV^(u.pairExp w) * x.A^(1/20:ℝ)
  have hY : 0 ≤ Y := mul_nonneg (mul_nonneg hv.le (Real.rpow_nonneg hrad _))
    (Real.rpow_nonneg hA.le _)
  have hdl : 1 ≤ u.depthLoss w := by
    unfold ShortRun.depthLoss
    have h1 := Real.log_nonneg hA1
    have h2 := Real.log_nonneg (show (1:ℝ) ≤ (u.j:ℝ)+1 by
      linarith [(Nat.cast_nonneg u.j : (0:ℝ) ≤ u.j)])
    have h3 : (0:ℝ) ≤ w.length := Nat.cast_nonneg _
    linarith
  have hP := price_ge w.length k a hk
  have hP0 : 0 ≤ Sides.price w.length k := (Sides.price_pos _ _).le
  have hGoal : u.rateBase w k * x.v * u.pairSize w =
      Sides.price w.length k * x.density * u.depthLoss w * Y := by
    unfold ShortRun.rateBase ShortRun.pairSize
    ring
  have hShellY : (a:ℝ) * x.v * x.radiusV^(u.pairExp w) * x.A^(1/20:ℝ) = a * Y := by ring
  have hMarg := local_marginals u hu w hM hS b
  have hDom : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) :=
    hS.2.2.mono (fun _ hz => hz.2.2.2.2.2.2.2 b)
  have hδ : ∀ᵐ z ∂u.χ, 0 < u.δ w.length z :=
    hS.2.2.mono (fun _ hz => (upperShift_pos hr hA _).trans_le hz.1)
  obtain ⟨P, hPm, hPe⟩ := power_representative u f w c hR b j (fun i => (hMarg i).1)
  have hgA := hMass.1.aestronglyMeasurable
  let g := hgA.mk _
  have hg : Measurable g := hgA.stronglyMeasurable_mk.measurable
  have hge : ∀ᵐ z ∂u.χ, (u.δ w.length z)⁻¹ = g z := hgA.ae_eq_mk
  have hgi : Integrable g u.χ := hMass.1.congr hgA.ae_eq_mk
  have hlo : Measurable (u.p w.length false) := (hS.1 false).1
  have hhi : Measurable (u.p w.length true) := (hS.1 true).1
  obtain ⟨_, hLow, Fc, hFc, hWin, hLowF⟩ := hShell
  have hBill0 := hLow _ he
  have hBillF := hLowF _ he

  let Wt : Z × Times → ℝ := fun p =>
    o.elim x.density (fun r => if p.2 r ∈ u.window w p.1 then g p.1 else 0)
  have hWt : Measurable Wt := by
    cases o with
    | none => exact measurable_const
    | some r =>
      have h1 : MeasurableSet {p : Z × Times | u.p w.length false p.1 ≤ p.2 r} :=
        measurableSet_le (hlo.comp measurable_fst) ((measurable_pi_apply r).comp measurable_snd)
      have h2 : MeasurableSet {p : Z × Times | p.2 r ≤ u.p w.length true p.1} :=
        measurableSet_le ((measurable_pi_apply r).comp measurable_snd) (hhi.comp measurable_fst)
      exact Measurable.ite (h1.inter h2) (hg.comp measurable_fst) measurable_const
  have hWe : ∀ᵐ z ∂u.χ, ∀ σ, Wt (z, σ) = u.Weight w o z σ := by
    filter_upwards [hge] with z hz σ
    cases o with
    | none => rfl
    | some r => simp only [Wt, ShortRun.Weight, Option.elim, ShortRun.splitMass, hz]
  have hI : AEStronglyMeasurable (fun z => integrateSlots ν
      (fun σ => u.Weight w o z σ * u.powerOnly f w c R b j z σ) R.freeSlots id) u.χ :=
    slots_aesm u.χ ν R.freeSlots _ (fun p => Wt p * P p) (hWt.mul hPm) (by
      filter_upwards [hWe, hDom] with z hw hd σ
      rw [hw σ, hPe z hd.1 σ])
  have hPow0 : ∀ z σ, 0 ≤ u.powerOnly f w c R b j z σ := by
    intro z σ
    simp only [ShortRun.powerOnly]
    split_ifs
    · exact integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    · exact le_rfl
  have hPow : ∀ z, (prescribed (u.upper w b z)).Pairwise (· ≤ ·) → ∀ σ,
      u.powerOnly f w c R b j z σ ≤
        M ((c.tree R (u.upper w b z) σ).sharedLevel (mark j false) (mark j true)) := by
    intro z hz σ
    simp only [ShortRun.powerOnly]
    split_ifs with hl
    · exact (power_read f c hR hj hs _ hz σ hl _).le
    · exact (hMb _).1
  have hSplit0 : ∀ z, 0 < u.δ w.length z → ∀ r, 0 ≤ u.splitMass w r z := by
    intro z hz r
    unfold ShortRun.splitMass
    split_ifs
    · exact (inv_pos.mpr hz).le
    · exact le_rfl
  have hSplitle : ∀ z, 0 < u.δ w.length z → ∀ r, u.splitMass w r z ≤ (u.δ w.length z)⁻¹ := by
    intro z hz r
    unfold ShortRun.splitMass
    split_ifs
    · exact le_rfl
    · exact (inv_pos.mpr hz).le
  have hSplitm : ∀ z, Measurable (fun r => u.splitMass w r z) := by
    intro z
    unfold ShortRun.splitMass
    exact Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hW0 : ∀ z, 0 < u.δ w.length z → ∀ σ, 0 ≤ u.Weight w o z σ := by
    intro z hz σ
    cases o with
    | none => exact hdens
    | some r => exact hSplit0 z hz _
  have hF0 : ∀ z, 0 < u.δ w.length z → ∀ σ,
      0 ≤ u.Weight w o z σ * u.powerOnly f w c R b j z σ :=
    fun z hz σ => mul_nonneg (hW0 z hz σ) (hPow0 z σ)
  unfold ShortRun.payAt ShortRun.Cost
  rw [hGoal]
  by_cases hq : R.tree.sharedLevel (mark j false) (mark j true) ∈ R.freeSlots
  ·
    have ho : o = some (R.tree.sharedLevel (mark j false) (mark j true)) := by
      rcases hNear with hn | hn
      · exact absurd ⟨hj, hq⟩ hn
      · exact hn
    subst ho
    set q₀ := R.tree.sharedLevel (mark j false) (mark j true) with hq₀
    have hb : ∀ᵐ z ∂u.χ,
        0 ≤ integrateSlots ν (fun σ => u.Weight w (some q₀) z σ * u.powerOnly f w c R b j z σ)
          R.freeSlots id ∧
        integrateSlots ν (fun σ => u.Weight w (some q₀) z σ * u.powerOnly f w c R b j z σ)
          R.freeSlots id ≤ ∫ r, u.splitMass w r z * M r ∂ν := by
      filter_upwards [hδ, hDom] with z hz hd
      refine ⟨integrateSlots_nonneg ν _ _ (hF0 z hz) id, ?_⟩
      refine slot_one ν hνm R.freeSlots hL q₀ hq (fun r => u.splitMass w r z * M r)
        ((hSplitm z).mul hMm) (C := (u.δ w.length z)⁻¹ * 2^(u.pairExp w))
        (mul_nonneg (inv_pos.mpr hz).le (Real.rpow_nonneg (by norm_num) _))
        (fun r => ⟨mul_nonneg (hSplit0 z hz r) (hMb r).1,
          mul_le_mul (hSplitle z hz r) (hMb r).2 (hMb r).1 (inv_pos.mpr hz).le⟩)
        _ (hF0 z hz) (fun σ => ?_)
      have hsh : (c.tree R (u.upper w b z) σ).sharedLevel (mark j false) (mark j true) = σ q₀ := by
        unfold ShortPanel.tree
        rw [retime_sharedLevel _ (clock_top c _ σ), free_clock c hR hq]
      have hp := hPow z hd.1 σ
      rw [hsh] at hp
      exact mul_le_mul_of_nonneg_left hp (hSplit0 z hz _)
    have hSe : ∀ᵐ z ∂u.χ, ∀ r, u.splitMass w r z =
        if r ∈ Icc (u.p w.length false z) (u.p w.length true z) then g z else 0 := by
      filter_upwards [hge] with z hz r
      simp only [ShortRun.splitMass, hz]
    have hcost := pay_split u.χ ν _ hI (fun r z => u.splitMass w r z) g hg hgi
      (u.p w.length false) (u.p w.length true) hlo hhi hSe Fc hFc hWin M hMm hMb
      (fun r => hMass.2.2 r) hBillF hb
    refine ⟨hcost.1, hcost.2.trans ?_⟩
    rw [hShellY]
    calc 3 * x.density * u.depthLoss w * (a * Y) = (3 * a) * (x.density * u.depthLoss w * Y) := by
          ring
      _ ≤ Sides.price w.length k * (x.density * u.depthLoss w * Y) :=
          mul_le_mul_of_nonneg_right hP (mul_nonneg (mul_nonneg hdens (by linarith)) hY)
      _ = _ := by ring
  ·
    obtain ⟨i, hi⟩ := uncharged_mark c R hR hLive j hj (fun h => hq h.2)
    have hPowi : ∀ z, (prescribed (u.upper w b z)).Pairwise (· ≤ ·) → ∀ σ,
        u.powerOnly f w c R b j z σ ≤ M (runMark u w b i z) := by
      intro z hz σ
      have h := hPow z hz σ
      rwa [hi] at h
    have hfin : ∀ {K : ℝ}, K ≤ 2 * x.density →
        K * ((a:ℝ) * x.v * x.radiusV^(u.pairExp w) * x.A^(1/20:ℝ)) ≤
          Sides.price w.length k * x.density * u.depthLoss w * Y := by
      intro K hK
      rw [hShellY]
      have hpd : 2 * (a:ℝ) ≤ Sides.price w.length k * u.depthLoss w := by
        have h1 : Sides.price w.length k ≤ Sides.price w.length k * u.depthLoss w :=
          le_mul_of_one_le_right hP0 hdl
        linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]
      calc K * (a * Y) ≤ (2 * x.density) * (a * Y) :=
            mul_le_mul_of_nonneg_right hK (mul_nonneg (Nat.cast_nonneg a) hY)
        _ = 2 * a * (x.density * Y) := by ring
        _ ≤ (Sides.price w.length k * u.depthLoss w) * (x.density * Y) :=
            mul_le_mul_of_nonneg_right hpd (mul_nonneg hdens hY)
        _ = _ := by ring
    cases o with
    | none =>
      have hb : ∀ᵐ z ∂u.χ,
          0 ≤ integrateSlots ν (fun σ => u.Weight w none z σ * u.powerOnly f w c R b j z σ)
            R.freeSlots id ∧
          integrateSlots ν (fun σ => u.Weight w none z σ * u.powerOnly f w c R b j z σ)
            R.freeSlots id ≤ x.density * M (runMark u w b i z) := by
        filter_upwards [hδ, hDom] with z hz hd
        refine ⟨integrateSlots_nonneg ν _ _ (hF0 z hz) id, ?_⟩
        exact slot_const ν hνm R.freeSlots _ (mul_nonneg hdens (hMb _).1) (hF0 z hz)
          (fun σ => mul_le_mul_of_nonneg_left (hPowi z hd.1 σ) hdens) id
      have hcost := pay_mark u.χ x.η₀ _ hI (runMark u w b i) (hMarg i).1 (hMarg i).2 M
        (fun q => (hMb q).1) hdens hBill0 hb
      exact ⟨hcost.1, hcost.2.trans (hfin (by linarith))⟩
    | some r =>
      have hrL : r ∈ R.freeSlots := hAllow r rfl
      have hb : ∀ᵐ z ∂u.χ,
          0 ≤ integrateSlots ν (fun σ => u.Weight w (some r) z σ * u.powerOnly f w c R b j z σ)
            R.freeSlots id ∧
          integrateSlots ν (fun σ => u.Weight w (some r) z σ * u.powerOnly f w c R b j z σ)
            R.freeSlots id ≤ (2 * x.density) * M (runMark u w b i z) := by
        filter_upwards [hδ, hDom, hMass.2.1] with z hz hd hwin
        refine ⟨integrateSlots_nonneg ν _ _ (hF0 z hz) id, ?_⟩
        have h1 := slot_one ν hνm R.freeSlots hL r hrL
          (fun r' => u.splitMass w r' z * M (runMark u w b i z))
          ((hSplitm z).mul measurable_const) (C := (u.δ w.length z)⁻¹ * 2^(u.pairExp w))
          (mul_nonneg (inv_pos.mpr hz).le (Real.rpow_nonneg (by norm_num) _))
          (fun r' => ⟨mul_nonneg (hSplit0 z hz r') (hMb _).1,
            mul_le_mul (hSplitle z hz r') (hMb _).2 (hMb _).1 (inv_pos.mpr hz).le⟩)
          _ (hF0 z hz) (fun σ => mul_le_mul_of_nonneg_left (hPowi z hd.1 σ) (hSplit0 z hz _))
        have h2 : (∫ r', u.splitMass w r' z * M (runMark u w b i z) ∂ν) =
            ν.real (u.window w z) / u.δ w.length z * M (runMark u w b i z) := by
          rw [integral_mul_const]
          congr 1
          have hind : (fun r' => u.splitMass w r' z) =
              (u.window w z).indicator (fun _ => (u.δ w.length z)⁻¹) := by
            funext r'
            simp only [ShortRun.splitMass, Set.indicator_apply]
          rw [hind, integral_indicator_const _ measurableSet_Icc, smul_eq_mul, div_eq_mul_inv]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hwin (hMb _).1)
      have hcost := pay_mark u.χ x.η₀ _ hI (runMark u w b i) (hMarg i).1 (hMarg i).2 M
        (fun q => (hMb q).1) (mul_nonneg zero_le_two hdens) hBill0 hb
      exact ⟨hcost.1, hcost.2.trans (hfin le_rfl)⟩

end Run

public theorem ShortNearNorm : SKSharp.ShortNearNormStatement := by
  intro Z _ s a
  filter_upwards [eventually_ge_atTop (3*a)] with k hk
  exact .of_forall fun n x _ u hu f w _ h => run_near u hu f w a k hk h.1 h.2.1 h.2.2

end

end SKSharp.Short.Proofs
