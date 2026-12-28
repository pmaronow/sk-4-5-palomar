module
public import SX.Short.Statements.ShiftWindows

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.CompactShape Heat.CompactTree Heat.Cubic Heat.MarkedNames
open Heat.Placement Heat.Sites Heat.Spine Cavity Scalar Thermal UpperFlank BudgetScale
open History SKSharp.Path
open scoped Classical

noncomputable section

set_option maxHeartbeats 600000

private def clockLE (old : Finset Level) (σ : Times) (a b : Level) : Prop :=
  if a ∈ old ∧ b ∈ old then σ a ≤ σ b else σ a < σ b

mutual
  private def edgesOrdered {X : Type} (rel : Level → Level → Prop)
      (a : Level) : CompactTree X → Prop
    | .leaf _ => True
    | .fork b P => rel a b ∧ forestEdgesOrdered rel b P

  private def forestEdgesOrdered {X : Type} (rel : Level → Level → Prop)
      (a : Level) : CompactForest X → Prop
    | .nil => True
    | .cons T P => edgesOrdered rel a T ∧ forestEdgesOrdered rel a P
end

private theorem clockLE_weak {old : Finset Level} {σ : Times} {a b : Level}
    (h : clockLE old σ a b) : σ a ≤ σ b := by
  unfold clockLE at h
  split at h
  · exact h
  · exact h.le

private theorem clockLE_of_lt (old : Finset Level) {σ : Times} {a b : Level}
    (h : σ a < σ b) : clockLE old σ a b := by
  unfold clockLE
  split
  · exact h.le
  · exact h

mutual
  private theorem edges_imp {X : Type} (T : CompactTree X) (a : Level)
      {f g : Level → Level → Prop}
      (h : ∀ p ∈ insert a T.forkNodes, ∀ q ∈ T.forkNodes, f p q → g p q)
      (ht : edgesOrdered f a T) : edgesOrdered g a T := by
    cases T with
    | leaf => trivial
    | fork b P =>
      exact ⟨h a (Finset.mem_insert_self ..) b (Finset.mem_insert_self ..) ht.1,
        forest_edges_imp P b (fun p hp q hq =>
          h p (Finset.mem_insert_of_mem (by simpa only [forkNodes] using hp))
            q (Finset.mem_insert_of_mem hq)) ht.2⟩
  termination_by structural T

  private theorem forest_edges_imp {X : Type} (P : CompactForest X) (a : Level)
      {f g : Level → Level → Prop}
      (h : ∀ p ∈ insert a (forestForkNodes P), ∀ q ∈ forestForkNodes P, f p q → g p q)
      (ht : forestEdgesOrdered f a P) : forestEdgesOrdered g a P := by
    cases P with
    | nil => trivial
    | cons T P =>
      refine ⟨edges_imp T a (fun p hp q hq => h p ?_ q (Finset.mem_union_left _ hq)) ht.1,
        forest_edges_imp P a (fun p hp q hq => h p ?_ q (Finset.mem_union_right _ hq)) ht.2⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · exact Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · exact Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hp)
  termination_by structural P
end

mutual
  private theorem weak_edges {X : Type} (T : CompactTree X) (a : Level) (σ : Times) :
      edgesOrdered (fun p q => σ p ≤ σ q) a T ↔
        Deletion.Ordered (σ a) (T.retimeClocks σ) := by
    cases T with
    | leaf => rfl
    | fork q P => exact and_congr Iff.rfl (weak_forest_edges P q σ)
  termination_by structural T

  private theorem weak_forest_edges {X : Type} (P : CompactForest X) (a : Level) (σ : Times) :
      forestEdgesOrdered (fun p q => σ p ≤ σ q) a P ↔
        Deletion.OrderedForest (σ a) (P.retimeClocks σ) := by
    cases P with
    | nil => rfl
    | cons T P => exact and_congr (weak_edges T a σ) (weak_forest_edges P a σ)
  termination_by structural P
end

mutual
  private theorem strict_edges {X : Type} (T : CompactTree X) (a : Level) (σ : Times) :
      edgesOrdered (fun p q => σ p < σ q) a T ↔ StrictAt (σ a) (T.retimeClocks σ) := by
    cases T with
    | leaf => exact iff_true_intro (strict_leaf ..) |> Iff.symm
    | fork q P =>
      rw [CompactTree.retimeClocks, strict_fork]
      exact and_congr Iff.rfl (strict_forest_edges P q σ)
  termination_by structural T

  private theorem strict_forest_edges {X : Type} (P : CompactForest X) (a : Level) (σ : Times) :
      forestEdgesOrdered (fun p q => σ p < σ q) a P ↔
        orderedForest (σ a) (P.retimeClocks σ) := by
    cases P with
    | nil => rfl
    | cons T P =>
      rw [CompactForest.retimeClocks, ordered_cons]
      exact and_congr (strict_edges T a σ) (strict_forest_edges P a σ)
  termination_by structural P
end

private theorem old_edges {X : Type} {T : CompactTree X} {a : Level}
    {old : Finset Level} {σ : Times} (hOld : insert a T.forkNodes ⊆ old)
    (h : Deletion.Ordered (σ a) (T.retimeClocks σ)) : edgesOrdered (clockLE old σ) a T :=
  edges_imp T a (fun p hp q hq hle => by
    simpa only [clockLE, hOld hp, hOld (Finset.mem_insert_of_mem hq), and_self, ite_true]
      using hle) ((weak_edges T a σ).mpr h)

private theorem fresh_edges {X : Type} {T : CompactTree X} {a : Level}
    {old : Finset Level} {σ : Times} (hFresh : ∀ q ∈ T.forkNodes, q ∉ old) :
    edgesOrdered (clockLE old σ) a T ↔ StrictAt (σ a) (T.retimeClocks σ) := by
  rw [← strict_edges]
  exact ⟨edges_imp T a (fun p _ q hq h => by
      simpa only [clockLE, hFresh q hq, and_false, ite_false] using h),
    edges_imp T a (fun _ _ _ _ => clockLE_of_lt old)⟩

mutual
  private theorem insert_edges {X : Type} (old : Finset Level) (σ : Times)
      (x : X) (u a : Level) (T : CompactTree X) (hu : u ∉ old)
      {e : Step (CompactTree X)} (he : e ∈ steps x u a T) :
      edgesOrdered (clockLE old σ) a e.result ↔
        edgesOrdered (clockLE old σ) a T ∧ e.draw.Allows σ := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp [edgesOrdered, Draw.Allows]
      · simp only [branchAt, twig, edgesOrdered, forestEdgesOrdered, clockLE, hu,
          and_false, ite_false, Draw.Allows, Draw.domain, mem_Ioc, true_and, and_true]
        exact ⟨fun h => ⟨h, le_top⟩, And.left⟩
    | fork p P =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with ⟨e, he, rfl⟩ | rfl | rfl
      · simp only [Step.map, edgesOrdered, insert_forest_edges old σ x u p P hu he, and_assoc]
      · simp only [twig, edgesOrdered, forestEdgesOrdered, Draw.Allows, true_and, and_true]
      · have hleft : clockLE old σ a u ↔ σ a < σ u := by simp [clockLE, hu]
        have hright : clockLE old σ u p ↔ σ u < σ p := by simp [clockLE, hu]
        simp only [branchAt, twig, edgesOrdered, forestEdgesOrdered, hleft, hright,
          Draw.Allows, Draw.domain, mem_Ioo, and_true]
        constructor
        · rintro ⟨ha, hp, hP⟩
          exact ⟨⟨clockLE_of_lt old (ha.trans hp), hP⟩, ha, hp⟩
        · rintro ⟨⟨_, hP⟩, ha, hp⟩
          exact ⟨ha, hp, hP⟩
  termination_by structural T

  private theorem insert_forest_edges {X : Type} (old : Finset Level) (σ : Times)
      (x : X) (u a : Level) (P : CompactForest X) (hu : u ∉ old)
      {e : Step (CompactForest X)} (he : e ∈ forestSteps x u a P) :
      forestEdgesOrdered (clockLE old σ) a e.result ↔
        forestEdgesOrdered (clockLE old σ) a P ∧ e.draw.Allows σ := by
    cases P with
    | nil => simp [forestSteps] at he
    | cons T P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at he
      rcases he with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · simp only [Step.map, forestEdgesOrdered, insert_edges old σ x u a T hu he]
        tauto
      · simp only [Step.map, forestEdgesOrdered, insert_forest_edges old σ x u a P hu he,
          and_assoc]
  termination_by structural P
end

private theorem route_edges {X : Type} (old : Finset Level) (σ : Times)
    {a : Level} {L : List (X × Level)} {T : CompactTree X} {R : Route X}
    (hR : R ∈ routes a L T) (ht : ∀ j ∈ L, j.2 ∉ old) :
    edgesOrdered (clockLE old σ) a R.tree ↔
      edgesOrdered (clockLE old σ) a T ∧ R.allowed σ := by
  induction L generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hR
    subst R
    simp [Route.allowed]
  | cons j L ih =>
    obtain ⟨x,u⟩ := j
    rw [routes] at hR
    obtain ⟨e,he,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    simp only [Route.cons, ih hr (fun j hj => ht j (List.mem_cons_of_mem _ hj)),
      insert_edges old σ x u a T (ht _ List.mem_cons_self) he, Route.allowed,
      List.forall_mem_cons, and_assoc]

private theorem forest_edges_append {X : Type} (rel : Level → Level → Prop)
    (a : Level) (L M : CompactForest X) :
    forestEdgesOrdered rel a (L.append M) ↔
      forestEdgesOrdered rel a L ∧ forestEdgesOrdered rel a M := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append, forestEdgesOrdered]
  | cons T L _ ih =>
    simp only [CompactForest.append, forestEdgesOrdered, ih, and_assoc]

private theorem edges_indexed {X : Type} (rel : Level → Level → Prop)
    (a : Level) {m : ℕ} (T : Fin m → CompactTree X) :
    forestEdgesOrdered rel a (indexedForest T) ↔ ∀ j, edgesOrdered rel a (T j) := by
  induction m with
  | zero => simp [indexedForest, forestEdgesOrdered]
  | succ m ih =>
    rw [indexedForest, forestEdgesOrdered, ih, Fin.forall_fin_succ]

private theorem plug_edges {X : Type} (rel : Level → Level → Prop) (S : Spine X)
    (a : Level) (T : CompactTree X) (h : edgesOrdered rel a (S.plug T)) :
    edgesOrdered rel (S.cut a) T := by
  induction S generalizing a with
  | hole => exact h
  | fork q L S M ih =>
    simp only [Spine.plug, edgesOrdered, forest_edges_append, forestEdgesOrdered] at h
    exact ih q h.2.2.1

private theorem plug_edges_update {X : Type} (old : Finset Level) (S : Spine X)
    {J : Set Level} {σ τ : Times} (hEq : ∀ q ∉ J, σ q = τ q)
    (hS : S.avoidsWindow J) (T : CompactTree X)
    (hFill : ∀ a ∉ J, edgesOrdered (clockLE old σ) a T → edgesOrdered (clockLE old τ) a T)
    (a : Level) (ha : a ∉ J) (h : edgesOrdered (clockLE old σ) a (S.plug T)) :
    edgesOrdered (clockLE old τ) a (S.plug T) := by
  induction S generalizing a with
  | hole => exact hFill a ha h
  | fork q L S M ih =>
    obtain ⟨hq, hL, hS, hM⟩ := hS
    have hfix (P : CompactForest X) (hP : P.windowForks J = 0) :
        forestEdgesOrdered (clockLE old σ) q P → forestEdgesOrdered (clockLE old τ) q P := by
      have hnot (b : Level) (hb : b ∈ forestForkNodes P) : b ∉ J := by
        intro hJ
        have hmem := (P.mem_windowForks J b).mpr ⟨hJ,hb⟩
        exact Multiset.notMem_zero _ (hP ▸ hmem)
      apply forest_edges_imp
      intro p hp r hr hpq
      have hp' : p ∉ J := (Finset.mem_insert.mp hp).elim (fun he => he ▸ hq) (hnot p)
      simpa only [clockLE, hEq p hp', hEq r (hnot r hr)] using hpq
    simp only [Spine.plug, edgesOrdered, forest_edges_append, forestEdgesOrdered] at h ⊢
    exact ⟨by simpa only [clockLE, hEq a ha, hEq q hq] using h.1,
      hfix L hL h.2.1, ih hS q hq h.2.2.1, hfix M hM h.2.2.2⟩

private theorem past_stamps {h : ℕ} (v : Fin h → Level) :
    (jointPast v).map Prod.fst = List.ofFn v := by
  rw [jointPast, List.map_ofFn]
  rfl

private theorem panel_forks {h a : ℕ} (c : ShortPanel h a) (q : Level) :
    q ∈ (jointTree (c.v,c.p)).forkNodes ↔ (∃ j, c.v j = q) ∨ q = c.p := by
  unfold jointTree
  rw [comb_forks, past_stamps, List.mem_ofFn]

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
    · obtain rfl := (List.mem_cons.mp hi).resolve_right hi'
      rw [fold_clock_fixed v t L _ _ (fun j hj he => by
        have hji : j = i := hv he
        exact hi' (hji ▸ hj)), Function.update_self]

private theorem fold_clock_update {h : ℕ} (v : Fin h → Level) (t : JointTimes h)
    (L : List (Fin h)) (σ : Times) (q r : Level) (hq : ∀ i ∈ L, q ≠ v i) :
    L.foldl (fun τ i => Function.update τ (v i) (t.1 i)) (Function.update σ q r) =
      Function.update (L.foldl (fun τ i => Function.update τ (v i) (t.1 i)) σ) q r := by
  induction L generalizing σ with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons, List.foldl_cons,
      Function.update_comm (hq _ List.mem_cons_self),
      ih _ (fun j hj => hq _ (List.mem_cons_of_mem _ hj))]

private theorem pivot_interior {h a : ℕ} (c : ShortPanel h a) :
    c.p ∈ Ioo (0 : Level) 1 :=
  c.interior _ (by simp)

private theorem clock_pivot {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ c.p = t.2 := by
  simp only [ShortPanel.clock, Function.update_of_ne (pivot_interior c).2.ne,
    Function.update_of_ne (pivot_interior c).1.ne', Function.update_self]

private theorem clock_zero {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 0 = 0 := by
  simp only [ShortPanel.clock, Function.update_of_ne (show (0 : Level) ≠ 1 from zero_ne_one),
    Function.update_self]

private theorem clock_past {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times)
    (j : Fin h) : c.clock t σ (c.v j) = t.1 j := by
  have hv : Function.Injective c.v := List.nodup_ofFn.mp
    ((List.nodup_append.mp (c.ordered.imp (fun h => ne_of_lt h))).1)
  have hp : c.v j < c.p :=
    (List.pairwise_append.mp c.ordered).2.2 _ (List.mem_ofFn.mpr ⟨j, rfl⟩) _ (by simp)
  have hj := c.interior _ (List.mem_append_left [c.p] (List.mem_ofFn.mpr ⟨j, rfl⟩))
  simp only [ShortPanel.clock, Function.update_of_ne hj.2.ne,
    Function.update_of_ne hj.1.ne', Function.update_of_ne hp.ne]
  exact fold_clock_read c.v t hv _ _ _ (by simp)

private theorem free_stamp {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) {q : Level} (hq : q ∈ R.freeSlots) :
    q ≠ 0 ∧ q ≠ 1 ∧ q ≠ c.p ∧ ∀ j, q ≠ c.v j := by
  have h := freeSlots_disjoint c.valid.fresh hR hq
  refine ⟨fun e => h (Finset.mem_insert.mpr (.inl e)),
    fun e => c.valid.route_top hR (e ▸ hq), ?_, ?_⟩
  · intro e
    exact h (Finset.mem_insert_of_mem ((panel_forks c q).mpr (.inr e)))
  · intro j e
    exact h (Finset.mem_insert_of_mem ((panel_forks c q).mpr (.inl ⟨j,e.symm⟩)))

private theorem clock_free {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times) {q : Level} (hq : q ∈ R.freeSlots) :
    c.clock t σ q = σ q := by
  obtain ⟨h₀,h₁,hp,hv⟩ := free_stamp c hR hq
  simp only [ShortPanel.clock, Function.update_of_ne h₁, Function.update_of_ne h₀,
    Function.update_of_ne hp]
  exact fold_clock_fixed c.v t _ σ q (fun j _ => (hv j).symm)

private theorem clock_update_free {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times) {q : Level} (hq : q ∈ R.freeSlots)
    (r : Level) : c.clock t (Function.update σ q r) = Function.update (c.clock t σ) q r := by
  obtain ⟨h₀,h₁,hp,hv⟩ := free_stamp c hR hq
  simp only [ShortPanel.clock, fold_clock_update c.v t _ σ q r (fun j _ => hv j),
    Function.update_comm (β := fun _ : Level => Level) hp r t.2,
    Function.update_comm (β := fun _ : Level => Level) h₀ r 0,
    Function.update_comm (β := fun _ : Level => Level) h₁ r 1]

private theorem clock_pair {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times) {u v : Level}
    (hu : u ∈ R.freeSlots) (hv : v ∈ R.freeSlots) (q r : Level) :
    c.clock t (pairTimes σ u v q r) = pairTimes (c.clock t σ) u v q r := by
  rw [pairTimes, clock_update_free c hR t _ hv, clock_update_free c hR t _ hu, pairTimes]

private theorem clock_move {h a : ℕ} (c : ShortPanel h a) (p : Fin h → Level)
    (l r : Level) (σ : Times) :
    c.clock (p,r) σ = Function.update (c.clock (p,l) σ) c.p r := by
  funext q
  by_cases hq : q = c.p
  · subst q
    rw [Function.update_self, clock_pivot]
  · simp only [ShortPanel.clock, Function.update_apply, ite_eq_right hq]

private theorem retime_comb {X : Type} (σ : Times) (L : Observations X) :
    (comb L).retimeClocks σ = comb (L.map fun y => (σ y.1,y.2)) := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    obtain ⟨q,b,c⟩ := y
    simp only [comb, List.map_cons, Spine.retimeClocks, CompactForest.retimeClocks,
      retimeTwig, ih]

private theorem retime_past {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (comb (jointPast c.v)).retimeClocks (c.clock t σ) = comb (jointPast t.1) := by
  rw [retime_comb]
  congr 1
  simp only [jointPast, List.map_ofFn, Function.comp_def, clock_past]

private theorem retime_joint {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (jointTree (c.v,c.p)).retimeClocks (c.clock t σ) = jointTree t := by
  change ((comb (jointPast c.v)).plug (scalarPairTree (.inl (none,false)) (.inl (none,true))
      c.p)).retimeClocks _ = _
  rw [Spine.retime_plug, retime_past]
  simp only [jointTree, combTree, Spine.pairChart, scalarPairTree, CompactTree.retimeClocks,
    CompactForest.retimeClocks, retimeTwig, clock_pivot]

private theorem comb_weak {X : Type} (L : Observations X) (x y : X) (a p : Level)
    (h : (a :: (L.map Prod.fst ++ [p])).Pairwise (· ≤ ·)) :
    Deletion.Ordered a (combTree x y p L) := by
  induction L generalizing a with
  | nil => exact ⟨(List.pairwise_cons.mp h).1 p (by simp), trivial, trivial, trivial⟩
  | cons z L ih =>
    obtain ⟨q,b,c⟩ := z
    simp only [List.map_cons, List.cons_append] at h
    exact ⟨(List.pairwise_cons.mp h).1 q (List.mem_cons_self ..), trivial, trivial,
      ih q (List.pairwise_cons.mp h).2, trivial⟩

private abbrev oldStamps {h a : ℕ} (c : ShortPanel h a) : Finset Level :=
  insert 0 (jointTree (c.v,c.p)).forkNodes

private theorem legal_edges {D : Trial} {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) {t : JointTimes h} (ht : t ∈ jointDomain D h (· ≤ ·)) (σ : Times) :
    c.legal R t σ ↔ edgesOrdered (clockLE (oldStamps c) (c.clock t σ)) 0 R.tree := by
  have hbase : Deletion.Ordered 0 (jointTree t) := by
    apply comb_weak
    rw [past_stamps]
    exact List.pairwise_cons.mpr ⟨fun _ _ => bot_le, ht.1⟩
  have hOld : edgesOrdered (clockLE (oldStamps c) (c.clock t σ)) 0
      (jointTree (c.v,c.p)) := by
    refine old_edges (fun _ h => h) ?_
    rw [clock_zero, retime_joint]
    exact hbase
  have hRoute := route_edges (oldStamps c) (c.clock t σ) hR (fun j hj => by
    obtain ⟨ha,hj⟩ := c.valid.fresh.2 j hj
    exact fun h => (Finset.mem_insert.mp h).elim ha hj)
  exact ⟨fun h => hRoute.mpr ⟨hOld,h⟩, fun h => (hRoute.mp h).2⟩

private theorem frame_window {X : Type} {V A : CompactTree X} {p : Level} {a b : X}
    {S : Spine X} {m : ℕ} {T : Fin m → CompactTree X} (hf : Frame V p A a b S T) :
    ((indexedForest T).windowForks univ).Nodup ∧
      Disjoint (outerSlots S) ((indexedForest T).windowForks univ) := by
  have h := hf.levels
  rw [hf.plug, plug_slots, windowForks, ite_eq_left (Set.mem_univ _), Multiset.nodup_add,
    Multiset.nodup_cons] at h
  exact ⟨h.2.1.2, Multiset.disjoint_left.mpr fun {_} hx hy =>
    Multiset.disjoint_left.mp h.2.2 hx (Multiset.mem_cons_of_mem hy)⟩

private theorem frame_arm_window {X : Type} {V A : CompactTree X} {p t : Level} {a b : X}
    {S : Spine X} {m : ℕ} {T : Fin m → CompactTree X} (hf : Frame V p A a b S T)
    {i : Fin m} (ht : t ∈ (T i).forkNodes) : (T i).windowForks {t} = t ::ₘ 0 := by
  obtain ⟨L,M,hcut⟩ := index_cut T i
  have h := (frame_window hf).1
  rw [hcut, CompactForest.windowForks_append, CompactForest.windowForks,
    Multiset.nodup_add, Multiset.nodup_add] at h
  exact unique_slot h.2.1.1 ht

private theorem frame_arm_only {X : Type} {V A : CompactTree X} {p t : Level} {a b : X}
    {S : Spine X} {m : ℕ} {T : Fin m → CompactTree X} (hf : Frame V p A a b S T)
    {i j : Fin m} (ht : t ∈ (T i).forkNodes) (hij : j ≠ i) :
    t ∉ (T j).forkNodes := by
  intro hj
  rcases lt_or_gt_of_ne hij with hji | hij
  · obtain ⟨_,_,_,_,h⟩ := hf.separate hji hj ht
    exact h.tv hj
  · obtain ⟨_,_,_,_,h⟩ := hf.separate hij ht hj
    exact h.tv ht

private theorem frame_spine_avoids {X : Type} {V A : CompactTree X} {p t v : Level} {a b : X}
    {S : Spine X} {m : ℕ} {T : Fin m → CompactTree X} (hf : Frame V p A a b S T)
    {i j : Fin m} (ht : t ∈ (T i).forkNodes) (hv : v ∈ (T j).forkNodes) :
    S.avoidsWindow {t,v} := by
  apply avoids
  intro q hq hS
  apply Multiset.disjoint_left.mp (frame_window hf).2 hS
  apply ((indexedForest T).mem_windowForks _ _).mpr
  refine ⟨Set.mem_univ _, ?_⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact indexed_node T i ht
  · obtain rfl := Set.mem_singleton_iff.mp hq
    exact indexed_node T j hv

section

variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
variable (d : ShortShiftDiagram (u.len w)) (R : ShortRoute (u.len w))
variable (e : d.Fork R)

private theorem short_pivot : d.c.p ∈ (jointTree (d.c.v,d.c.p)).forkNodes :=
  (panel_forks d.c _).mpr (Or.inr rfl)

private theorem arm_clock {t v : Level} (hR : R ∈ d.c.rs)
    (ht : t ∈ R.freeSlots) (hv : v ∈ R.freeSlots)
    (a : JointTimes (u.len w)) (σ : Times) (q p : Level) (j : Fin e.m) :
    (e.T j).retimeClocks (pairTimes (d.c.clock a σ) t v q p) =
      (e.T j).retimeClocks (pairTimes σ t v q p) := by
  rw [← clock_pair d.c hR a σ ht hv]
  exact (e.T j).retime_congr_forkNodes _ _ (fun k hk =>
    clock_free d.c hR a _ (e.frame.slot hR hk))

private theorem arm_edges {t v : Level} (hR : R ∈ d.c.rs)
    (ht : t ∈ R.freeSlots) (hv : v ∈ R.freeSlots)
    (a : JointTimes (u.len w)) (σ : Times) (q p : Level) (j : Fin e.m) :
    edgesOrdered (clockLE (oldStamps d.c) (pairTimes (d.c.clock a σ) t v q p))
      d.c.p (e.T j) ↔ StrictAt a.2 ((e.T j).retimeClocks (pairTimes σ t v q p)) := by
  have hF (k : Level) (hk : k ∈ (e.T j).forkNodes) : k ∉ oldStamps d.c :=
    freeSlots_disjoint d.c.valid.fresh hR (e.frame.slot hR hk)
  have hpv : pairTimes (d.c.clock a σ) t v q p d.c.p = a.2 :=
    (pairTimes.fixed (free_stamp d.c hR ht).2.2.1.symm (free_stamp d.c hR hv).2.2.1.symm
      _ q p).trans (clock_pivot d.c a σ)
  rw [fresh_edges hF, arm_clock u w d R e hR ht hv, hpv]

private theorem legal_arm {t v : Level} (hR : R ∈ d.c.rs)
    (ht : t ∈ R.freeSlots) (hv : v ∈ R.freeSlots)
    (a : JointTimes (u.len w)) (ha : a ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (σ : Times) (q p : Level) (h : d.c.legal R a (pairTimes σ t v q p))
    (j : Fin e.m) : StrictAt a.2 ((e.T j).retimeClocks (pairTimes σ t v q p)) := by
  have hE := (legal_edges d.c hR ha _).mp h
  rw [clock_pair d.c hR a σ ht hv, e.frame.plug] at hE
  have hC := plug_edges _ e.S 0 _ hE
  exact (arm_edges u w d R e hR ht hv a σ q p j).mp ((edges_indexed _ _ e.T).mp hC.2 j)

private theorem legal_after_pair {t v : Level} {i j : Fin e.m} (hR : R ∈ d.c.rs)
    (hti : t ∈ (e.T i).forkNodes) (hvj : v ∈ (e.T j).forkNodes)
    (a : JointTimes (u.len w)) (ha : a ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (σ : Times) (q₀ p₀ q p : Level) (h : d.c.legal R a (pairTimes σ t v q₀ p₀))
    (hT : StrictAt a.2 ((e.T i).retimeClocks (pairTimes σ t v q p)))
    (hV : StrictAt a.2 ((e.T j).retimeClocks (pairTimes σ t v q p))) :
    d.c.legal R a (pairTimes σ t v q p) := by
  have ht := e.frame.slot hR hti
  have hv := e.frame.slot hR hvj
  have hE := (legal_edges d.c hR ha _).mp h
  apply (legal_edges d.c hR ha _).mpr
  rw [clock_pair d.c hR a σ ht hv, e.frame.plug] at hE ⊢
  let γ := d.c.clock a σ
  have fix (k : Level) (hk : k ∉ ({t,v} : Set Level)) :
      pairTimes γ t v q₀ p₀ k = pairTimes γ t v q p k := by
    have ht' : k ≠ t := fun he => hk (Or.inl he)
    have hv' : k ≠ v := fun he => hk (Or.inr he)
    rw [pairTimes.fixed ht' hv', pairTimes.fixed ht' hv']
  have h0 : (0 : Level) ∉ ({t,v} : Set Level) := by
    rintro (h | h)
    · exact (free_stamp d.c hR ht).1 h.symm
    · exact (free_stamp d.c hR hv).1 h.symm
  have hpivot : d.c.p ∉ ({t,v} : Set Level) := by
    rintro (h | h)
    · exact (free_stamp d.c hR ht).2.2.1 h.symm
    · exact (free_stamp d.c hR hv).2.2.1 h.symm
  refine plug_edges_update _ e.S fix (frame_spine_avoids e.frame hti hvj) _ ?_ 0 h0 hE
  intro k hk hF
  simp only [edgesOrdered, edges_indexed] at hF ⊢
  refine ⟨by simpa only [clockLE, fix k hk, fix d.c.p hpivot] using hF.1, fun l => ?_⟩
  by_cases hli : l = i
  · subst l
    exact (arm_edges u w d R e hR ht hv a σ q p i).mpr hT
  by_cases hlj : l = j
  · subst l
    exact (arm_edges u w d R e hR ht hv a σ q p j).mpr hV
  have hOff (b : Level) (hb : b ∈ (e.T l).forkNodes) : b ∉ ({t,v} : Set Level) := by
    rintro (rfl | rfl)
    · exact frame_arm_only e.frame hti hli hb
    · exact frame_arm_only e.frame hvj hlj hb
  refine edges_imp _ _ (fun p hp r hr hpr => ?_) (hF.2 l)
  have hp' : p ∉ ({t,v} : Set Level) :=
    (Finset.mem_insert.mp hp).elim (fun he => he ▸ hpivot) (hOff p)
  simpa only [clockLE, fix p hp', fix r (hOff r hr)] using hpr

private theorem strict_lower {X : Type} {T : CompactTree X} {a b : Level}
    (hab : a ≤ b) (h : StrictAt b T) : StrictAt a T :=
  ⟨fun q cs he => hab.trans_lt (h.1 q cs he), h.2⟩

private theorem left_arm_domain {X : Type} (T : CompactTree X) {v : Level}
    (hv : v ∉ T.forkNodes) (a : Level) (σ : Times) (t q p : Level) :
    StrictAt a (T.retimeClocks (pairTimes σ t v q p)) ↔ q ∈ domain a T σ t := by
  rw [pairTimes, update_old _ _ hv]
  rfl

private theorem right_arm_domain {X : Type} (T : CompactTree X) {t v : Level}
    (ht : t ∉ T.forkNodes) (hne : t ≠ v) (a : Level) (σ : Times) (q p : Level) :
    StrictAt a (T.retimeClocks (pairTimes σ t v q p)) ↔ p ∈ domain a T σ v := by
  rw [pairTimes, Function.update_comm hne, update_old _ _ ht]
  rfl

private theorem outside_pair {t v : Level} {i j : Fin e.m} (hR : R ∈ d.c.rs) (hij : i ≠ j)
    (hti : t ∈ (e.T i).forkNodes) (hvj : v ∈ (e.T j).forkNodes) (hne : t ≠ v)
    (z : Z) (hz : u.lo w z ≤ u.hi w z)
    (ha : ∀ b, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (σ : Times) (q₀ p₀ : Level) (h : u.outside w d.c R z (pairTimes σ t v q₀ p₀))
    (q p : Level) :
    u.outside w d.c R z (pairTimes σ t v q p) ↔
      q ∈ domain (u.hi w z) (e.T i) σ t ∧ p ∈ domain (u.hi w z) (e.T j) σ v := by
  have hl := left_arm_domain (e.T i) (frame_arm_only e.frame hvj hij) (u.hi w z) σ t q p
  have hr := right_arm_domain (e.T j) (frame_arm_only e.frame hti hij.symm) hne (u.hi w z) σ q p
  constructor
  · intro he
    exact ⟨hl.mp (legal_arm u w d R e hR (e.frame.slot hR hti) (e.frame.slot hR hvj)
        _ (ha true) σ q p (he.2 true) i),
      hr.mp (legal_arm u w d R e hR (e.frame.slot hR hti) (e.frame.slot hR hvj)
        _ (ha true) σ q p (he.2 true) j)⟩
  · rintro ⟨hq,hp⟩
    have hqa := strict_node (Function.update σ t q) (u.hi w z) (e.T i) hq hti
    have hpa := strict_node (Function.update σ v p) (u.hi w z) (e.T j) hp hvj
    rw [Function.update_self] at hqa hpa
    refine ⟨?_, fun b => ?_⟩
    · rintro ⟨k,hk,hkw⟩
      have hku : k ≠ t := by
        rintro rfl
        exact hqa.not_ge ((pairTimes.left hne σ q p) ▸ hkw.2)
      have hkv : k ≠ v := by
        rintro rfl
        exact hpa.not_ge ((pairTimes.right σ q p) ▸ hkw.2)
      exact h.1 ⟨k,hk,(pairTimes.fixed hku hkv σ q₀ p₀).symm ▸
        ((pairTimes.fixed hku hkv σ q p) ▸ hkw)⟩
    · have hb : (u.upper w b z).2 ≤ u.hi w z := by
        cases b
        · exact hz
        · exact le_rfl
      exact legal_after_pair u w d R e hR hti hvj _ (ha b) σ q₀ p₀ q p (h.2 b)
        (strict_lower hb (hl.mpr hq)) (strict_lower hb (hr.mpr hp))

end

private theorem weak_pair_moment {O : Type} (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {m : ℕ} (S : Spine (Name O)) (T : Fin m → CompactTree (Name O)) {a b : Level}
    (hab : a ≤ b) (hA : Deletion.Ordered 0 (physicalFork S a T))
    (hB : Deletion.Ordered 0 (physicalFork S b T))
    (hn : (physicalFork S a T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    {i j : ℕ} {r s : Fin m} (h : BothInside T i j r s)
    (hr : (T r).orderedForks) (hs : (T s).orderedForks) :
    productMoment D ht G {i,j} (physicalFork S b T) -
        productMoment D ht G {i,j} (physicalFork S a T) =
      laterCovariance D hN ht a b (fun ω => rawPrefixRead D S G ω) (internalTime (T r) i)
        (internalTime (T s) j) := by
  have hA' := S.ordered_plug_split 0 (.fork a (indexedForest T)) hA
  have hB' := S.ordered_plug_split 0 (.fork b (indexedForest T)) hB
  have hS := (scalarSpineOrdered_iff S 0).mp hA'.1
  have hcut : S.cut 0 ≤ a := hA'.2.1
  have hChild (k : Fin m) : (T k).forward a :=
    Sites.forward a (T k) (weakIndexed_child T a hA'.2.2 k)
  have hChild' (k : Fin m) : (T k).forward b :=
    Sites.forward b (T k) (weakIndexed_child T b hB'.2.2 k)
  have hclock (q : Level) (hq : q ∈ ({a,b} : Finset Level)) :
      (physicalFork S q T).forward 0 := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Sites.forward 0 _ hA
    · obtain rfl := Finset.mem_singleton.mp hq
      exact Sites.forward 0 _ hB
  have hn' : (physicalFork S b T).labels.Nodup := by
    simpa only [physicalFork, plug_labels, CompactTree.labels] using hn
  let F := sitePairPayoff D (physicalFork S a T)
  have hsame (k : ℕ) (hk : k ∈ ({i,j} : Labels)) :
      sitePairPayoff D (physicalFork S b T) k = F k := by
    obtain ⟨l,hl⟩ := h.mark_mem hk
    dsimp only [F]
    rw [inside_test D hn' hl, inside_test D hn hl]
  let E := S.labels.toFinset
  have hSupport (v w : Name O → Configuration D.N) (he : ∀ z ∈ E, v z = w z) :
      (G ∘ old) v = (G ∘ old) w := hG v w (fun z hz => he z (Multiset.mem_toFinset.mpr hz))
  have hForest := forest_nodup hn
  have hI : @insert ℕ (Finset ℕ) (@Finset.instInsert ℕ
      (fun i j => Classical.propDecidable (i = j))) i {j} = ({i,j} : Labels) := by
    ext k
    simp
  have hdiff := forkPairValue_active D ht S hS hcut hab T hChild hChild' hn hclock i j
    markLeft markRight F (G ∘ old) E hSupport (fun _ hz => Multiset.mem_toFinset.mp hz)
    (by rw [hI]; exact h.members) (by rw [hI]; exact h.compatible hForest) (h.used hForest)
  dsimp only at hdiff
  rw [hI] at hdiff
  have hread : productMoment D ht G {i,j} (physicalFork S b T) =
      forkPairValue D ht S b T {i,j} markLeft markRight F (G ∘ old) := by
    unfold productMoment forkPairValue
    congr 1
    funext v
    apply congrArg (G (old v) * ·)
    exact Finset.prod_congr rfl (fun k hk => by rw [← sitePairPayoff_marked D, hsame k hk])
  rw [hread]
  change _ - forkPairValue D ht S a T {i,j} markLeft markRight F (G ∘ old) = _
  rw [hdiff]
  have hR := laterArmDelta D hN ht hab S T r (hChild' r) hr (child_nodup hForest r) hForest
    h.left.distinct h.left.first h.left.second h.left.split
  have hL := laterArmDelta D hN ht hab S T s (hChild' s) hs (child_nodup hForest s) hForest
    h.right.distinct h.right.first h.right.second h.right.split
  exact twoValue_path D hS hcut G F
    (by simpa only [F,inside_test D hn h.left] using hR)
    (by simpa only [F,inside_test D hn h.right] using hL)

private def priorNames (h : ℕ) : Finset (JointName h) :=
  (Finset.univ.erase (none,false)).erase (none,true)

private theorem prior_test {D : Trial} {h : ℕ} {G : JointTest h D.N}
    (hG : shortTieIgnores D G) : PriorTest (none,false) (none,true) (priorNames h) G := by
  refine ⟨by simp [priorNames], by simp [priorNames], fun v w he => ?_⟩
  exact hG v w (fun a ha hb => he a (by simp [priorNames,ha,hb]))

section

variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
variable (d : ShortShiftDiagram (u.len w)) (R : ShortRoute (u.len w))
variable (e : d.Fork R)

private theorem legal_order {h a : ℕ} (c : ShortPanel h a) {A : ShortRoute h}
    (hR : A ∈ c.rs) {t : JointTimes h} (ht : t ∈ jointDomain x.D h (· ≤ ·))
    {σ : Times} (h : c.legal A t σ) : Deletion.Ordered 0 (c.tree A t σ) := by
  have hE := (legal_edges c hR ht σ).mp h
  have hO := (weak_edges A.tree 0 (c.clock t σ)).mp
    (edges_imp A.tree 0 (fun _ _ _ _ => clockLE_weak) hE)
  rw [clock_zero] at hO
  exact hO

private theorem trial_size (f : ShortFrame x) : 2 ≤ x.D.N := by
  rw [f.size]
  have := f.hm
  omega

private theorem pair_tree {t v : Level} {i j : Fin e.m} (hR : R ∈ d.c.rs)
    (hti : t ∈ (e.T i).forkNodes) (hvj : v ∈ (e.T j).forkNodes)
    (z : Z) (σ : Times) (q p : Level) (b : Bool) :
    d.c.tree R (u.upper w b z) (pairTimes σ t v q p) =
      physicalFork (u.sides w d R e z σ) (u.p w.length b z)
        (fun k => (e.T k).retimeClocks (pairTimes (d.c.clock (u.upper w false z) σ) t v q p)) := by
  let γ := d.c.clock (u.upper w false z) σ
  have ht := e.frame.slot hR hti
  have hv := e.frame.slot hR hvj
  obtain ⟨hl,hr⟩ := e.frame.pair_move (short_pivot u w d)
    (frame_spine_avoids e.frame hti hvj) (free_stamp d.c hR ht).2.2.1.symm
    (free_stamp d.c hR hv).2.2.1.symm γ q p (u.hi w z)
  unfold ShortPanel.tree
  rw [clock_pair d.c hR _ σ ht hv]
  cases b
  · change R.tree.retimeClocks (pairTimes γ t v q p) = _
    rw [hl]
    rw [show γ d.c.p = u.lo w z from clock_pivot d.c _ σ]
    rfl
  · rw [show d.c.clock (u.upper w true z) σ =
        Function.update γ d.c.p (u.hi w z) from clock_move d.c _ _ _ _]
    exact hr

private theorem pair_prefix {t v : Level} {i j : Fin e.m} (hR : R ∈ d.c.rs)
    (hti : t ∈ (e.T i).forkNodes) (hvj : v ∈ (e.T j).forkNodes)
    (z : Z) (hG : shortTieIgnores x.D (u.centered f w z))
    (ha : u.upper w false z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (σ : Times) (q p : Level) (h : u.outside w d.c R z (pairTimes σ t v q p)) :
    u.Prefix f w z (u.sides w d R e z σ) := by
  have hOrder := legal_order (x := x) d.c hR ha (h.2 false)
  rw [pair_tree u w d R e hR hti hvj z σ q p false] at hOrder
  have hSide := ((Spine.clockOrdered_plug _ _ _).mp (Sites.forward 0 _ hOrder)).2.1
  have hPrior := prior_test hG
  have hAbs : PriorTest (none,false) (none,true) (priorNames (u.len w))
      (fun y => |u.centered f w z y|) :=
    ⟨hPrior.left,hPrior.right,fun v w h => congrArg abs (hPrior.supported v w h)⟩
  have hRead := d.c.valid.read x.D f.ht.1 hR e.frame hAbs hSide
  rw [retime_past d.c (u.upper w false z) σ] at hRead
  exact hRead

private theorem frozen_pair {t v : Level} {i j : Fin e.m} (hR : R ∈ d.c.rs)
    (hti : t ∈ (e.T i).forkNodes) (hvj : v ∈ (e.T j).forkNodes) (hne : t ≠ v)
    (hInside : BothInside e.T d.i d.j i j)
    (ht : internalTime (e.T i) d.i = t) (hv : internalTime (e.T j) d.j = v)
    (z : Z) (hz : u.lo w z ≤ u.hi w z)
    (ha : ∀ b, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (hG : shortTieIgnores x.D (u.centered f w z))
    (σ : Times) (q p : Level) (h : u.outside w d.c R z (pairTimes σ t v q p)) :
    u.frozen f w d.c R z (pairTimes σ t v q p) =
      u.scalar f w d.c R true z (pairTimes σ t v q p) *
        laterCovariance x.D (trial_size f) f.ht.1 (u.lo w z) (u.hi w z)
          (fun ω => rawPrefixRead x.D (u.sides w d R e z σ) (u.centered f w z) ω) q p := by
  let γ := d.c.clock (u.upper w false z) σ
  let C (k : Fin e.m) := (e.T k).retimeClocks (pairTimes γ t v q p)
  let S := u.sides w d R e z σ
  have hlo := pair_tree u w d R e hR hti hvj z σ q p false
  have hhi := pair_tree u w d R e hR hti hvj z σ q p true
  have hA := legal_order (x := x) d.c hR (ha false) (h.2 false)
  have hB := legal_order (x := x) d.c hR (ha true) (h.2 true)
  rw [hlo] at hA
  rw [hhi] at hB
  have hn : (physicalFork S (u.lo w z) C).labels.Nodup := by
    rw [← hlo]
    change ((R.tree.retimeClocks _).labels).Nodup
    rw [CompactTree.retime_labels]
    exact e.frame.names
  have hPrior := prior_test hG
  have hSide : SideTest x.D S (u.centered f w z) :=
    hPrior.side x.D (d.c.valid.exterior x.D e.frame hPrior γ)
  have hChild (k : Fin e.m) : (C k).orderedForks := by
    have hK := legal_arm u w d R e hR (e.frame.slot hR hti) (e.frame.slot hR hvj)
      _ (ha true) σ q p (h.2 true) k
    unfold C γ
    rw [arm_clock u w d R e hR (e.frame.slot hR hti) (e.frame.slot hR hvj)]
    exact hK.2
  have hq : internalTime (C i) d.i = q := by
    change ((e.T i).retimeClocks (pairTimes γ t v q p)).sharedLevel _ _ = _
    rw [hInside.left.clock, show (e.T i).sharedLevel _ _ = t from ht]
    exact pairTimes.left hne γ q p
  have hp : internalTime (C j) d.j = p := by
    change ((e.T j).retimeClocks (pairTimes γ t v q p)).sharedLevel _ _ = _
    rw [hInside.right.clock, show (e.T j).sharedLevel _ _ = v from hv]
    exact pairTimes.right γ q p
  have hMoment := weak_pair_moment x.D (trial_size f) f.ht.1 S C hz hA hB hn
    (u.centered f w z) hSide (hInside.retime (pairTimes γ t v q p)) (hChild i) (hChild j)
  rw [hq,hp] at hMoment
  unfold ShortRun.frozen
  rw [ite_eq_left h]
  change _ * (productMoment x.D f.ht.1 (u.centered f w z) (Finset.range 2)
      (d.c.tree R (u.upper w true z) (pairTimes σ t v q p)) -
    productMoment x.D f.ht.1 (u.centered f w z) (Finset.range 2)
      (d.c.tree R (u.upper w false z) (pairTimes σ t v q p))) = _
  rw [d.pool, hhi, hlo, hMoment]

end

private theorem pair_integral_zero {ν : Measure Level} {F : Times → ℝ}
    {σ : Times} {t v : Level} (hne : t ≠ v)
    (h : ∀ᵐ p ∂ν, ∀ᵐ q ∂ν, F (pairTimes σ t v q p) = 0) :
    integrateSlots ν F [v,t] σ = 0 := by
  simp only [integrateSlots]
  apply integral_eq_zero_of_ae
  filter_upwards [h] with p hp
  apply integral_eq_zero_of_ae
  filter_upwards [hp] with q hq
  change F (Function.update (Function.update σ v p) t q) = 0
  rw [Function.update_comm hne.symm]
  exact hq

private theorem slot_cut {X : Type} (T : CompactTree X) (σ : Times) (t a : Level) :
    slotLower T σ t a = slotLower T σ t 0 ∨ slotLower T σ t a = a := by
  by_cases h : ∃ P, T = .fork t P
  · exact Or.inr (by simp [slotLower,h])
  · exact Or.inl (by simp [slotLower,h])

section

variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
variable (d : ShortShiftDiagram (u.len w)) (R : ShortRoute (u.len w))
variable (e : d.Fork R)

private theorem upper_in_band (hV : u.Valid) (hStage : u.Stage w) :
    ∀ᵐ z ∂u.χ, x.v ≤ cdf x.D (u.hi w z) := by
  obtain ⟨_,hCap⟩ := hV.caps
  let B : Set Level := {q | x.v ≤ cdf x.D q}
  have hB : MeasurableSet B := measurableSet_le measurable_const
    ((Paper.parisiCDF_monotone x.D.profile.val).measurable.comp measurable_subtype_coe)
  have hη : x.η₀ ≤ (freeMeasure x.D).restrict B :=
    x.geometry.2.2.2.2.2.1.trans (Measure.restrict_mono (fun _ h => h.1.1.2.1) le_rfl)
  have hMap : u.χ.map (u.hi w) ≤ (freeMeasure x.D).restrict B :=
    (hStage.1 true).2.trans (hCap.sub.trans hη)
  exact ae_of_ae_map (hStage.1 true).1.aemeasurable (ae_mono hMap (ae_restrict_mem hB))

private theorem box_at {t v : Level} {r s' : Fin e.m} (hR : R ∈ d.c.rs)
    (hInside : BothInside e.T d.i d.j r s')
    (ht : internalTime (e.T r) d.i = t) (hv : internalTime (e.T s') d.j = v)
    (htm : t ∈ (e.T r).forkNodes) (hvm : v ∈ (e.T s').forkNodes) (hne : t ≠ v)
    (z : Z) (hz : u.lo w z ≤ u.hi w z)
    (ha : ∀ b, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (hG : shortTieIgnores x.D (u.centered f w z))
    (hBand : x.v ≤ cdf x.D (u.hi w z)) (σ : Times) :
    let a := slotLower (e.T r) σ t 0
    let b := slotUpper (e.T r) σ t
    let c := slotLower (e.T s') σ v 0
    let l := slotUpper (e.T s') σ v
    let X := u.piece f w d R z [v,t] σ
    X = 0 ∨ ∃ (S : u.Net w) (i j : Level), u.Prefix f w z S ∧
      u.cutOK w a i b z ∧ u.cutOK w c j l z ∧ u.rectOpen w d R z σ t v i b j l ∧
      ∀ g : Level → Level → ℝ, Measurable (Function.uncurry g) →
        (∀ q ∈ Ioo i b, ∀ p ∈ Ioo j l, g q p = u.scalar f w d.c R true z (pairTimes σ t v q p)) →
        X = Moving.bothLater (trial_size f) f.ht.1 x.future (u.lo w z) (u.hi w z) i b j l g
          (fun ω => rawPrefixRead x.D S (u.centered f w z) ω) := by
  intro a b c l X
  by_cases hOpen : ∃ q p, u.outside w d.c R z (pairTimes σ t v q p)
  · obtain ⟨q₀,p₀,hSeed⟩ := hOpen
    have hSupport := outside_pair u w d R e hR hInside.diff htm hvm hne z hz ha σ q₀ p₀ hSeed
    obtain ⟨hq₀,hp₀⟩ := (hSupport q₀ p₀).mp hSeed
    let i := slotLower (e.T r) σ t (u.hi w z)
    let j := slotLower (e.T s') σ v (u.hi w z)
    have htr := frame_arm_window e.frame htm
    have hvs := frame_arm_window e.frame hvm
    have hWi : Window (domain (u.hi w z) (e.T r) σ t) i b := slot_exact htr ⟨q₀,hq₀⟩
    have hWj : Window (domain (u.hi w z) (e.T s') σ v) j l := slot_exact hvs ⟨p₀,hp₀⟩
    have hi := window_after htr hWi
    have hj := window_after hvs hWj
    have hν (q : Level) : freeMeasure x.D {q} = 0 :=
      trialFree_atomless x.D f.hc.2.2.2.2.1 x.geometry.2.2.1 q
    by_cases hSize : i < b ∧ j < l
    · let S := u.sides w d R e z σ
      have hPrefix : u.Prefix f w z S := pair_prefix u f w d R e hR htm hvm z hG (ha false)
        σ q₀ p₀ hSeed
      refine Or.inr ⟨S,i,j,hPrefix,⟨slot_cut _ σ t _,hi,hSize.1⟩,⟨slot_cut _ σ v _,hj,hSize.2⟩,
        fun q hq p hp => (hSupport q p).mpr ⟨hWi.inside hq,hWj.inside hp⟩, ?_⟩
      intro g _ hg
      have hFuture (q : Level) (hq : u.hi w z ≤ q) :
          q ∈ {p : Level | x.v ≤ cdf x.D p} :=
        hBand.trans (Paper.parisiCDF_monotone x.D.profile.val hq)
      rw [← bothLater_band x.D (trial_size f) f.ht.1 hFuture hi hj]
      unfold Moving.bothLater Moving.mixedIntegral
      apply integrateSlots_pair hne
      filter_upwards [hWj.ae hν, ae_time_ne hν l] with p hp hpl
      filter_upwards [hWi.ae hν, ae_time_ne hν b] with q hq hqb
      have he := (hSupport q p).trans (and_congr (Iff.of_eq hq) (Iff.of_eq hp))
      by_cases hmem : q ∈ Ioc i b ∧ p ∈ Ioc j l
      · rw [ite_eq_left hmem,
          frozen_pair u f w d R e hR htm hvm hne hInside ht hv z hz ha hG σ q p (he.mpr hmem),
          hg q ⟨hmem.1.1,hmem.1.2.lt_of_ne hqb⟩ p ⟨hmem.2.1,hmem.2.2.lt_of_ne hpl⟩]
        rfl
      · rw [ite_eq_right hmem, ShortRun.frozen, ite_eq_right (fun h => hmem (he.mp h))]
    · left
      apply pair_integral_zero hne
      filter_upwards [hWj.ae hν] with p hp
      filter_upwards [hWi.ae hν] with q hq
      rw [ShortRun.frozen]
      apply ite_eq_right
      intro h
      obtain ⟨hQ,hP⟩ := (hSupport q p).mp h
      have hQ' : q ∈ Ioc i b := (Iff.of_eq hq).mp hQ
      have hP' : p ∈ Ioc j l := (Iff.of_eq hp).mp hP
      exact hSize ⟨hQ'.1.trans_le hQ'.2,hP'.1.trans_le hP'.2⟩
  · left
    apply pair_integral_zero hne
    exact .of_forall (fun p => .of_forall (fun q =>
      ite_eq_right (fun h => hOpen ⟨q,p,h⟩)))

private theorem boxes_of_local {a : ℕ} (hV : u.Valid) (hLocal : u.Local f w a) :
    u.Boxes f w := by
  intro d R hR e hBoth
  obtain ⟨r,s,hInside⟩ := hBoth
  let t := internalTime (e.T r) d.i
  let v := internalTime (e.T s) d.j
  have htm : t ∈ (e.T r).forkNodes := frame_slot e.frame hInside.left
  have hvm : v ∈ (e.T s).forkNodes := frame_slot e.frame hInside.right
  have hne : t ≠ v := fun he =>
    frame_arm_only e.frame htm hInside.diff.symm (he.symm ▸ hvm)
  refine ⟨t,e.frame.slot hR.1.1 htm,v,e.frame.slot hR.1.1 hvm,hne,⟨r,s,hInside,rfl,rfl⟩,?_⟩
  have hall : SlotsAE (freeMeasure x.D) (fun _ => True) (R.freeSlots.diff [v,t]) id :=
    SlotsAE.if_invariant _ _ _ trivial (fun _ _ _ _ _ => trivial)
  refine SlotsAE.mono _ _ hall (fun σ _ => ?_)
  refine ⟨slotLower (e.T r) σ t 0,slotUpper (e.T r) σ t,
    slotLower (e.T s) σ v 0,slotUpper (e.T s) σ v,?_⟩
  have hStage := hLocal.2.1
  filter_upwards [hStage.2.2, hLocal.2.2.1, upper_in_band u w hV hStage] with z hz hG hBand
  obtain ⟨_,_,hlo,_,_,_,_,ha⟩ := hz
  exact box_at u f w d R e hR.1.1 hInside rfl rfl htm hvm hne z hlo.le ha
    (hG.2 false).1 hBand σ

end

public theorem ShortShiftBoxes : SKSharp.ShortShiftBoxesStatement := by
  intro Z _ s a
  filter_upwards with k
  filter_upwards with n x hk u hu f w hw hBase
  exact boxes_of_local u f w hu hBase.1

end
end SKSharp.Short.Proofs
