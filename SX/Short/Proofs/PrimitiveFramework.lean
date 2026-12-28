module
public import SX.Short.Statements.PrimitiveExpansion

namespace SKSharp.Short.Proofs

open SKSharp.Heat.Placement
open SKSharp.Primitive (Row Order)

private abbrev SP08Name (j : ℕ) := SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)

private theorem sp08_retime_comb {X : Type} (σ : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel)
    (x y : X) (p : SKSharp.Heat.ClockLevel) (b : Observations X) :
    (combTree x y p b).retimeClocks σ =
      combTree x y (σ p) (b.map fun z => (σ z.1, z.2.1, z.2.2)) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    simp only [comb_cons, List.map_cons, SKSharp.Heat.CompactTree.retimeClocks,
      SKSharp.Heat.CompactForest.retimeClocks, SKSharp.Heat.CompactTree.twig, ih]

private theorem sp08_comb_fst {X : Type} (x y : X) (p p' : SKSharp.Heat.ClockLevel) :
    ∀ (b b' : Observations X), combTree x y p b = combTree x y p' b' →
      b.map Prod.fst = b'.map Prod.fst := by
  intro b
  induction b with
  | nil =>
    intro b' h
    cases b' with
    | nil => rfl
    | cons z b' =>
      have hs := congrArg SKSharp.Heat.CompactTree.size h
      simp only [comb_size, List.length_nil, List.length_cons] at hs
      omega
  | cons z b ih =>
    intro b' h
    obtain ⟨q, c, d⟩ := z
    cases b' with
    | nil =>
      have hs := congrArg SKSharp.Heat.CompactTree.size h
      simp only [comb_size, List.length_nil, List.length_cons] at hs
      omega
    | cons z' b' =>
      obtain ⟨q', c', d'⟩ := z'
      rw [comb_cons, comb_cons] at h
      obtain ⟨hq, hA⟩ := SKSharp.Heat.CompactTree.fork.inj h
      obtain ⟨-, hB⟩ := SKSharp.Heat.CompactForest.cons.inj hA
      obtain ⟨-, hC⟩ := SKSharp.Heat.CompactForest.cons.inj hB
      obtain ⟨hD, -⟩ := SKSharp.Heat.CompactForest.cons.inj hC
      simp only [List.map_cons]
      rw [hq, ih b' hD]

private theorem sp08_past_fst {j : ℕ} (u : Fin j → SKSharp.Heat.ClockLevel) :
    (SKSharp.jointPast u).map Prod.fst = List.ofFn u := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  rfl

private theorem sp08_fork_mem {j : ℕ} (y : SKSharp.JointTimes j) (q : SKSharp.Heat.ClockLevel) :
    q ∈ (SKSharp.jointTree y).forkNodes ↔ q = y.2 ∨ ∃ i, q = y.1 i := by
  unfold SKSharp.jointTree
  rw [comb_forks, sp08_past_fst, List.mem_ofFn]
  constructor
  · rintro (⟨i, hi⟩ | h)
    · exact Or.inr ⟨i, hi.symm⟩
    · exact Or.inl h
  · rintro (h | ⟨i, h⟩)
    · exact Or.inr h
    · exact Or.inl ⟨i, h.symm⟩

private theorem sp08_cls {j : ℕ} (y : SKSharp.JointTimes j) (q : SKSharp.Heat.ClockLevel)
    (hq : q ∈ insert (0 : SKSharp.Heat.ClockLevel) (SKSharp.jointTree y).forkNodes) :
    q = 0 ∨ q = y.2 ∨ ∃ i, q = y.1 i := by
  rcases Finset.mem_insert.mp hq with h | h
  · exact Or.inl h
  · rcases (sp08_fork_mem y q).mp h with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

private def sp08List {j : ℕ} (y : SKSharp.JointTimes j) : List (SP08Name j) :=
  (SKSharp.jointPast y.1).flatMap (fun z => [z.2.1, z.2.2]) ++
    [Sum.inl (none, false), Sum.inl (none, true)]

private theorem sp08_past_mem {j : ℕ} (y : SKSharp.JointTimes j) (a : SP08Name j)
    (h : a ∈ (SKSharp.jointPast y.1).flatMap (fun z => [z.2.1, z.2.2])) :
    ∃ i c, a = Sum.inl (some i, c) := by
  obtain ⟨z, hz, ha⟩ := List.mem_flatMap.mp h
  unfold SKSharp.jointPast at hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  simp at ha
  rcases ha with rfl | rfl
  · exact ⟨i, false, rfl⟩
  · exact ⟨i, true, rfl⟩

private theorem sp08_past_nodup {j : ℕ} (y : SKSharp.JointTimes j) :
    ((SKSharp.jointPast y.1).flatMap (fun z => [z.2.1, z.2.2])).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun z hz => ?_, ?_⟩
  · unfold SKSharp.jointPast at hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    simp
  · unfold SKSharp.jointPast
    rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    have hne : i ≠ k := ne_of_lt hik
    simp at ha hb
    rcases ha with rfl | rfl <;> simp_all

private theorem sp08_list_nodup {j : ℕ} (y : SKSharp.JointTimes j) : (sp08List y).Nodup := by
  unfold sp08List
  rw [List.nodup_append']
  refine ⟨sp08_past_nodup y, by simp, ?_⟩
  intro a ha hb
  obtain ⟨i, c, rfl⟩ := sp08_past_mem y a ha
  simp at hb

private theorem sp08_list_mem {j : ℕ} (y : SKSharp.JointTimes j) (a : SP08Name j) :
    a ∈ sp08List y ↔ ∃ o, a = Sum.inl o := by
  constructor
  · intro h
    unfold sp08List at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, c, rfl⟩ := sp08_past_mem y a h
      exact ⟨_, rfl⟩
    · simp at h
      rcases h with rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  · rintro ⟨o, rfl⟩
    obtain ⟨p, c⟩ := o
    unfold sp08List
    cases p with
    | none =>
      cases c
      · exact List.mem_append_right _ (by simp)
      · exact List.mem_append_right _ (by simp)
    | some i =>
      have hz : (y.1 i, Sum.inl (some i, false), Sum.inl (some i, true)) ∈
          SKSharp.jointPast y.1 := by
        unfold SKSharp.jointPast
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hz, by cases c <;> simp⟩)

private theorem sp08_empty_mem {j : ℕ} (a : SP08Name j) :
    a ∈ (SKSharp.Heat.Sites.emptyNames (SKSharp.JointName j)).val ↔ ∃ o, a = Sum.inl o := by
  rcases a with o | ⟨i, c⟩
  · exact ⟨fun _ => ⟨o, rfl⟩,
      fun _ => Finset.mem_val.mpr (SKSharp.Heat.MarkedNames.active_original _ o)⟩
  · constructor
    · intro h
      have hm := (SKSharp.Heat.MarkedNames.active_mark (O := SKSharp.JointName j) ∅ i c).mp
        (Finset.mem_val.mp h)
      simp at hm
    · rintro ⟨o, h⟩
      cases h

private theorem sp08_jt_labels {j : ℕ} (y : SKSharp.JointTimes j) :
    (SKSharp.jointTree y).labels = (SKSharp.Heat.Sites.emptyNames (SKSharp.JointName j)).val := by
  have hl : (SKSharp.jointTree y).labels = ((sp08List y : List (SP08Name j)) : Multiset (SP08Name j)) := by
    unfold SKSharp.jointTree sp08List
    rw [comb_labels]
    rfl
  rw [hl]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (sp08_list_nodup y))
    (SKSharp.Heat.Sites.emptyNames (SKSharp.JointName j)).nodup).2 ?_
  intro a
  rw [Multiset.mem_coe, sp08_list_mem, sp08_empty_mem]

private theorem sp08_y_facts {β : ℝ} {r : Row β} {o : Order r}
    (T : SKSharp.Primitive.Template o) :
    (∀ i, T.y.1 i < T.y.2) ∧ (0 : SKSharp.Heat.ClockLevel) < T.y.2 ∧ T.y.2 < 1 ∧
      ∀ i, (0 : SKSharp.Heat.ClockLevel) < T.y.1 i ∧ T.y.1 i < 1 := by
  have hP : (List.ofFn T.y.1 ++ [T.y.2]).Pairwise (· < ·) := T.good.1
  have hI : ∀ q ∈ List.ofFn T.y.1 ++ [T.y.2], q ∈ Set.Ioo (0 : SKSharp.Heat.ClockLevel) 1 :=
    T.good.2
  have hm2 : T.y.2 ∈ List.ofFn T.y.1 ++ [T.y.2] := by simp
  have hmi : ∀ i, T.y.1 i ∈ List.ofFn T.y.1 ++ [T.y.2] := fun i =>
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hmi0 : ∀ i, T.y.1 i ∈ List.ofFn T.y.1 := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  refine ⟨fun i => (List.pairwise_append.mp hP).2.2 _ (hmi0 i) _ (by simp),
    (hI _ hm2).1, (hI _ hm2).2, fun i => ⟨(hI _ (hmi i)).1, (hI _ (hmi i)).2⟩⟩

private theorem sp08_lift_old {β : ℝ} {r : Row β} {o : Order r}
    (T : SKSharp.Primitive.Template o) (x : SKSharp.Primitive.oldTimes o) (i : Fin o.h) :
    T.lift x (T.y.1 i) = x.1 i := by
  have h := T.relabel x
  unfold SKSharp.jointTree at h
  rw [sp08_retime_comb] at h
  have h2 := sp08_comb_fst _ _ _ _ _ _ h
  simp only [SKSharp.jointPast, List.map_ofFn] at h2
  exact congrFun (List.ofFn_injective h2) i

private theorem sp08_same {β : ℝ} {r : Row β} {o : Order r}
    (T : SKSharp.Primitive.Template o) (x : SKSharp.Primitive.oldTimes o)
    (t : SKSharp.Heat.ClockLevel) (hx0 : 0 < x.2) (hlt : ∀ i, x.1 i < x.2) (hxt : x.2 ≤ t) :
    SKSharp.Heat.Placement.SameOrder (T.lift x) (Function.update (T.lift x) T.y.2 t)
      (insert (0 : SKSharp.Heat.ClockLevel) (SKSharp.jointTree T.y).forkNodes) := by
  obtain ⟨hyl, hy0, -, -⟩ := sp08_y_facts T
  have key : ∀ q ∈ insert (0 : SKSharp.Heat.ClockLevel) (SKSharp.jointTree T.y).forkNodes,
      (T.lift x q = x.2 ∧ Function.update (T.lift x) T.y.2 t q = t) ∨
      (Function.update (T.lift x) T.y.2 t q = T.lift x q ∧ T.lift x q < x.2) := by
    intro q hq
    rcases sp08_cls T.y q hq with rfl | rfl | ⟨i, rfl⟩
    · right
      refine ⟨Function.update_of_ne hy0.ne _ _, ?_⟩
      rw [T.root x]
      exact hx0
    · left
      exact ⟨T.pivot x, by simp⟩
    · right
      refine ⟨Function.update_of_ne (hyl i).ne _ _, ?_⟩
      rw [sp08_lift_old T x i]
      exact hlt i
  intro q hq r hr
  rcases key q hq with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases key r hr with ⟨b1, b2⟩ | ⟨b1, b2⟩
  ·
    rw [a1, a2, b1, b2]
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  ·
    rw [a1, a2, b1]
    exact ⟨fun h => absurd (lt_trans h b2) (lt_irrefl _),
      fun h => absurd (lt_of_lt_of_le (lt_trans h b2) hxt) (lt_irrefl _)⟩
  ·
    rw [a1, b2, b1]
    exact ⟨fun _ => lt_of_lt_of_le a2 hxt, fun _ => a2⟩
  ·
    rw [a1, b1]

private theorem sp08_shiftAt {β : ℝ} {r : Row β} {o : Order r}
    (T : SKSharp.Primitive.Template o) (x : SKSharp.Primitive.oldTimes o)
    (t lo hi : SKSharp.Heat.ClockLevel)
    (hx : SKSharp.Primitive.strict o x) (hw : SKSharp.shortFreshWindow x t lo hi) :
    ShiftAt 0 T.y.2 (SKSharp.jointTree T.y) (T.lift x) t lo hi := by
  have hP : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·) := hx.1
  have hI : ∀ q ∈ List.ofFn x.1 ++ [x.2], q ∈ Set.Ioo (0 : SKSharp.Heat.ClockLevel) 1 := hx.2
  have hmem : ∀ i, x.1 i ∈ List.ofFn x.1 ++ [x.2] := fun i =>
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hmem2 : x.2 ∈ List.ofFn x.1 ++ [x.2] := by simp
  have hmem0 : ∀ i, x.1 i ∈ List.ofFn x.1 := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have hlt : ∀ i, x.1 i < x.2 := fun i =>
    (List.pairwise_append.mp hP).2.2 _ (hmem0 i) _ (by simp)
  have hx0 : 0 < x.2 := (hI _ hmem2).1
  have hlo2 : lo ≤ x.2 := (hw.2.1 _ hmem2).2
  have hlo1 : ∀ i, lo ≤ x.1 i := fun i => (hw.2.1 _ (hmem i)).2
  have hxt : x.2 ≤ t := hw.2.2.1
  have ht1 : t ≤ hi := hw.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact T.root x
  · rw [T.relabel x]
    unfold SKSharp.jointTree
    rw [comb_order, sp08_past_fst]
    exact List.pairwise_cons.mpr ⟨fun b hb => (hI b hb).1, hP⟩
  · exact sp08_same T x t hx0 hlt hxt
  · rw [T.pivot x]
    exact hxt
  · intro q hq
    rcases (sp08_fork_mem T.y q).mp hq with rfl | ⟨i, rfl⟩
    · rw [T.pivot x]
      exact ⟨hlo2, hxt.trans ht1⟩
    · rw [sp08_lift_old T x i]
      exact ⟨hlo1 i, (hlt i).le.trans (hxt.trans ht1)⟩
  · exact ⟨hlo2.trans hxt, ht1⟩

private theorem sp08_motion {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : SKSharp.Primitive.Template o) (d : SKSharp.Primitive.Family o Z) (hS : d.Strict) :
    SKSharp.Heat.Placement.ShiftMotion 0 T.y.2 (SKSharp.jointTree T.y) d.χ (T.lift ∘ d.x)
      d.t d.lo d.hi d.e := by
  have hS1 : ∀ᵐ z ∂d.χ, SKSharp.Primitive.strict o (d.x z) := hS.1
  obtain ⟨-, hy0, hy1, hyI⟩ := sp08_y_facts T
  refine ⟨?_, ?_, ?_, ?_, T.mlift.comp d.mx, d.mt, d.ml, d.mh, ?_, d.occ⟩
  · intro h
    rcases (sp08_fork_mem T.y 0).mp h with h' | ⟨i, h'⟩
    · exact hy0.ne h'
    · exact (hyI i).1.ne h'
  · exact zero_ne_one
  · exact (sp08_fork_mem T.y _).mpr (Or.inl rfl)
  · intro h
    rcases (sp08_fork_mem T.y 1).mp h with h' | ⟨i, h'⟩
    · exact hy1.ne h'.symm
    · exact (hyI i).2.ne h'.symm
  · filter_upwards [hS1, d.good] with z hz hg
    exact sp08_shiftAt T (d.x z) (d.t z) (d.lo z) (d.hi z) hz hg.1

private theorem sp08_names {β : ℝ} {r : Row β} {o : Order r}
    (T : SKSharp.Primitive.Template o) (R : SKSharp.Primitive.RouteOn o)
    (hR : R ∈ T.choices) : SKSharp.Primitive.namesOK o R := by
  have h1 : T.tree.labels = (SKSharp.Heat.Sites.emptyNames (SKSharp.JointName o.h)).val :=
    sp08_jt_labels T.y
  show R.tree.labels =
    (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName o.h) (SKSharp.Primitive.marksA o)).val
  rw [route_names hR, h1, T.tagsL]
  exact SKSharp.Heat.MarkedNames.tags_labels (SKSharp.Primitive.marksA o)

public theorem PrimitiveFramework : SKSharp.Primitive.FrameworkStatement := by
  intro β r o Z _ T d hS R hR
  unfold SKSharp.Primitive.Framework
  exact ⟨hS, sp08_motion T d hS, hR, sp08_names T R (List.mem_filter.mp hR).1⟩

end SKSharp.Short.Proofs
