module
public import SKUpper.Statements.III.ClassifySignedTermsParts

@[expose] public section
open scoped Classical
namespace SKUpper

private theorem addressFiber_nodup {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (D : Trial)
    (C : ExteriorCollapse p q H J) (t : AddressChoice J.vertices) :
    (addressFiber D C t).Nodup := by
  cases t with
  | inl j =>
      simp only [addressFiber]
      apply List.Nodup.filter
      apply List.Nodup.map
      · intro a b h
        injection h
      · apply List.Nodup.filter
        exact Finset.nodup_toList _
  | inr jw =>
      simp only [addressFiber]
      apply List.Nodup.filter
      apply List.Nodup.map
      · intro a b h
        injection h with he
        exact congrArg Prod.fst he
      · apply List.Nodup.filter
        exact Finset.nodup_toList _

private theorem mem_addressFiber {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (D : Trial)
    (C : ExteriorCollapse p q H J) (t : AddressChoice J.vertices)
    (c : AddressChoice H.vertices) :
    c ∈ addressFiber D C t ↔
      ((legalChoice D H.skeleton c ∧ OffStripChoice (p := p) (q := q) (H := H) D c) ∧
        C.choice c = t) := by
  cases t with
  | inl j =>
      cases c with
      | inl i =>
          simp [addressFiber, ExteriorCollapse.choice, legalChoice, OffStripChoice]
      | inr x =>
          simp [addressFiber, ExteriorCollapse.choice]
  | inr jw =>
      obtain ⟨j, w⟩ := jw
      cases c with
      | inl i =>
          simp [addressFiber, ExteriorCollapse.choice]
      | inr x =>
          obtain ⟨i, w'⟩ := x
          simp [addressFiber, ExteriorCollapse.choice]
          tauto

private theorem exact_oldPair {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (D : Trial)
    (C : ExteriorCollapse p q H J) (i j : Fin l) (h : i ≠ j) :
    (appendFiber D C (.oldPair i j h)).Nodup ∧
      ∀ u, u ∈ appendFiber D C (.oldPair i j h) ↔
        OffStripMove (p := p) (q := q) D H u ∧ C.move u = .oldPair i j h := by
  refine ⟨by simp [appendFiber], fun u => ?_⟩
  cases u with
  | oldPair a b h' =>
      simp only [appendFiber, List.mem_singleton, ExteriorCollapse.move, OffStripMove,
        WithinMove.oldPair.injEq, true_and]
      constructor
      · rintro ⟨rfl, rfl⟩
        simp
      · rintro ⟨rfl, rfl⟩
        simp
  | oldFresh a c => simp [appendFiber, ExteriorCollapse.move]
  | separate b c => simp [appendFiber, ExteriorCollapse.move]
  | same b => simp [appendFiber, ExteriorCollapse.move]
  | branch b w => simp [appendFiber, ExteriorCollapse.move]

private theorem exact_oldFresh {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (D : Trial)
    (C : ExteriorCollapse p q H J) (i : Fin l) (b : AddressChoice J.vertices) :
    (appendFiber D C (.oldFresh i b)).Nodup ∧
      ∀ u, u ∈ appendFiber D C (.oldFresh i b) ↔
        OffStripMove (p := p) (q := q) D H u ∧ C.move u = .oldFresh i b := by
  refine ⟨?_, fun u => ?_⟩
  · simp only [appendFiber]
    apply List.Nodup.map
    · intro x y hxy
      injection hxy
    · exact addressFiber_nodup D C b
  · cases u with
    | oldPair a c h' => simp [appendFiber, ExteriorCollapse.move]
    | oldFresh a c =>
        constructor
        · intro hu
          simp only [appendFiber] at hu
          obtain ⟨x, hx, he⟩ := List.mem_map.1 hu
          injection he with h1 h2
          subst h2
          subst h1
          rw [mem_addressFiber] at hx
          refine ⟨And.intro hx.1.1 hx.1.2, ?_⟩
          simp only [ExteriorCollapse.move, hx.2, Equiv.apply_symm_apply]
        · rintro ⟨hoff, hmove⟩
          simp only [ExteriorCollapse.move] at hmove
          injection hmove with h1 h2
          subst h1
          simp only [appendFiber]
          refine List.mem_map.2 ⟨c, (mem_addressFiber D C b c).2 ⟨?_, h2⟩, ?_⟩
          · exact hoff
          · simp
    | separate a c => simp [appendFiber, ExteriorCollapse.move]
    | same a => simp [appendFiber, ExteriorCollapse.move]
    | branch a w => simp [appendFiber, ExteriorCollapse.move]

private theorem exact_separate {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (D : Trial)
    (C : ExteriorCollapse p q H J) (b c : AddressChoice J.vertices) :
    (appendFiber D C (.separate b c)).Nodup ∧
      ∀ u, u ∈ appendFiber D C (.separate b c) ↔
        OffStripMove (p := p) (q := q) D H u ∧ C.move u = .separate b c := by
  refine ⟨?_, fun u => ?_⟩
  · simp only [appendFiber]
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => List.Nodup.map ?_ (addressFiber_nodup D C c), ?_⟩
    · intro y z hyz
      injection hyz
    · refine List.Pairwise.imp ?_ (addressFiber_nodup D C b)
      exact fun {x y} hne a ha hb => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
        obtain ⟨j', _, he⟩ := List.mem_map.1 hb
        injection he with h1
        exact hne h1.symm
  · cases u with
    | oldPair a d h' => simp [appendFiber, ExteriorCollapse.move]
    | oldFresh a d => simp [appendFiber, ExteriorCollapse.move]
    | separate x y =>
        constructor
        · intro hu
          simp only [appendFiber] at hu
          obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 hu
          obtain ⟨j, hj, he⟩ := List.mem_map.1 hm
          injection he with h1 h2
          subst h1
          subst h2
          rw [mem_addressFiber] at hi hj
          refine ⟨And.intro hi.1.1 (And.intro hj.1.1 (And.intro hi.1.2 hj.1.2)), ?_⟩
          simp only [ExteriorCollapse.move, hi.2, hj.2]
        · rintro ⟨hoff, hmove⟩
          have hoff' : legalChoice D H.skeleton x ∧ legalChoice D H.skeleton y ∧
              OffStripChoice (p := p) (q := q) (H := H) D x ∧
              OffStripChoice (p := p) (q := q) (H := H) D y := hoff
          simp only [ExteriorCollapse.move] at hmove
          injection hmove with h1 h2
          simp only [appendFiber]
          exact List.mem_flatMap.2 ⟨x, (mem_addressFiber D C b x).2
            ⟨⟨hoff'.1, hoff'.2.2.1⟩, h1⟩,
            List.mem_map.2 ⟨y, (mem_addressFiber D C c y).2
              ⟨⟨hoff'.2.1, hoff'.2.2.2⟩, h2⟩, rfl⟩⟩
    | same a => simp [appendFiber, ExteriorCollapse.move]
    | branch a w => simp [appendFiber, ExteriorCollapse.move]

private theorem exact_same {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (D : Trial)
    (C : ExteriorCollapse p q H J) (b : AddressChoice J.vertices) :
    (appendFiber D C (.same b)).Nodup ∧
      ∀ u, u ∈ appendFiber D C (.same b) ↔
        OffStripMove (p := p) (q := q) D H u ∧ C.move u = .same b := by
  refine ⟨?_, fun u => ?_⟩
  · simp only [appendFiber]
    apply List.Nodup.map
    · intro x y hxy
      injection hxy
    · exact addressFiber_nodup D C b
  · cases u with
    | oldPair a d h' => simp [appendFiber, ExteriorCollapse.move]
    | oldFresh a d => simp [appendFiber, ExteriorCollapse.move]
    | separate a d => simp [appendFiber, ExteriorCollapse.move]
    | same x =>
        constructor
        · intro hu
          simp only [appendFiber] at hu
          obtain ⟨a, ha, he⟩ := List.mem_map.1 hu
          injection he with h1
          subst h1
          rw [mem_addressFiber] at ha
          refine ⟨And.intro ha.1.1 ha.1.2, ?_⟩
          simp only [ExteriorCollapse.move, ha.2]
        · rintro ⟨hoff, hmove⟩
          simp only [ExteriorCollapse.move] at hmove
          injection hmove with h1
          simp only [appendFiber]
          refine List.mem_map.2 ⟨x, (mem_addressFiber D C b x).2 ⟨?_, h1⟩, rfl⟩
          exact hoff
    | branch a w => simp [appendFiber, ExteriorCollapse.move]

private theorem exact_branch {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (D : Trial)
    (C : ExteriorCollapse p q H J) (b : AddressChoice J.vertices) (w : ℝ) :
    (appendFiber D C (.branch b w)).Nodup ∧
      ∀ u, u ∈ appendFiber D C (.branch b w) ↔
        OffStripMove (p := p) (q := q) D H u ∧ C.move u = .branch b w := by
  refine ⟨?_, fun u => ?_⟩
  · simp only [appendFiber]
    apply List.Nodup.filter
    apply List.Nodup.map
    · intro x y hxy
      injection hxy
    · exact addressFiber_nodup D C b
  · cases u with
    | oldPair a d h' => simp [appendFiber, ExteriorCollapse.move]
    | oldFresh a d => simp [appendFiber, ExteriorCollapse.move]
    | separate a d => simp [appendFiber, ExteriorCollapse.move]
    | same a => simp [appendFiber, ExteriorCollapse.move]
    | branch x w' =>
        constructor
        · intro hu
          simp only [appendFiber] at hu
          obtain ⟨hm, hoff⟩ := List.mem_filter.1 hu
          obtain ⟨a, ha, he⟩ := List.mem_map.1 hm
          injection he with h1 h2
          subst h1
          subst h2
          rw [mem_addressFiber] at ha
          refine ⟨of_decide_eq_true hoff, ?_⟩
          simp only [ExteriorCollapse.move, ha.2]
        · rintro ⟨hoff, hmove⟩
          simp only [ExteriorCollapse.move] at hmove
          injection hmove with h1 h2
          subst h2
          simp only [appendFiber]
          obtain ⟨hl, ho, -⟩ := (show _ ∧ _ ∧ _ from hoff)
          refine List.mem_filter.2 ⟨List.mem_map.2 ⟨x, (mem_addressFiber D C b x).2
            ⟨⟨hl, ho⟩, h1⟩, rfl⟩, decide_eq_true hoff⟩

private theorem appendFiber_exact {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (D : Trial) (C : ExteriorCollapse p q H J) :
    AppendFiberExact D C := by
  unfold AppendFiberExact
  intro target
  cases target with
  | oldPair i j h => exact exact_oldPair D C i j h
  | oldFresh i b => exact exact_oldFresh D C i b
  | separate b c => exact exact_separate D C b c
  | same b => exact exact_same D C b
  | branch b w => exact exact_branch D C b w

open Set

private def vertexAddress {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) : TreeAddress v := (i, T.level i)

private theorem vertexAddress_legal {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    legalAddress T (vertexAddress T i) := Or.inl rfl

private theorem legal_le_level {v k : ℕ} {T : MarkedSkeleton v k} {a : TreeAddress v}
    (ha : legalAddress T a) : a.2 ≤ T.level a.1 :=
  ha.elim le_of_eq (fun h => h.2.le)

private theorem parent_lt_legal {v k : ℕ} {T : MarkedSkeleton v k} {a : TreeAddress v}
    (ha : legalAddress T a) (hn : a.1 ≠ 0) : T.level (T.parent a.1) < a.2 :=
  ha.elim (fun h => h.symm ▸ (T.parentEarlier a.1 hn).2) And.left

private theorem level_ne_zero {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)}
    (hi : i ≠ 0) : 0 < T.level i :=
  (T.level (T.parent i)).property.1.trans_lt (T.parentEarlier i hi).2

private theorem ascend_add {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (a b : ℕ) : ascend T i (a+b) = ascend T (ascend T i a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T.parent ih

private theorem ascend_zero {v k : ℕ} (T : MarkedSkeleton v k) (n : ℕ) :
    ascend T 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ascend, ih, T.rootParent]

private theorem ascend_eq_zero {v k : ℕ} (T : MarkedSkeleton v k) (n : ℕ)
    (i : Fin (v+1)) (hi : i.val ≤ n) : ascend T i n = 0 := by
  induction n generalizing i with
  | zero =>
      suffices i = 0 by simpa [ascend]
      exact Fin.ext (Nat.eq_zero_of_le_zero hi)
  | succ n ih =>
      by_cases h : i = 0
      · subst i
        exact ascend_zero T _
      · rw [show n + 1 = 1 + n by omega, ascend_add]
        exact ih (T.parent i) (by have := (T.parentEarlier i h).1; omega)

private theorem ancestry_iff {v k : ℕ} {T : MarkedSkeleton v k} {i j : Fin (v+1)} :
    onAncestry T i j ↔ ∃ n, ascend T j n = i := by
  constructor
  · rintro ⟨n, _, h⟩
    exact ⟨n, h⟩
  · rintro ⟨n, hn⟩
    by_cases h : n ≤ v
    · exact ⟨n, h, hn⟩
    · have hz := ascend_eq_zero T n j (by omega)
      exact ⟨v, le_rfl, (ascend_eq_zero T v j (by omega)).trans (hz.symm.trans hn)⟩

private theorem ancestry_root {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    onAncestry T 0 i :=
  ⟨v, le_rfl, ascend_eq_zero T v i (by omega)⟩

private theorem ancestry_refl {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    onAncestry T i i := ⟨0, Nat.zero_le _, rfl⟩

private theorem ancestry_trans {v k : ℕ} {T : MarkedSkeleton v k} {i j m : Fin (v+1)}
    (hij : onAncestry T i j) (hjm : onAncestry T j m) : onAncestry T i m := by
  obtain ⟨n, hn⟩ := ancestry_iff.mp hij
  obtain ⟨o, ho⟩ := ancestry_iff.mp hjm
  exact ancestry_iff.mpr ⟨o+n, by rw [ascend_add, ho, hn]⟩

private theorem ancestry_parent {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    onAncestry T (T.parent i) i := ancestry_iff.mpr ⟨1, rfl⟩

private theorem ancestry_to_parent {v k : ℕ} {T : MarkedSkeleton v k} {i j : Fin (v+1)}
    (h : onAncestry T i j) (hne : i ≠ j) : onAncestry T i (T.parent j) := by
  obtain ⟨n, hn⟩ := ancestry_iff.mp h
  cases n with
  | zero => exact (hne hn.symm).elim
  | succ n =>
      rw [show n + 1 = 1 + n by omega, ascend_add] at hn
      exact ancestry_iff.mpr ⟨n, hn⟩

private theorem ascend_level_le {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (n : ℕ) : T.level (ascend T i n) ≤ T.level i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      change T.level (T.parent (ascend T i n)) ≤ T.level i
      by_cases h : ascend T i n = 0
      · rw [h, T.rootParent, T.rootLevel]
        exact (T.level i).property.1
      · exact ((T.parentEarlier _ h).2).le.trans ih

private theorem ancestry_level_le {v k : ℕ} {T : MarkedSkeleton v k} {i j : Fin (v+1)}
    (h : onAncestry T i j) : T.level i ≤ T.level j := by
  obtain ⟨n, hn⟩ := ancestry_iff.mp h
  rw [← hn]
  exact ascend_level_le T j n

private theorem ancestry_level_lt {v k : ℕ} {T : MarkedSkeleton v k} {i j : Fin (v+1)}
    (h : onAncestry T i j) (hne : i ≠ j) : T.level i < T.level j := by
  have hj : j ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := ancestry_iff.mp h
    exact hne (hn.symm.trans (ascend_zero T n))
  exact (ancestry_level_le (ancestry_to_parent h hne)).trans_lt (T.parentEarlier j hj).2

private theorem ancestry_comparable {v k : ℕ} {T : MarkedSkeleton v k}
    {i j m : Fin (v+1)} (hi : onAncestry T i m) (hj : onAncestry T j m) :
    onAncestry T i j ∨ onAncestry T j i := by
  obtain ⟨n, rfl⟩ := ancestry_iff.mp hi
  obtain ⟨o, rfl⟩ := ancestry_iff.mp hj
  rcases le_total n o with h | h
  · right
    exact ancestry_iff.mpr ⟨o-n, by rw [← ascend_add, Nat.add_sub_of_le h]⟩
  · left
    exact ancestry_iff.mpr ⟨n-o, by rw [← ascend_add, Nat.add_sub_of_le h]⟩

private theorem legal_lt_of_ancestry {v k : ℕ} {T : MarkedSkeleton v k} {a b : TreeAddress v}
    (ha : legalAddress T a) (hb : legalAddress T b)
    (h : onAncestry T a.1 b.1) (hne : a.1 ≠ b.1) : a.2 < b.2 := by
  have hp := ancestry_to_parent h hne
  have hb0 : b.1 ≠ 0 := by
    intro h0
    have hh := ancestry_level_lt h hne
    rw [h0, T.rootLevel] at hh
    exact (not_lt_of_ge (T.level a.1).property.1) hh
  exact (legal_le_level ha).trans_lt ((ancestry_level_le hp).trans_lt (parent_lt_legal hb hb0))

private theorem meet_eq_left {v k : ℕ} {T : MarkedSkeleton v k} {a b : TreeAddress v}
    (ha : legalAddress T a) (hb : legalAddress T b) :
    addressMeet T a b = a.2 ↔ onAncestry T a.1 b.1 ∧ a.2 ≤ b.2 := by
  by_cases he : a.1 = b.1
  · simp [addressMeet, he, ancestry_refl]
  by_cases hab : onAncestry T a.1 b.1
  · simp [addressMeet, he, hab, (legal_lt_of_ancestry ha hb hab he).le]
  by_cases hba : onAncestry T b.1 a.1
  · simp [addressMeet, he, hab, hba, ne_of_lt (legal_lt_of_ancestry hb ha hba (Ne.symm he))]
  let S : Set ℝ := {r | ∃ i, onAncestry T i a.1 ∧ onAncestry T i b.1 ∧ r = (T.level i : ℝ)}
  have hS : S.Nonempty := ⟨(T.level 0 : ℝ), 0, ancestry_root T _, ancestry_root T _, rfl⟩
  have ha0 : a.1 ≠ 0 := fun e => hab (e ▸ ancestry_root T b.1)
  have hbound : ∀ x ∈ S, x ≤ (T.level (T.parent a.1) : ℝ) := by
    rintro x ⟨i, hi, hj, rfl⟩
    exact ancestry_level_le (ancestry_to_parent hi (fun e => hab (e ▸ hj)))
  have hsup := csSup_le hS hbound
  have hnonneg : 0 ≤ sSup S := by
    have hroot : (T.level 0 : ℝ) ∈ S := ⟨0, ancestry_root T _, ancestry_root T _, rfl⟩
    have h := le_csSup ⟨_, hbound⟩ hroot
    rw [T.rootLevel] at h
    exact h
  have hmem : sSup S ∈ Icc (0 : ℝ) 1 :=
    ⟨hnonneg, hsup.trans (T.level (T.parent a.1)).property.2⟩
  have hlt : addressMeet T a b < a.2 := by
    simp only [addressMeet, ite_eq_right he, ite_eq_right hab, ite_eq_right hba]
    change projIcc 0 1 _ (sSup S) < a.2
    rw [projIcc_of_mem _ hmem]
    exact hsup.trans_lt (parent_lt_legal ha ha0)
  simp [hab, hlt.ne]

private theorem keep_level {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (K : KeepsHistory H J) (i : Fin (H.vertices+1)) :
    J.skeleton.level (K.vertex i) = H.skeleton.level i := by
  have h := K.same_time (vertexAddress H.skeleton i) (vertexAddress_legal _ _)
  rw [show K.point (vertexAddress H.skeleton i) = vertexAddress J.skeleton (K.vertex i)
      from K.keep_vertex i] at h
  exact h

private theorem keep_root {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (K : KeepsHistory H J) : K.vertex 0 = 0 := by
  by_contra h
  exact (ne_of_gt (level_ne_zero h)) ((keep_level K 0).trans H.skeleton.rootLevel)

private theorem located_time {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a : TreeAddress H.vertices} {i : Fin (U.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hl : Located U a i) :
    U.after.skeleton.level i = a.2 := by
  have h := U.keep.same_time a ha
  unfold Located at hl
  rw [hl] at h
  exact h

private theorem located_unique {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a : TreeAddress H.vertices} {i j : Fin (U.after.vertices+1)}
    (hi : Located U a i) (hj : Located U a j) : i = j :=
  congrArg Prod.fst (hi.symm.trans hj)

private theorem located_vertex_iff {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a : TreeAddress H.vertices} {i : Fin (H.vertices+1)} (ha : legalAddress H.skeleton a) :
    Located U a (U.keep.vertex i) ↔ a = vertexAddress H.skeleton i := by
  constructor
  · intro h
    exact U.keep.point_injective _ _ ha (vertexAddress_legal _ _) (h.trans (U.keep.keep_vertex i).symm)
  · rintro rfl
    exact U.keep.keep_vertex i

private theorem located_ancestry {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a b : TreeAddress H.vertices} {i j : Fin (U.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (hi : Located U a i) (hj : Located U b j) :
    onAncestry U.after.skeleton i j ↔ onAncestry H.skeleton a.1 b.1 ∧ a.2 ≤ b.2 := by
  have hm := U.keep.ancestry a b ha hb
  unfold Located at hi hj
  rw [hi, hj] at hm
  have hilevel := located_time ha hi
  have hjlevel := located_time hb hj
  have he := meet_eq_left (vertexAddress_legal U.after.skeleton i)
    (vertexAddress_legal U.after.skeleton j)
  change addressMeet U.after.skeleton (i, U.after.skeleton.level i)
      (j, U.after.skeleton.level j) = U.after.skeleton.level i ↔
    onAncestry U.after.skeleton i j ∧ U.after.skeleton.level i ≤ U.after.skeleton.level j at he
  rw [hm, hilevel, hjlevel, meet_eq_left ha hb] at he
  refine ⟨fun h => he.mpr ⟨h, ?_⟩, fun h => (he.mp h).1⟩
  rw [← hilevel, ← hjlevel]
  exact ancestry_level_le h

private theorem located_on_edge {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    {i : Fin (H.vertices+1)} {j : Fin (U.after.vertices+1)}
    (hl : onAncestry U.after.skeleton (U.keep.vertex (H.skeleton.parent i)) j)
    (hu : onAncestry U.after.skeleton j (U.keep.vertex i)) :
    ∃ a : TreeAddress H.vertices, legalAddress H.skeleton a ∧ Located U a j ∧
      (a = vertexAddress H.skeleton (H.skeleton.parent i) ∨ a.1 = i) := by
  let r := U.after.skeleton.level j
  have hrl : H.skeleton.level (H.skeleton.parent i) ≤ r :=
    (keep_level U.keep _).symm.le.trans (ancestry_level_le hl)
  have hru : r ≤ H.skeleton.level i :=
    (ancestry_level_le hu).trans (keep_level U.keep _).le
  by_cases he : r = H.skeleton.level (H.skeleton.parent i)
  · have hj : U.keep.vertex (H.skeleton.parent i) = j := by
      by_contra hn
      exact (ancestry_level_lt hl hn).ne ((keep_level _ _).trans he.symm)
    exact ⟨_, vertexAddress_legal _ _, hj ▸ U.keep.keep_vertex _, Or.inl rfl⟩
  have ha : legalAddress H.skeleton (i, r) := by
    rcases hru.eq_or_lt with he' | hlt
    · exact Or.inl he'
    · exact Or.inr ⟨hrl.lt_of_ne (Ne.symm he), hlt⟩
  have ht := U.keep.same_time _ ha
  have hp := U.keep.legality _ ha
  have hm := U.keep.ancestry _ _ ha (vertexAddress_legal _ i)
  rw [vertexAddress, U.keep.keep_vertex i] at hm
  have hanc : onAncestry U.after.skeleton (U.keep.point (i,r)).1 (U.keep.vertex i) := by
    apply ((meet_eq_left hp (vertexAddress_legal _ _)).1 ?_).1
    rw [vertexAddress, hm, ht]
    exact (meet_eq_left ha (vertexAddress_legal _ i)).2 ⟨ancestry_refl _ _, hru⟩
  have hj : (U.keep.point (i,r)).1 = j := by
    rcases ancestry_comparable hanc hu with h | h
    · by_contra hn
      have hh := ancestry_to_parent h hn
      have hn0 : j ≠ 0 := fun e => hn (by
        obtain ⟨n, hn'⟩ := ancestry_iff.1 h
        rw [e, ascend_zero] at hn'
        exact hn'.symm.trans e.symm)
      exact (not_lt_of_ge ((ht.symm.le).trans (legal_le_level hp)))
        ((ancestry_level_le hh).trans_lt (U.after.skeleton.parentEarlier j hn0).2)
    · by_contra hn
      have hn0 : (U.keep.point (i,r)).1 ≠ 0 := fun e => by
        obtain ⟨n, hn'⟩ := ancestry_iff.1 h
        rw [e, ascend_zero] at hn'
        exact hn (e.trans hn')
      have hh := ancestry_level_le (ancestry_to_parent h (Ne.symm hn))
      have ht' := parent_lt_legal hp hn0
      rw [ht] at ht'
      exact (not_lt_of_ge hh) ht'
  exact ⟨(i,r), ha, Prod.ext hj ht, Or.inr rfl⟩

private theorem located_parent {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a : TreeAddress H.vertices} {i : Fin (U.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hi : Located U a i) (hi0 : a.1 ≠ 0) :
    ∃ b : TreeAddress H.vertices, legalAddress H.skeleton b ∧
      Located U b (U.after.skeleton.parent i) ∧ b.2 < a.2 ∧
      (b = vertexAddress H.skeleton (H.skeleton.parent a.1) ∨ b.1 = a.1) := by
  have hlt := parent_lt_legal ha hi0
  have hl := (located_ancestry (vertexAddress_legal _ _) ha
    (U.keep.keep_vertex (H.skeleton.parent a.1)) hi).2 ⟨ancestry_parent _ _, hlt.le⟩
  have hne : U.keep.vertex (H.skeleton.parent a.1) ≠ i := by
    intro he
    have ht := located_time ha hi
    rw [← he, keep_level] at ht
    exact hlt.ne ht
  have hu := (located_ancestry ha (vertexAddress_legal _ _)
    hi (U.keep.keep_vertex a.1)).2 ⟨ancestry_refl _ _, legal_le_level ha⟩
  obtain ⟨b, hb, hbl, hbe⟩ := located_on_edge U (ancestry_to_parent hl hne)
    (ancestry_trans (ancestry_parent _ _) hu)
  have hi' : i ≠ 0 := by
    intro e
    have hp := (H.skeleton.level (H.skeleton.parent a.1)).property.1.trans_lt hlt
    rw [← located_time ha hi, e, U.after.skeleton.rootLevel] at hp
    exact (lt_irrefl _) hp
  exact ⟨b, hb, hbl, by
    rw [← located_time ha hi, ← located_time hb hbl]
    exact (U.after.skeleton.parentEarlier _ hi').2, hbe⟩

private theorem legal_at_root {v k : ℕ} {T : MarkedSkeleton v k} {a : TreeAddress v}
    (ha : legalAddress T a) (h : a.1 = 0) : a = vertexAddress T 0 := by
  apply Prod.ext h
  rcases ha with h' | ha
  · exact h'.trans (congrArg T.level h)
  · exact ((not_lt_of_ge ha.2.le) (by simpa only [h, T.rootParent] using ha.1)).elim

private theorem collapse_late_ne {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J) :
    C.late ≠ C.early := by
  intro h
  exact C.strict.ne (C.earlyLevel.symm.trans ((congrArg H.skeleton.level h).symm.trans C.lateLevel))

private theorem collapse_late_not_root {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J) :
    C.late ≠ 0 := by
  intro h
  have hp := q.property.1.trans_lt C.strict
  rw [← C.lateLevel, h, H.skeleton.rootLevel] at hp
  exact (lt_irrefl _) hp

private theorem collapse_level_le {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J) (i : Fin (H.vertices+1)) :
    J.skeleton.level (C.vertex i) ≤ H.skeleton.level i := by
  by_cases h : i = C.late
  · subst i
    simpa [C.keepLevel, C.lateLevel] using C.strict.le
  · rw [C.keepLevel, ite_eq_right h]

private theorem collapse_late_lt_one {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J) : p < 1 := by
  refine lt_of_le_of_ne p.property.2 ?_
  intro hp
  obtain ⟨i, hi⟩ := H.skeleton.occupied C.late (C.lateLevel.trans hp)
  have h := J.skeleton.ends (C.spin i)
  rw [C.terminals, hi, C.keepLevel, ite_eq_left rfl] at h
  exact C.strict.ne (h.trans hp.symm)

private theorem collapse_inj_away {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J)
    {i j : Fin (H.vertices+1)} (hi : i ≠ C.late) (hj : j ≠ C.late)
    (h : C.vertex i = C.vertex j) : i = j := by
  rcases C.identifies i j h with e | ⟨_, e⟩ | ⟨e, _⟩
  · exact e
  · exact (hj e).elim
  · exact (hi e).elim

private def RetainedAddress {k : ℕ} (H : HistoryTree k) (p q : Level)
    (a : TreeAddress H.vertices) : Prop :=
  a.2 = H.skeleton.level a.1 ∨
    a.2 ∈ Ioo (H.skeleton.level (H.skeleton.parent a.1)) (H.skeleton.level a.1) ∧
      a.2 ∉ Icc q p

private theorem retained_legal {k : ℕ} {p q : Level} {H : HistoryTree k} {a : TreeAddress H.vertices}
    (h : RetainedAddress H p q a) : legalAddress H.skeleton a := h.imp_right And.left

private noncomputable def collapsedAddress {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J)
    (a : TreeAddress H.vertices) : TreeAddress J.vertices :=
  (C.vertex a.1, if a.2 = H.skeleton.level a.1 then J.skeleton.level (C.vertex a.1) else a.2)

private theorem collapsed_vertexAddress {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J) (i : Fin (H.vertices+1)) :
    collapsedAddress C (vertexAddress H.skeleton i) = vertexAddress J.skeleton (C.vertex i) := by
  simp [collapsedAddress, vertexAddress]

private theorem off_strip_owner_not_late {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J)
    {a : TreeAddress H.vertices} (ha : legalAddress H.skeleton a) (ho : a.2 ∉ Icc q p) :
    a.1 ≠ C.late := by
  intro h
  have hu := legal_le_level ha
  rw [h, C.lateLevel] at hu
  apply ho
  refine ⟨?_, hu⟩
  rcases ha with ha | ha
  · rw [ha, h, C.lateLevel]
    exact C.strict.le
  · have hq := ha.1
    rw [h, C.lateParent, C.earlyLevel] at hq
    exact hq.le

private theorem collapsed_time_of_not_late {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J)
    {a : TreeAddress H.vertices} (hn : a.1 ≠ C.late) :
    (collapsedAddress C a).2 = a.2 := by
  simp only [collapsedAddress, C.keepLevel, ite_eq_right hn]
  split <;> simp_all

private theorem collapsed_open {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J)
    {a : TreeAddress H.vertices} (ha :
      a.2 ∈ Ioo (H.skeleton.level (H.skeleton.parent a.1)) (H.skeleton.level a.1))
    (ho : a.2 ∉ Icc q p) :
    (collapsedAddress C a).2 ∈ Ioo (J.skeleton.level (J.skeleton.parent (C.vertex a.1)))
      (J.skeleton.level (C.vertex a.1)) := by
  have hn := off_strip_owner_not_late C (Or.inr ha) ho
  rw [collapsed_time_of_not_late C hn, C.parent _ hn, C.keepLevel a.1, ite_eq_right hn]
  exact ⟨(collapse_level_le C _).trans_lt ha.1, ha.2⟩

private theorem collapsed_legal {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J)
    {a : TreeAddress H.vertices} (h : RetainedAddress H p q a) :
    legalAddress J.skeleton (collapsedAddress C a) := by
  rcases h with he | ⟨ha, ho⟩
  · have h' : a = vertexAddress H.skeleton a.1 := Prod.ext rfl he
    rw [h', collapsed_vertexAddress]
    exact vertexAddress_legal _ _
  · exact Or.inr (collapsed_open C ha ho)

private theorem retained_owner_not_late {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J)
    {a : TreeAddress H.vertices} (ha : RetainedAddress H p q a)
    (h : a ≠ vertexAddress H.skeleton C.late) : a.1 ≠ C.late := by
  rcases ha with he | ⟨ha, ho⟩
  · exact fun e => h (Prod.ext e (he.trans (congrArg H.skeleton.level e)))
  · exact off_strip_owner_not_late C (Or.inr ha) ho

private theorem collapsed_identifies {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J)
    {a b : TreeAddress H.vertices} (ha : RetainedAddress H p q a) (hb : RetainedAddress H p q b)
    (he : collapsedAddress C a = collapsedAddress C b) :
    a = b ∨ (a = vertexAddress H.skeleton C.early ∧ b = vertexAddress H.skeleton C.late) ∨
      (a = vertexAddress H.skeleton C.late ∧ b = vertexAddress H.skeleton C.early) := by
  have hfst : C.vertex a.1 = C.vertex b.1 := congrArg Prod.fst he
  rcases ha with ha | ⟨ha, hoa⟩ <;> rcases hb with hb | ⟨hb, hob⟩
  · have ea : a = vertexAddress H.skeleton a.1 := Prod.ext rfl ha
    have eb : b = vertexAddress H.skeleton b.1 := Prod.ext rfl hb
    rcases C.identifies _ _ hfst with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl (ea.trans (h ▸ eb.symm))
    · exact Or.inr (Or.inl ⟨ea.trans (congrArg _ h), eb.trans (congrArg _ h')⟩)
    · exact Or.inr (Or.inr ⟨ea.trans (congrArg _ h), eb.trans (congrArg _ h')⟩)
  · have ea : a = vertexAddress H.skeleton a.1 := Prod.ext rfl ha
    have h := (collapsed_open C hb hob).2
    rw [← he, ea, collapsed_vertexAddress, ← hfst] at h
    exact (lt_irrefl _ h).elim
  · have eb : b = vertexAddress H.skeleton b.1 := Prod.ext rfl hb
    have h := (collapsed_open C ha hoa).2
    rw [he, eb, collapsed_vertexAddress, hfst] at h
    exact (lt_irrefl _ h).elim
  · have hna := off_strip_owner_not_late C (Or.inr ha) hoa
    have hnb := off_strip_owner_not_late C (Or.inr hb) hob
    have hsnd := congrArg Prod.snd he
    rw [collapsed_time_of_not_late C hna, collapsed_time_of_not_late C hnb] at hsnd
    exact Or.inl (Prod.ext (collapse_inj_away C hna hnb hfst) hsnd)

private theorem collapse_choice_spec {k l : ℕ} {p q : Level} {D : Trial}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J)
    (b : AddressChoice H.vertices) (hl : legalChoice D H.skeleton b)
    (ho : OffStripChoice (p := p) (q := q) (H := H) D b) :
    RetainedAddress H p q (choiceAddress D H.skeleton b) ∧
      collapsedAddress C (choiceAddress D H.skeleton b) = choiceAddress D J.skeleton (C.choice b) ∧
      legalChoice D J.skeleton (C.choice b) := by
  rcases b with i | ⟨i, w⟩
  · exact ⟨Or.inl rfl, collapsed_vertexAddress C i, trivial⟩
  · have hl' : w ∈ Ioo 0 (1-D.s) ∧ legalAddress H.skeleton (i, freeQuantile D w) := hl
    have hret : RetainedAddress H p q (i, freeQuantile D w) :=
      hl'.2.imp_right (fun h => ⟨h, ho⟩)
    have ht := collapsed_time_of_not_late C (off_strip_owner_not_late C hl'.2 ho)
    have he : collapsedAddress C (i, freeQuantile D w) = (C.vertex i, freeQuantile D w) :=
      Prod.ext rfl ht
    exact ⟨hret, he, hl'.1, he ▸ collapsed_legal C hret⟩

private theorem located_injective {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a b : TreeAddress H.vertices} {i : Fin (U.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (hi : Located U a i) (hj : Located U b i) : a = b :=
  U.keep.point_injective _ _ ha hb (hi.trans hj.symm)

private def RetainedVertexPair {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) (U : AddressedAppend H) (V : AddressedAppend J)
    (i : Fin (U.after.vertices+1)) (j : Fin (V.after.vertices+1)) : Prop :=
  ∃ a, RetainedAddress H p q a ∧ Located U a i ∧ Located V (collapsedAddress C a) j

private theorem pair_kept {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) (U : AddressedAppend H) (V : AddressedAppend J)
    (i : Fin (H.vertices+1)) : RetainedVertexPair C U V (U.keep.vertex i) (V.keep.vertex (C.vertex i)) :=
  ⟨vertexAddress H.skeleton i, Or.inl rfl, U.keep.keep_vertex i, by
    rw [collapsed_vertexAddress]
    exact V.keep.keep_vertex _⟩

private theorem pair_choice {k l : ℕ} {p q : Level} {D : Trial}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J)
    {U : AddressedAppend H} {V : AddressedAppend J} {i j}
    (a : AddressChoice H.vertices) (hl : legalChoice D H.skeleton a)
    (ho : OffStripChoice (p := p) (q := q) (H := H) D a)
    (hu : Located U (choiceAddress D H.skeleton a) i)
    (hv : Located V (choiceAddress D J.skeleton (C.choice a)) j) : RetainedVertexPair C U V i j := by
  obtain ⟨ha, he, _⟩ := collapse_choice_spec C a hl ho
  exact ⟨_, ha, hu, he ▸ hv⟩

private theorem pair_functional {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    {C : ExteriorCollapse p q H J} {U : AddressedAppend H} {V : AddressedAppend J}
    {i j j'} (h : RetainedVertexPair C U V i j) (h' : RetainedVertexPair C U V i j') : j = j' := by
  obtain ⟨a, ha, hi, hj⟩ := h
  obtain ⟨b, hb, hi', hj'⟩ := h'
  have he := located_injective (retained_legal ha) (retained_legal hb) hi hi'
  exact located_unique hj (he ▸ hj')

private theorem pair_identifies {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    {C : ExteriorCollapse p q H J} {U : AddressedAppend H} {V : AddressedAppend J}
    {i i' j} (h : RetainedVertexPair C U V i j) (h' : RetainedVertexPair C U V i' j) :
    i = i' ∨ (i = U.keep.vertex C.early ∧ i' = U.keep.vertex C.late) ∨
      (i = U.keep.vertex C.late ∧ i' = U.keep.vertex C.early) := by
  obtain ⟨a, ha, hi, hj⟩ := h
  obtain ⟨b, hb, hi', hj'⟩ := h'
  have he := located_injective (collapsed_legal C ha) (collapsed_legal C hb) hj hj'
  rcases collapsed_identifies C ha hb he with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (located_unique hi hi')
  · exact Or.inr (Or.inl ⟨located_unique hi (U.keep.keep_vertex _), located_unique hi' (U.keep.keep_vertex _)⟩)
  · exact Or.inr (Or.inr ⟨located_unique hi (U.keep.keep_vertex _), located_unique hi' (U.keep.keep_vertex _)⟩)

private theorem pair_level {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    {C : ExteriorCollapse p q H J} {U : AddressedAppend H} {V : AddressedAppend J}
    {i j} (h : RetainedVertexPair C U V i j) :
    V.after.skeleton.level j = if i = U.keep.vertex C.late then q else U.after.skeleton.level i := by
  obtain ⟨a, ha, hi, hj⟩ := h
  rw [located_time (retained_legal ha) hi, located_time (collapsed_legal C ha) hj]
  by_cases he : i = U.keep.vertex C.late
  · have ha' := (located_vertex_iff (retained_legal ha)).1 (he ▸ hi)
    rw [ha', collapsed_vertexAddress, ite_eq_left he]
    exact (C.keepLevel C.late).trans (by simp)
  · exact (collapsed_time_of_not_late C (retained_owner_not_late C ha
      (fun e => he (located_unique hi (e ▸ U.keep.keep_vertex _))))).trans (ite_eq_right he).symm

private theorem pair_level_one {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    {C : ExteriorCollapse p q H J} {U : AddressedAppend H} {V : AddressedAppend J}
    {i j} (h : RetainedVertexPair C U V i j) :
    V.after.skeleton.level j = 1 ↔ U.after.skeleton.level i = 1 := by
  rw [pair_level h]
  by_cases hi : i = U.keep.vertex C.late
  · rw [ite_eq_left hi, hi, keep_level, C.lateLevel]
    exact iff_of_false (C.strict.trans (collapse_late_lt_one C)).ne (collapse_late_lt_one C).ne
  · rw [ite_eq_right hi]

private theorem located_strict_ancestor {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a b : TreeAddress H.vertices} {i j : Fin (U.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (hi : Located U a i) (hj : Located U b j) (hlt : a.2 < b.2)
    (hedge : a = vertexAddress H.skeleton (H.skeleton.parent b.1) ∨ a.1 = b.1) :
    onAncestry U.after.skeleton i (U.after.skeleton.parent j) := by
  refine ancestry_to_parent ((located_ancestry ha hb hi hj).2 ⟨?_, hlt.le⟩) ?_
  · rcases hedge with he | he
    · rw [he]
      exact ancestry_parent _ _
    · rw [he]
      exact ancestry_refl _ _
  · intro he
    exact hlt.ne ((located_time ha hi).symm.trans (he ▸ located_time hb hj))

private theorem pair_parent {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    {C : ExteriorCollapse p q H J} {U : AddressedAppend H} {V : AddressedAppend J}
    {i j x y} (hij : RetainedVertexPair C U V i j) (hnot : i ≠ U.keep.vertex C.late)
    (hix : RetainedVertexPair C U V (U.after.skeleton.parent i) x)
    (hyj : RetainedVertexPair C U V y (V.after.skeleton.parent j)) :
    x = V.after.skeleton.parent j := by
  obtain ⟨a, ha, hai, haj⟩ := hij
  have hal : a.1 ≠ C.late := retained_owner_not_late C ha
    (fun h => hnot (located_unique hai (h ▸ U.keep.keep_vertex _)))
  by_cases ha0 : a.1 = 0
  · have he := legal_at_root (retained_legal ha) ha0
    have hi := located_unique hai (show Located U a (U.keep.vertex 0) by
      rw [he]
      exact U.keep.keep_vertex 0)
    have hz := pair_kept C U V 0
    rw [C.root, keep_root, keep_root] at hz
    have hpair : RetainedVertexPair C U V i j := ⟨a, ha, hai, haj⟩
    rw [hi, keep_root] at hpair
    have hji := pair_functional hpair hz
    rw [hji, V.after.skeleton.rootParent]
    apply pair_functional hix
    rw [hi, keep_root, U.after.skeleton.rootParent]
    exact hz
  have ha0' : (collapsedAddress C a).1 ≠ 0 := by
    intro he
    exact ha0 (collapse_inj_away C hal (Ne.symm (collapse_late_not_root C)) (he.trans C.root.symm))
  obtain ⟨b, hb, hbi, hbx⟩ := hix
  obtain ⟨c, hc, hcy, hcj⟩ := hyj
  obtain ⟨b₀, hb₀, hbl, hblt, hbe⟩ := located_parent (retained_legal ha) hai ha0
  have h := located_injective hb₀ (retained_legal hb) hbl hbi
  subst b₀
  obtain ⟨c₀, hc₀, hcl, hclt, hce⟩ := located_parent (collapsed_legal C ha) haj ha0'
  have h := located_injective hc₀ (collapsed_legal C hc) hcl hcj
  subst c₀
  have hta := collapsed_time_of_not_late C hal
  have hparent : J.skeleton.parent (C.vertex a.1) = C.vertex (H.skeleton.parent a.1) := C.parent _ hal
  have hbedge : (collapsedAddress C b).2 < (collapsedAddress C a).2 ∧
      ((collapsedAddress C b) = vertexAddress J.skeleton (J.skeleton.parent (C.vertex a.1)) ∨
        (collapsedAddress C b).1 = (collapsedAddress C a).1) := by
    rcases hbe with he | he
    · rw [he, collapsed_vertexAddress, hta]
      exact ⟨(collapse_level_le C _).trans_lt (parent_lt_legal (retained_legal ha) ha0),
        Or.inl (congrArg (vertexAddress J.skeleton) hparent.symm)⟩
    · rw [hta, collapsed_time_of_not_late C (he ▸ hal)]
      exact ⟨hblt, Or.inr (congrArg C.vertex he)⟩
  have hx := located_strict_ancestor (collapsed_legal C hb) (collapsed_legal C ha)
    hbx haj hbedge.1 hbedge.2
  by_contra hne
  have hbc := ancestry_level_lt hx hne
  rw [located_time (collapsed_legal C hb) hbx, located_time (collapsed_legal C hc) hcj] at hbc
  rcases hce with hce | hce
  · rw [hce] at hbc
    rcases hbedge.2 with he | he
    · rw [he] at hbc
      exact (lt_irrefl _ hbc).elim
    · have hlt := parent_lt_legal (collapsed_legal C hb) (he ▸ ha0')
      rw [he] at hlt
      exact hlt.asymm hbc
  · have hco : c.2 ∈ Ioo (H.skeleton.level (H.skeleton.parent c.1)) (H.skeleton.level c.1) ∧
        c.2 ∉ Icc q p := by
      refine hc.resolve_left ?_
      intro he
      have he' : c = vertexAddress H.skeleton c.1 := Prod.ext rfl he
      rw [he', collapsed_vertexAddress] at hclt
      have hle := legal_le_level (collapsed_legal C ha)
      exact (not_lt_of_ge (le_trans hle (congrArg J.skeleton.level hce).ge)) hclt
    have hcn := off_strip_owner_not_late C (Or.inr hco.1) hco.2
    have hca := collapse_inj_away C hcn hal hce
    have htc := collapsed_time_of_not_late C hcn
    have hlt : b.2 < c.2 := by
      rcases hbe with he | he
      · rw [he]
        exact hca ▸ hco.1.1
      · rw [collapsed_time_of_not_late C (he ▸ hal), htc] at hbc
        exact hbc
    have hy := located_strict_ancestor (retained_legal hc) (retained_legal ha) hcy hai
      (by rwa [htc, hta] at hclt) (Or.inr hca)
    have hlevel := ancestry_level_le hy
    rw [located_time (retained_legal hc) hcy, located_time (retained_legal hb) hbi] at hlevel
    exact (not_lt_of_ge hlevel) hlt

private theorem pair_late_parent {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    {C : ExteriorCollapse p q H J} {U : AddressedAppend H} {V : AddressedAppend J}
    {j} (hp : RetainedVertexPair C U V (U.after.skeleton.parent (U.keep.vertex C.late)) j) :
    U.after.skeleton.parent (U.keep.vertex C.late) = U.keep.vertex C.early := by
  obtain ⟨a, ha, hal, _⟩ := hp
  obtain ⟨b, hb, hbl, hlt, hbe⟩ := located_parent (vertexAddress_legal _ _)
    (U.keep.keep_vertex C.late) (collapse_late_not_root C)
  have h := located_injective hb (retained_legal ha) hbl hal
  subst b
  rcases hbe with he | he
  · change a = vertexAddress H.skeleton (H.skeleton.parent C.late) at he
    rw [C.lateParent] at he
    exact located_unique hal (by rw [he]; exact U.keep.keep_vertex _)
  · have ea : a = vertexAddress H.skeleton C.late := by
      rcases ha with ht | ⟨ht, ho⟩
      · exact Prod.ext he (ht.trans (congrArg H.skeleton.level he))
      · exact (off_strip_owner_not_late C (Or.inr ht) ho he).elim
    rw [ea] at hlt
    exact (lt_irrefl _ hlt).elim

private theorem parent_located_somewhere {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a : TreeAddress H.vertices} {i} (ha : legalAddress H.skeleton a) (hi : Located U a i) :
    ∃ b, legalAddress H.skeleton b ∧ Located U b (U.after.skeleton.parent i) := by
  by_cases h : a.1 = 0
  · obtain rfl := legal_at_root ha h
    have h' := located_unique hi (U.keep.keep_vertex 0)
    rw [keep_root] at h'
    rw [h', U.after.skeleton.rootParent, ← keep_root U.keep]
    exact ⟨_, vertexAddress_legal _ _, U.keep.keep_vertex 0⟩
  · obtain ⟨b, hb, hbl, _, _⟩ := located_parent ha hi h
    exact ⟨b, hb, hbl⟩

private def VertexPair {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) (U : AddressedAppend H) (V : AddressedAppend J)
    (xs : List (Fin (U.after.vertices+1) × Fin (V.after.vertices+1)))
    (i : Fin (U.after.vertices+1)) (j : Fin (V.after.vertices+1)) : Prop :=
  RetainedVertexPair C U V i j ∨ (i,j) ∈ xs

private structure OutsidePairs {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) (U : AddressedAppend H) (V : AddressedAppend J)
    (xs : List (Fin (U.after.vertices+1) × Fin (V.after.vertices+1))) : Prop where
  outside : ∀ x ∈ xs, OutsideOld U x.1 ∧ OutsideOld V x.2
  nodup_left : (xs.map Prod.fst).Nodup
  nodup_right : (xs.map Prod.snd).Nodup
  level : ∀ x ∈ xs, V.after.skeleton.level x.2 = U.after.skeleton.level x.1
  parent : ∀ x ∈ xs, VertexPair C U V xs (U.after.skeleton.parent x.1) (V.after.skeleton.parent x.2)

private theorem vertexPair_mono {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    {C : ExteriorCollapse p q H J} {U : AddressedAppend H} {V : AddressedAppend J}
    {xs ys} {i j} (hs : xs ⊆ ys) (h : VertexPair C U V xs i j) : VertexPair C U V ys i j :=
  h.imp_right (fun hx => hs hx)

private theorem outsidePairs_nil {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) (U : AddressedAppend H) (V : AddressedAppend J) :
    OutsidePairs C U V [] :=
  ⟨by simp, List.nodup_nil, List.nodup_nil, by simp, by simp⟩

private theorem outsidePairs_add {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    {C : ExteriorCollapse p q H J} {U : AddressedAppend H} {V : AddressedAppend J} {xs}
    (h : OutsidePairs C U V xs) (x : Fin (U.after.vertices+1) × Fin (V.after.vertices+1))
    (hox : OutsideOld U x.1) (hoy : OutsideOld V x.2)
    (hnx : x.1 ∉ xs.map Prod.fst) (hny : x.2 ∉ xs.map Prod.snd)
    (hl : V.after.skeleton.level x.2 = U.after.skeleton.level x.1)
    (hp : VertexPair C U V xs (U.after.skeleton.parent x.1) (V.after.skeleton.parent x.2)) :
    OutsidePairs C U V (xs ++ [x]) := by
  have hs : xs ⊆ xs ++ [x] := fun _ hx => List.mem_append_left _ hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.outside y hy
    · obtain rfl := List.mem_singleton.1 hy
      exact ⟨hox, hoy⟩
  · rw [List.map_append, List.nodup_append_comm]
    exact List.nodup_cons.2 ⟨hnx, h.nodup_left⟩
  · rw [List.map_append, List.nodup_append_comm]
    exact List.nodup_cons.2 ⟨hny, h.nodup_right⟩
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.level y hy
    · rwa [List.mem_singleton.1 hy]
  · intro y hy
    apply vertexPair_mono hs
    rcases List.mem_append.1 hy with hy | hy
    · exact h.parent y hy
    · rwa [List.mem_singleton.1 hy]

private theorem covers_vertices {k l : ℕ} {p q : Level} {D : Trial}
    {H : HistoryTree k} {J : HistoryTree l} {C : ExteriorCollapse p q H J}
    {U : AddressedAppend H} {V : AddressedAppend J} {xs}
    (as : List (AddressChoice H.vertices))
    (hattach : ∀ b ∈ as, ∃ i j, legalChoice D H.skeleton b ∧
      OffStripChoice (p := p) (q := q) (H := H) D b ∧
      Located U (choiceAddress D H.skeleton b) i ∧ Located V (choiceAddress D J.skeleton (C.choice b)) j)
    (cu : OnlyAppendVertices U (as.map (choiceAddress D H.skeleton)) (xs.map Prod.fst))
    (cv : OnlyAppendVertices V (as.map (choiceAddress D J.skeleton ∘ C.choice)) (xs.map Prod.snd)) :
    (∀ i, ∃ j, VertexPair C U V xs i j) ∧ (∀ j, ∃ i, VertexPair C U V xs i j) := by
  constructor
  · intro i
    rcases cu i with ⟨a, rfl⟩ | ⟨b, hb, hi⟩ | hx
    · exact ⟨_, Or.inl (pair_kept C U V a)⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      obtain ⟨_, j, hl, ho, _, hj⟩ := hattach a ha
      exact ⟨j, Or.inl (pair_choice C a hl ho hi hj)⟩
    · obtain ⟨⟨i', j⟩, h, rfl⟩ := List.mem_map.1 hx
      exact ⟨j, Or.inr h⟩
  · intro j
    rcases cv j with ⟨a, rfl⟩ | ⟨b, hb, hj⟩ | hx
    · obtain ⟨a', rfl⟩ := C.onto a
      exact ⟨_, Or.inl (pair_kept C U V a')⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      obtain ⟨i, _, hl, ho, hi, _⟩ := hattach a ha
      exact ⟨i, Or.inl (pair_choice C a hl ho hi hj)⟩
    · obtain ⟨⟨i, j'⟩, h, rfl⟩ := List.mem_map.1 hx
      exact ⟨i, Or.inr h⟩

private theorem nodup_map_inj {α β : Type*} {xs : List α} {f : α → β}
    (h : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (he : f a = f b) : a = b :=
  (List.nodup_map_iff_inj_on (h.of_map f)).1 h a ha b hb he

private theorem vertexPair_functional {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} {C : ExteriorCollapse p q H J}
    {U : AddressedAppend H} {V : AddressedAppend J} {xs}
    (hxs : OutsidePairs C U V xs) {i j j'} (h : VertexPair C U V xs i j)
    (h' : VertexPair C U V xs i j') : j = j' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact pair_functional h h'
  · obtain ⟨a, ha, hi, _⟩ := h
    exact ((hxs.outside _ h').1 a (retained_legal ha) hi).elim
  · obtain ⟨a, ha, hi, _⟩ := h'
    exact ((hxs.outside _ h).1 a (retained_legal ha) hi).elim
  · exact congrArg Prod.snd (nodup_map_inj hxs.nodup_left h h' rfl)

private theorem vertexPair_identifies {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} {C : ExteriorCollapse p q H J}
    {U : AddressedAppend H} {V : AddressedAppend J} {xs}
    (hxs : OutsidePairs C U V xs) {i i' j} (h : VertexPair C U V xs i j)
    (h' : VertexPair C U V xs i' j) :
    i = i' ∨ (i = U.keep.vertex C.early ∧ i' = U.keep.vertex C.late) ∨
      (i = U.keep.vertex C.late ∧ i' = U.keep.vertex C.early) := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact pair_identifies h h'
  · obtain ⟨a, ha, _, hj⟩ := h
    exact ((hxs.outside _ h').2 _ (collapsed_legal C ha) hj).elim
  · obtain ⟨a, ha, _, hj⟩ := h'
    exact ((hxs.outside _ h).2 _ (collapsed_legal C ha) hj).elim
  · exact Or.inl (congrArg Prod.fst (nodup_map_inj hxs.nodup_right h h' rfl))

private def LabelPair {α β γ : Type*} (f : α → β) (g : α → γ)
    (a b : β) (c d : γ) (x : β) (y : γ) : Prop :=
  (∃ i, f i = x ∧ g i = y) ∨ (x = a ∧ y = c) ∨ (x = b ∧ y = d)

private theorem labelPair_unique {α β γ : Type*} {f : α → β} {g : α → γ}
    {a b : β} {c d : γ} (hf : Function.Injective f) (hne : a ≠ b)
    (h₁ : ∀ i, f i = a → g i = c) (h₂ : ∀ i, f i = b → g i = d)
    {x y z} (h : LabelPair f g a b c d x y) (h' : LabelPair f g a b c d x z) : y = z := by
  rcases h with ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h' with ⟨j, hj, rfl⟩ | ⟨hj, rfl⟩ | ⟨hj, rfl⟩
  · rw [hf hj]
  · exact h₁ i hj
  · exact h₂ i hj
  · exact (h₁ j hj).symm
  · rfl
  · exact (hne hj).elim
  · exact (h₂ j hj).symm
  · exact (hne hj.symm).elim
  · rfl

private theorem labelPair_flip {α β γ : Type*} {f : α → β} {g : α → γ} {a b : β} {c d : γ}
    {x y} (h : LabelPair f g a b c d x y) : LabelPair g f c d a b y x := by
  rcases h with ⟨i, hx, hy⟩ | h | h
  · exact Or.inl ⟨i, hy, hx⟩
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h.symm)

private def MatchedLabel {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) (U : AddressedAppend H) (V : AddressedAppend J)
    (a : Fin U.arity) (b : Fin V.arity) : Prop :=
  (∀ i, U.keep.spin i = a → V.keep.spin (C.spin i) = b) ∧
    (∀ i, V.keep.spin (C.spin i) = b → U.keep.spin i = a)

private theorem matched_kept_label {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) {U : AddressedAppend H} {V : AddressedAppend J} {a b}
    (i : Fin k) (hu : a = U.keep.spin i) (hv : b = V.keep.spin (C.spin i)) :
    MatchedLabel C U V a b := by
  subst a b
  exact ⟨fun j h => congrArg (V.keep.spin ∘ C.spin) (U.keep.spin_injective h),
    fun j h => congrArg U.keep.spin (C.spin.injective (V.keep.spin_injective h))⟩

private theorem matched_fresh_label {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) {U : AddressedAppend H} {V : AddressedAppend J} {i j a b}
    (hu : FreshExit U i a) (hv : FreshExit V j b) : MatchedLabel C U V a b :=
  ⟨fun x hx => (hu.1 x hx).elim, fun x hx => (hv.1 (C.spin x) hx).elim⟩

private theorem append_spins {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) (U : AddressedAppend H) (V : AddressedAppend J)
    (h₁ : MatchedLabel C U V U.first V.first) (h₂ : MatchedLabel C U V U.second V.second) :
    ∃ s : Fin U.arity ≃ Fin V.arity, (∀ i, s (U.keep.spin i) = V.keep.spin (C.spin i)) ∧
      s U.first = V.first ∧ s U.second = V.second := by
  let g := V.keep.spin ∘ C.spin
  let R := LabelPair U.keep.spin g U.first U.second V.first V.second
  have hleft : ∀ a, ∃ b, R a b := by
    intro a
    rcases U.exhaustive a with ⟨i, rfl⟩ | rfl | rfl
    · exact ⟨g i, Or.inl ⟨i, rfl, rfl⟩⟩
    · exact ⟨V.first, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨V.second, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  choose s hs using hleft
  have uniq {a b} (h : R a b) : s a = b :=
    labelPair_unique U.keep.spin_injective U.distinct h₁.1 h₂.1 (hs a) h
  have inj : Function.Injective s := by
    intro i j he
    have hh := labelPair_flip (hs j)
    rw [← he] at hh
    exact labelPair_unique (V.keep.spin_injective.comp C.spin.injective) V.distinct h₁.2 h₂.2
      (labelPair_flip (hs i)) hh
  have surj : Function.Surjective s := by
    intro b
    rcases V.exhaustive b with ⟨i, rfl⟩ | rfl | rfl
    · obtain ⟨i', rfl⟩ := C.spin.surjective i
      exact ⟨_, uniq (Or.inl ⟨i', rfl, rfl⟩)⟩
    · exact ⟨_, uniq (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨_, uniq (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  exact ⟨Equiv.ofBijective s ⟨inj, surj⟩, fun i => uniq (Or.inl ⟨i, rfl, rfl⟩),
    uniq (Or.inr (Or.inl ⟨rfl, rfl⟩)), uniq (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private theorem outside_not_root {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {j} (h : OutsideOld U j) : j ≠ 0 := by
  intro he
  apply h (vertexAddress H.skeleton 0) (vertexAddress_legal _ _)
  rw [he, ← keep_root U.keep]
  exact U.keep.keep_vertex 0

private theorem ancestry_child {v k : ℕ} {T : MarkedSkeleton v k} {a b}
    (hab : onAncestry T a b) (hne : a ≠ b) :
    ∃ j, j ≠ 0 ∧ T.parent j = a ∧ onAncestry T j b := by
  obtain ⟨n, hn⟩ := ancestry_iff.1 hab
  induction n with
  | zero => exact (hne hn.symm).elim
  | succ n ih =>
      by_cases h : ascend T b n = a
      · exact ih h
      · have hj : ascend T b n ≠ 0 := by
          intro he
          change T.parent (ascend T b n) = a at hn
          rw [he, T.rootParent] at hn
          exact h (he.trans hn)
        exact ⟨_, hj, hn, ancestry_iff.2 ⟨n, rfl⟩⟩

private theorem old_edge_of_child {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {i j} {a : TreeAddress H.vertices}
    (ha : legalAddress H.skeleton a) (hl : Located U a j)
    (hj : j ≠ 0) (hp : U.after.skeleton.parent j = U.keep.vertex i) :
    a.1 ≠ 0 ∧ H.skeleton.parent a.1 = i := by
  have ha0 : a.1 ≠ 0 := by
    intro h
    have he := legal_at_root ha h
    rw [he] at hl
    exact hj ((located_unique hl (U.keep.keep_vertex 0)).trans (keep_root U.keep))
  obtain ⟨b, hb, hbl, hlt, hbe⟩ := located_parent ha hl ha0
  rw [hp] at hbl
  have hb' := (located_vertex_iff hb).1 hbl
  refine ⟨ha0, ?_⟩
  rcases hbe with he | he
  · exact congrArg Prod.fst (he.symm.trans hb')
  · have ht := legal_le_level ha
    have ht' : H.skeleton.level b.1 = b.2 := by
      rw [hb']
      rfl
    rw [← he, ht'] at ht
    exact (hlt.not_ge ht).elim

private theorem same_edge_children {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {i j} {a b : TreeAddress H.vertices}
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (hla : Located U a i) (hlb : Located U b j)
    (he : a.1 = b.1) (hpi : U.after.skeleton.parent i = U.after.skeleton.parent j)
    (hi : i ≠ 0) (hj : j ≠ 0) : i = j := by
  rcases le_total a.2 b.2 with h | h
  · have hanc := (located_ancestry ha hb hla hlb).2 ⟨he ▸ ancestry_refl _ _, h⟩
    by_contra hn
    have ht := ancestry_level_le (ancestry_to_parent hanc hn)
    rw [← hpi] at ht
    exact (U.after.skeleton.parentEarlier _ hi).2.not_ge ht
  · have hanc := (located_ancestry hb ha hlb hla).2 ⟨he ▸ ancestry_refl _ _, h⟩
    by_contra hn
    have ht := ancestry_level_le (ancestry_to_parent hanc (Ne.symm hn))
    rw [hpi] at ht
    exact (U.after.skeleton.parentEarlier _ hj).2.not_ge ht

private def newChildCount {k : ℕ} {H : HistoryTree k}
    (U : AddressedAppend H) (xs : List (Fin (U.after.vertices+1))) (i : Fin (H.vertices+1)) : ℕ :=
  (xs.filter (fun j => decide (U.after.skeleton.parent j = U.keep.vertex i))).length

private theorem append_outgoing {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    (xs : List (Fin (U.after.vertices+1))) (hn : xs.Nodup)
    (ho : ∀ j ∈ xs, OutsideOld U j)
    (cover : ∀ j, (∃ a, legalAddress H.skeleton a ∧ Located U a j) ∨ j ∈ xs)
    (i : Fin (H.vertices+1)) (hi : H.skeleton.level i < 1) :
    outgoingCount U.after.skeleton (U.keep.vertex i) =
      outgoingCount H.skeleton i + newChildCount U xs i := by
  classical
  have noTerminal : ∀ {v l : ℕ} {T : MarkedSkeleton v l} {j}, T.level j < 1 →
      (Finset.univ.filter (fun a : Fin l => T.terminal a = j)) = ∅ := by
    intro v l T j ht
    apply Finset.eq_empty_iff_forall_notMem.2
    intro a ha
    have he := (Finset.mem_filter.1 ha).2
    exact ht.ne (he ▸ T.ends a)
  have hi' : U.after.skeleton.level (U.keep.vertex i) < 1 := by rwa [keep_level]
  simp only [outgoingCount, noTerminal hi', noTerminal hi, Finset.card_empty, Nat.add_zero]
  let s := Finset.univ.filter (fun j => j ≠ 0 ∧ U.after.skeleton.parent j = U.keep.vertex i)
  let t := Finset.univ.filter (fun j => j ≠ 0 ∧ H.skeleton.parent j = i)
  have hs (j) : j ∈ s ↔ j ≠ 0 ∧ U.after.skeleton.parent j = U.keep.vertex i := by simp [s]
  have ht (j) : j ∈ t ↔ j ≠ 0 ∧ H.skeleton.parent j = i := by simp [t]
  have hxs : s.filter (· ∈ xs) =
      (xs.filter (fun j => decide (U.after.skeleton.parent j = U.keep.vertex i))).toFinset := by
    ext j
    simp only [Finset.mem_filter, hs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨outside_not_root (ho _ h.1), h.2⟩, h.1⟩⟩
  have hrel (j) (hj : j ∈ s.filter (· ∉ xs)) :
      ∃ a, legalAddress H.skeleton a ∧ Located U a j := by
    exact (cover j).resolve_right (Finset.mem_filter.1 hj).2
  choose a ha using hrel
  have hmap (j) (hj : j ∈ s.filter (· ∉ xs)) : (a j hj).1 ∈ t := by
    obtain ⟨h0, hp⟩ := (hs _).1 (Finset.mem_filter.1 hj).1
    exact (ht _).2 (old_edge_of_child (ha j hj).1 (ha j hj).2 h0 hp)
  have hold : (s.filter (· ∉ xs)).card = t.card := by
    apply Finset.card_bij (fun j hj => (a j hj).1) hmap
    · intro j hj j' hj' he
      obtain ⟨h0, hp⟩ := (hs _).1 (Finset.mem_filter.1 hj).1
      obtain ⟨h0', hp'⟩ := (hs _).1 (Finset.mem_filter.1 hj').1
      exact same_edge_children (ha j hj).1 (ha j' hj').1 (ha j hj).2 (ha j' hj').2
        he (hp.trans hp'.symm) h0 h0'
    · intro x hx
      obtain ⟨hx0, hpx⟩ := (ht _).1 hx
      have hl : H.skeleton.level i < H.skeleton.level x := by
        rw [← hpx]
        exact (H.skeleton.parentEarlier _ hx0).2
      have hanc := (located_ancestry (vertexAddress_legal _ _) (vertexAddress_legal _ _)
        (U.keep.keep_vertex i) (U.keep.keep_vertex x)).2 ⟨hpx ▸ ancestry_parent _ _, hl.le⟩
      have hne : U.keep.vertex i ≠ U.keep.vertex x := by
        intro he
        exact hl.ne ((keep_level U.keep i).symm.trans (he ▸ keep_level U.keep x))
      obtain ⟨j, hj0, hjp, hjanc⟩ := ancestry_child hanc hne
      obtain ⟨b, hb, hbl, he⟩ := located_on_edge U
        (hpx.symm ▸ hjp ▸ ancestry_parent U.after.skeleton j) hjanc
      have hj : j ∈ s.filter (· ∉ xs) :=
        Finset.mem_filter.2 ⟨(hs _).2 ⟨hj0, hjp⟩, fun h => ho _ h b hb hbl⟩
      refine ⟨j, hj, ?_⟩
      rw [located_injective (ha j hj).1 hb (ha j hj).2 hbl]
      rcases he with he | he
      · have hje := located_unique hbl (show Located U b (U.keep.vertex i) by
          rw [he, hpx]
          exact U.keep.keep_vertex i)
        exact ((U.after.skeleton.parentEarlier _ hj0).2.ne
          (congrArg U.after.skeleton.level (hjp.trans hje.symm))).elim
      · exact he
  change s.card = t.card + newChildCount U xs i
  unfold newChildCount
  rw [← hold, ← List.toFinset_card_of_nodup (hn.filter _), ← hxs]
  exact (Finset.card_filter_add_card_filter_not (s := s) (· ∈ xs)).symm.trans (Nat.add_comm _ _)

private theorem choice_at_tag {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {p q : Level} {D : Trial} {a : AddressChoice H.vertices} {v i}
    (hl : legalChoice D H.skeleton a) (ho : OffStripChoice (p := p) (q := q) (H := H) D a)
    (h : Located U (choiceAddress D H.skeleton a) v)
    (hi : H.skeleton.level i ∈ Icc q p) : v = U.keep.vertex i ↔ a = .inl i := by
  rcases a with j | ⟨j, w⟩
  · constructor
    · intro he
      have he' := (located_vertex_iff (vertexAddress_legal H.skeleton j)).1 (he ▸ h)
      exact congrArg Sum.inl (congrArg Prod.fst he')
    · intro he
      obtain rfl := Sum.inl.inj he
      exact located_unique h (U.keep.keep_vertex j)
  · refine iff_of_false (fun he => ?_) (by simp)
    have ht := located_time hl.2 h
    rw [he, keep_level] at ht
    apply ho
    change H.skeleton.level i = freeQuantile D w at ht
    exact ht ▸ hi

private def transportMark {v w : ℕ} (f : Fin (v+1) → Fin (w+1)) (m : HistoryMark v) :
    HistoryMark w := ⟨m.name, m.rank, f m.vertex⟩

private theorem map_choice_marks {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) {v w : ℕ} {f : Fin (v+1) → Fin (w+1)}
    {n m : ℕ} {i j} (hf : f i = j) (hn : m = n) (b : AddressChoice H.vertices) :
    (newChoiceMark n i b).map (transportMark f) = newChoiceMark m j (C.choice b) := by
  subst m j
  cases b <;> rfl

private theorem outside_not_kept {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {x} (hx : OutsideOld U x) (i : Fin (H.vertices+1)) : x ≠ U.keep.vertex i := by
  rintro rfl
  exact hx _ (vertexAddress_legal _ _) (U.keep.keep_vertex i)

private theorem retained_parent_left {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} {C : ExteriorCollapse p q H J}
    {U : AddressedAppend H} {V : AddressedAppend J} {xs}
    (hxs : OutsidePairs C U V xs) {i j x} (h : RetainedVertexPair C U V i j)
    (hp : VertexPair C U V xs (U.after.skeleton.parent i) x) :
    RetainedVertexPair C U V (U.after.skeleton.parent i) x := by
  rcases hp with hp | hp
  · exact hp
  · obtain ⟨a, ha, hi, _⟩ := h
    obtain ⟨b, hb, hb'⟩ := parent_located_somewhere (retained_legal ha) hi
    exact ((hxs.outside _ hp).1 b hb hb').elim

private theorem retained_parent_right {k l : ℕ} {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} {C : ExteriorCollapse p q H J}
    {U : AddressedAppend H} {V : AddressedAppend J} {xs}
    (hxs : OutsidePairs C U V xs) {i j x} (h : RetainedVertexPair C U V i j)
    (hp : VertexPair C U V xs x (V.after.skeleton.parent j)) :
    RetainedVertexPair C U V x (V.after.skeleton.parent j) := by
  rcases hp with hp | hp
  · exact hp
  · obtain ⟨a, ha, _, hj⟩ := h
    obtain ⟨b, hb, hb'⟩ := parent_located_somewhere (collapsed_legal C ha) hj
    exact ((hxs.outside _ hp).2 b hb hb').elim

private theorem finish_append {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) (U : AddressedAppend H) (V : AddressedAppend J)
    (u : WithinMove H.vertices k) (xs : List (Fin (U.after.vertices+1) × Fin (V.after.vertices+1)))
    (hxs : OutsidePairs C U V xs)
    (hc : (∀ i, ∃ j, VertexPair C U V xs i j) ∧ (∀ j, ∃ i, VertexPair C U V xs i j))
    (hfirst : MatchedLabel C U V U.first V.first) (hsecond : MatchedLabel C U V U.second V.second)
    (ht₁ : VertexPair C U V xs (U.after.skeleton.terminal U.first) (V.after.skeleton.terminal V.first))
    (ht₂ : VertexPair C U V xs (U.after.skeleton.terminal U.second) (V.after.skeleton.terminal V.second))
    {ms mt} (hmU : AppendMarks U ms) (hmV : AppendMarks V mt)
    (hmarks : ∀ f, (∀ i j, VertexPair C U V xs i j → f i = j) → ms.map (transportMark f) = mt)
    (hcount : ∀ i, H.skeleton.level i ∈ Icc q p →
      newChildCount U (xs.map Prod.fst) i = appendTagIncrement u i) :
    ∃ C' : ExteriorCollapse p q U.after V.after,
      C'.early = U.keep.vertex C.early ∧ C'.late = U.keep.vertex C.late ∧
      (∀ i, C'.vertex (U.keep.vertex i) = V.keep.vertex (C.vertex i)) ∧
      (∀ i, C'.spin (U.keep.spin i) = V.keep.spin (C.spin i)) ∧
      C'.spin U.first = V.first ∧ C'.spin U.second = V.second ∧
      outgoingCount U.after.skeleton (U.keep.vertex C.early) =
        outgoingCount H.skeleton C.early + appendTagIncrement u C.early ∧
      outgoingCount U.after.skeleton (U.keep.vertex C.late) =
        outgoingCount H.skeleton C.late + appendTagIncrement u C.late := by
  obtain ⟨hl, hr⟩ := hc
  choose f hf using hl
  have agrees : ∀ i j, VertexPair C U V xs i j → f i = j :=
    fun i _ h => vertexPair_functional hxs (hf i) h
  have hkeep (i : Fin (H.vertices+1)) : f (U.keep.vertex i) = V.keep.vertex (C.vertex i) :=
    agrees _ _ (Or.inl (pair_kept C U V i))
  obtain ⟨s, hspin, hs₁, hs₂⟩ := append_spins C U V hfirst hsecond
  let C' : ExteriorCollapse p q U.after V.after :=
    { early := U.keep.vertex C.early
      late := U.keep.vertex C.late
      strict := C.strict
      earlyLevel := (keep_level U.keep _).trans C.earlyLevel
      lateLevel := (keep_level U.keep _).trans C.lateLevel
      lateParent := pair_late_parent (retained_parent_left hxs (pair_kept C U V _) (hf _))
      vertex := f
      fuse := by rw [hkeep, hkeep, C.fuse]
      onto := fun j => let ⟨i, hi⟩ := hr j; ⟨i, agrees _ _ hi⟩
      identifies := fun i j h => vertexPair_identifies hxs (hf i) (h ▸ hf j)
      keepLevel := by
        intro i
        rcases hf i with hi | hi
        · exact pair_level hi
        · rw [ite_eq_right (outside_not_kept (hxs.outside _ hi).1 _)]
          exact hxs.level _ hi
      root := by simpa only [keep_root, C.root] using hkeep 0
      parent := by
        intro i hi
        rcases hf i with h | h
        · obtain ⟨j, hj⟩ := hr (V.after.skeleton.parent (f i))
          exact (pair_parent h hi (retained_parent_left hxs h (hf _))
            (retained_parent_right hxs h hj)).symm
        · exact (agrees _ _ (hxs.parent _ h)).symm
      spin := s
      terminals := by
        intro i
        rcases U.exhaustive i with ⟨a, rfl⟩ | rfl | rfl
        · rw [hspin, ← V.keep.terminals, ← U.keep.terminals, hkeep, C.terminals]
        · rw [hs₁, agrees _ _ ht₁]
        · rw [hs₂, agrees _ _ ht₂]
      marks := by
        change V.after.marks = U.after.marks.map (transportMark f)
        rw [hmU.2, hmV.2, List.map_append, hmarks f agrees, C.marks]
        simp only [List.map_map, Function.comp_def, transportMark, hkeep]
      nextMark := by rw [hmV.1, hmU.1, C.nextMark] }
  have hc' (i : Fin (H.vertices+1)) (hi : H.skeleton.level i ∈ Icc q p) :
      outgoingCount U.after.skeleton (U.keep.vertex i) =
        outgoingCount H.skeleton i + appendTagIncrement u i := by
    rw [append_outgoing U (xs.map Prod.fst) hxs.nodup_left ?_ ?_ i
      (hi.2.trans_lt (collapse_late_lt_one C)), hcount i hi]
    · intro j hj
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
      exact (hxs.outside x hx).1
    · intro j
      rcases hf j with ⟨a, ha, ha', _⟩ | h
      · exact Or.inl ⟨a, retained_legal ha, ha'⟩
      · exact Or.inr (List.mem_map.2 ⟨(j,f j), h, rfl⟩)
  exact ⟨C', rfl, rfl, hkeep, hspin, hs₁, hs₂, hc' _ (by rw [C.earlyLevel]; exact ⟨le_rfl, C.strict.le⟩),
    hc' _ (by rw [C.lateLevel]; exact ⟨C.strict.le, le_rfl⟩)⟩

private theorem kept_terminal_pair {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) {U : AddressedAppend H} {V : AddressedAppend J} {xs} {a b}
    (i : Fin k) (hu : a = U.keep.spin i) (hv : b = V.keep.spin (C.spin i)) :
    VertexPair C U V xs (U.after.skeleton.terminal a) (V.after.skeleton.terminal b) := by
  rw [hu, hv, ← U.keep.terminals, ← V.keep.terminals, C.terminals]
  exact Or.inl (pair_kept C U V _)

private noncomputable def exitPair {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (U : AddressedAppend H) (V : AddressedAppend J) (i : Fin (U.after.vertices+1))
    (a : Fin U.arity) (b : Fin V.arity) : List (Fin (U.after.vertices+1) × Fin (V.after.vertices+1)) :=
  if U.after.skeleton.level i = 1 then []
  else [(U.after.skeleton.terminal a, V.after.skeleton.terminal b)]

private theorem add_exit {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    {C : ExteriorCollapse p q H J} {U : AddressedAppend H} {V : AddressedAppend J}
    {xs i j a b} (hxs : OutsidePairs C U V xs) (hij : VertexPair C U V xs i j)
    (hlevel : V.after.skeleton.level j = 1 ↔ U.after.skeleton.level i = 1)
    (hu : FreshExit U i a) (hv : FreshExit V j b)
    (hnu : U.after.skeleton.level i ≠ 1 → U.after.skeleton.terminal a ∉ xs.map Prod.fst)
    (hnv : U.after.skeleton.level i ≠ 1 → V.after.skeleton.terminal b ∉ xs.map Prod.snd) :
    OutsidePairs C U V (xs ++ exitPair U V i a b) ∧
      VertexPair C U V (xs ++ exitPair U V i a b) (U.after.skeleton.terminal a)
        (V.after.skeleton.terminal b) := by
  by_cases he : U.after.skeleton.level i = 1
  · have hu' := hu.2
    have hv' := hv.2
    rw [ite_eq_left he] at hu'
    rw [ite_eq_left (hlevel.2 he)] at hv'
    simpa only [exitPair, ite_eq_left he, List.append_nil, hu', hv'] using
      (And.intro hxs hij)
  · have hu' := hu.2
    have hv' := hv.2
    rw [ite_eq_right he] at hu'
    rw [ite_eq_right (fun h => he (hlevel.1 h))] at hv'
    simp only [exitPair, ite_eq_right he]
    exact ⟨outsidePairs_add hxs _ hu'.2.2 hv'.2.2 (hnu he) (hnv he)
      ((V.after.skeleton.ends b).trans (U.after.skeleton.ends a).symm)
      (by rw [hu'.2.1, hv'.2.1]; exact hij),
      Or.inr (List.mem_append_right _ List.mem_cons_self)⟩

private theorem exit_left_cover {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {U : AddressedAppend H} {V : AddressedAppend J} {i a b}
    (hu : FreshExit U i a) :
    U.after.skeleton.terminal a = i ∨ U.after.skeleton.terminal a ∈ (exitPair U V i a b).map Prod.fst := by
  by_cases he : U.after.skeleton.level i = 1
  · exact Or.inl (by simpa only [ite_eq_left he] using hu.2)
  · right
    simp [exitPair, he]

private theorem exit_right_cover {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {U : AddressedAppend H} {V : AddressedAppend J} {i j a b}
    (hlevel : V.after.skeleton.level j = 1 ↔ U.after.skeleton.level i = 1) (hv : FreshExit V j b) :
    V.after.skeleton.terminal b = j ∨ V.after.skeleton.terminal b ∈ (exitPair U V i a b).map Prod.snd := by
  by_cases he : U.after.skeleton.level i = 1
  · exact Or.inl (by simpa only [ite_eq_left (hlevel.2 he)] using hv.2)
  · right
    simp [exitPair, he]

private theorem replace_extra {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {attach xs ys} (h : OnlyAppendVertices U attach xs)
    (hy : ∀ i ∈ xs, (∃ b ∈ attach, Located U b i) ∨ i ∈ ys) :
    OnlyAppendVertices U attach ys := by
  intro i
  rcases h i with hi | hi | hi
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (hy i hi)

private theorem exit_count {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {U : AddressedAppend H} {V : AddressedAppend J} {i a b}
    (hu : FreshExit U i a) {t : Fin (H.vertices+1)} (ht : H.skeleton.level t < 1) :
    newChildCount U ((exitPair U V i a b).map Prod.fst) t = if i = U.keep.vertex t then 1 else 0 := by
  by_cases hi : U.after.skeleton.level i = 1
  · have hne : i ≠ U.keep.vertex t := by
      intro he
      rw [he, keep_level] at hi
      exact ht.ne hi
    simp [exitPair, hi, newChildCount, hne]
  · have hp := hu.2
    rw [ite_eq_right hi] at hp
    simp only [exitPair, ite_eq_right hi, List.map_cons, List.map_nil, newChildCount,
      List.filter_cons, List.filter_nil, hp.2.1]
    by_cases he : i = U.keep.vertex t <;> simp [he]

private theorem exit_count_at_choice {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {U : AddressedAppend H} {V : AddressedAppend J} {p q : Level} {D : Trial}
    {a : AddressChoice H.vertices} {v r s x}
    (hl : legalChoice D H.skeleton a) (ho : OffStripChoice (p := p) (q := q) (H := H) D a)
    (ha : Located U (choiceAddress D H.skeleton a) v) (he : FreshExit U v r)
    (hx : H.skeleton.level x ∈ Icc q p) (ht : H.skeleton.level x < 1) :
    newChildCount U ((exitPair U V v r s).map Prod.fst) x = if a = .inl x then 1 else 0 := by
  refine (exit_count (V := V) (b := s) he ht).trans ?_
  have h := choice_at_tag hl ho ha hx
  by_cases ht' : a = .inl x
  · rw [ite_eq_left (h.2 ht'), ite_eq_left ht']
  · rw [ite_eq_right (fun e => ht' (h.1 e)), ite_eq_right ht']

private theorem newChildCount_singleton {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    (j : Fin (U.after.vertices+1)) (i : Fin (H.vertices+1)) :
    newChildCount U [j] i = if U.after.skeleton.parent j = U.keep.vertex i then 1 else 0 := by
  by_cases h : U.after.skeleton.parent j = U.keep.vertex i <;> simp [newChildCount, h]

private theorem newChildCount_append {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    (xs ys : List (Fin (U.after.vertices+1))) (i : Fin (H.vertices+1)) :
    newChildCount U (xs ++ ys) i = newChildCount U xs i + newChildCount U ys i := by
  simp [newChildCount, List.filter_append]

private theorem add_two_exits {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    {C : ExteriorCollapse p q H J} {U : AddressedAppend H} {V : AddressedAppend J}
    {xs i j i' j'} (hxs : OutsidePairs C U V xs)
    (hij : VertexPair C U V xs i j) (hij' : VertexPair C U V xs i' j')
    (hlevel : V.after.skeleton.level j = 1 ↔ U.after.skeleton.level i = 1)
    (hlevel' : V.after.skeleton.level j' = 1 ↔ U.after.skeleton.level i' = 1)
    (hu : FreshExit U i U.first) (hv : FreshExit V j V.first)
    (hu' : FreshExit U i' U.second) (hv' : FreshExit V j' V.second)
    (hdU : DistinctExitFields U i i') (hdV : DistinctExitFields V j j')
    (hn₁ : U.after.skeleton.level i ≠ 1 →
      U.after.skeleton.terminal U.first ∉ xs.map Prod.fst ∧
      V.after.skeleton.terminal V.first ∉ xs.map Prod.snd)
    (hn₂ : U.after.skeleton.level i' ≠ 1 →
      U.after.skeleton.terminal U.second ∉ xs.map Prod.fst ∧
      V.after.skeleton.terminal V.second ∉ xs.map Prod.snd) :
    let ys := xs ++ exitPair U V i U.first V.first ++ exitPair U V i' U.second V.second
    OutsidePairs C U V ys ∧
      VertexPair C U V ys (U.after.skeleton.terminal U.first) (V.after.skeleton.terminal V.first) ∧
      VertexPair C U V ys (U.after.skeleton.terminal U.second) (V.after.skeleton.terminal V.second) := by
  obtain ⟨hs, ht⟩ := add_exit hxs hij hlevel hu hv (fun hn => (hn₁ hn).1) (fun hn => (hn₁ hn).2)
  obtain ⟨hs', ht'⟩ := add_exit hs (vertexPair_mono (fun _ h => List.mem_append_left _ h) hij') hlevel'
    hu' hv' (by
      intro hn
      have he : U.after.skeleton.terminal U.second ≠ U.after.skeleton.terminal U.first := by
        intro he
        obtain ⟨e, h⟩ := hdU he.symm
        exact hn (e ▸ h)
      simp only [List.map_append, List.mem_append, not_or]
      refine ⟨(hn₂ hn).1, ?_⟩
      unfold exitPair
      split <;> simp [he])
    (by
      intro hn
      have he : V.after.skeleton.terminal V.second ≠ V.after.skeleton.terminal V.first := by
        intro he
        obtain ⟨e, h⟩ := hdV he.symm
        exact hn (hlevel'.1 (e ▸ h))
      simp only [List.map_append, List.mem_append, not_or]
      refine ⟨(hn₂ hn).2, ?_⟩
      unfold exitPair
      split <;> simp [he])
  exact ⟨hs', vertexPair_mono (fun _ h => List.mem_append_left _ h) ht, ht'⟩

private theorem cover_exit_member {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {attach : List (TreeAddress H.vertices)} {xs ys : List (Fin (U.after.vertices+1))} {x i}
    (hx : x = i ∨ x ∈ xs) (hi : (∃ b ∈ attach, Located U b i) ∨ i ∈ ys) (hs : xs ⊆ ys) :
    (∃ b ∈ attach, Located U b x) ∨ x ∈ ys := by
  rcases hx with rfl | hx
  · exact hi
  · exact Or.inr (hs hx)

private theorem choice_time_le {k l : ℕ} {p q : Level} {D : Trial}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J)
    (b : AddressChoice H.vertices) :
    (choiceAddress D J.skeleton (C.choice b)).2 ≤ (choiceAddress D H.skeleton b).2 := by
  rcases b with i | ⟨i, w⟩
  · exact collapse_level_le C i
  · exact le_rfl

private theorem first_append {k l : ℕ} {p q : Level} {D : Trial}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J)
    (A : AddressedSource D H) (B : AddressedSource D J)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (u : WithinMove H.vertices k) (hu : OffStripMove (p := p) (q := q) D H u) :
    let U := u.apply A
    let V := (C.move u).apply B
    ∃ C' : ExteriorCollapse p q U.after V.after,
      C'.early = U.keep.vertex C.early ∧ C'.late = U.keep.vertex C.late ∧
      (∀ i, C'.vertex (U.keep.vertex i) = V.keep.vertex (C.vertex i)) ∧
      (∀ i, C'.spin (U.keep.spin i) = V.keep.spin (C.spin i)) ∧
      C'.spin U.first = V.first ∧ C'.spin U.second = V.second ∧
      outgoingCount U.after.skeleton (U.keep.vertex C.early) =
        outgoingCount H.skeleton C.early + appendTagIncrement u C.early ∧
      outgoingCount U.after.skeleton (U.keep.vertex C.late) =
        outgoingCount H.skeleton C.late + appendTagIncrement u C.late := by
  cases u with
  | oldPair a b ne =>
      let U := A.oldPair a b ne
      let V := B.oldPair (C.spin a) (C.spin b) (fun h => ne (C.spin.injective h))
      obtain ⟨ha, hb, hc, hm⟩ := hA.1 a b ne
      obtain ⟨ha', hb', hc', hm'⟩ := hB.1 (C.spin a) (C.spin b) (fun h => ne (C.spin.injective h))
      exact finish_append C U V (.oldPair a b ne) [] (outsidePairs_nil C U V)
        (covers_vertices (D := D) [] (by simp) hc hc')
        (matched_kept_label C a ha ha') (matched_kept_label C b hb hb')
        (kept_terminal_pair C a ha ha') (kept_terminal_pair C b hb hb') hm hm'
        (fun _ _ => rfl) (fun _ _ => rfl)
  | oldFresh a b =>
      let U := A.oldFresh a b
      let V := B.oldFresh (C.spin a) (C.choice b)
      obtain ⟨hb, ho⟩ := hu
      have hb' := (collapse_choice_spec C b hb ho).2.2
      obtain ⟨i, hil, hkeep, huf, hcu, hmu⟩ := hA.2.1 a b hb
      obtain ⟨j, hjl, hkeep', hvf, hcv, hmv⟩ := hB.2.1 (C.spin a) (C.choice b) hb'
      have hp : RetainedVertexPair C U V i j := pair_choice C b hb ho hil hjl
      have hlevel := pair_level_one hp
      obtain ⟨hxs, ht₂⟩ := add_exit (outsidePairs_nil C U V) (Or.inl hp) hlevel huf hvf
        (by simp) (by simp)
      refine finish_append C U V (.oldFresh a b) _ hxs ?_ (matched_kept_label C a hkeep hkeep')
        (matched_fresh_label C huf hvf) (kept_terminal_pair C a hkeep hkeep') ht₂ hmu hmv ?_ ?_
      · refine covers_vertices (D := D) [b] ?_ (replace_extra hcu ?_) (replace_extra hcv ?_)
        · intro c hc
          obtain rfl := List.mem_singleton.1 hc
          exact ⟨i, j, hb, ho, hil, hjl⟩
        · intro x hx
          obtain rfl := List.mem_singleton.1 hx
          exact cover_exit_member (exit_left_cover (V := V) (b := V.second) huf)
            (Or.inl ⟨_, List.mem_cons_self, hil⟩) (fun _ h => h)
        · intro x hx
          obtain rfl := List.mem_singleton.1 hx
          exact cover_exit_member (exit_right_cover (U := U) (a := U.second) hlevel hvf)
            (Or.inl ⟨_, List.mem_cons_self, hjl⟩) (fun _ h => h)
      · intro f hf
        exact map_choice_marks C (hf i j (Or.inl hp)) C.nextMark b
      · intro x hx
        have ht := hx.2.trans_lt (collapse_late_lt_one C)
        exact exit_count_at_choice (U := U) (V := V) (s := V.second) hb ho hil huf hx ht
  | separate b c =>
      let U := A.separate b c
      let V := B.separate (C.choice b) (C.choice c)
      obtain ⟨hb, hc, hbo, hco⟩ := hu
      have hb' := (collapse_choice_spec C b hb hbo).2.2
      have hc' := (collapse_choice_spec C c hc hco).2.2
      obtain ⟨i, i', hil, hil', huf, huf', hdu, hcu, hmu⟩ := hA.2.2.1 b c hb hc
      obtain ⟨j, j', hjl, hjl', hvf, hvf', hdv, hcv, hmv⟩ := hB.2.2.1 _ _ hb' hc'
      have hp : RetainedVertexPair C U V i j := pair_choice C b hb hbo hil hjl
      have hp' : RetainedVertexPair C U V i' j' := pair_choice C c hc hco hil' hjl'
      have hlevel := pair_level_one hp
      have hlevel' := pair_level_one hp'
      obtain ⟨hxs, ht₁, ht₂⟩ := add_two_exits (outsidePairs_nil C U V)
        (Or.inl hp) (Or.inl hp') hlevel hlevel' huf hvf huf' hvf' hdu hdv (by simp) (by simp)
      refine finish_append C U V (.separate b c) _ hxs ?_ (matched_fresh_label C huf hvf)
        (matched_fresh_label C huf' hvf') ht₁ ht₂ hmu hmv ?_ ?_
      · refine covers_vertices (D := D) [b,c] ?_ (replace_extra hcu ?_) (replace_extra hcv ?_)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact ⟨i, j, hb, hbo, hil, hjl⟩
          · exact ⟨i', j', hc, hco, hil', hjl'⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact cover_exit_member (exit_left_cover (V := V) (b := V.first) huf)
              (Or.inl ⟨_, by simp, hil⟩) (by
                intro _ h
                simp only [List.map_append, List.nil_append]
                exact List.mem_append_left _ h)
          · exact cover_exit_member (exit_left_cover (V := V) (b := V.second) huf')
              (Or.inl ⟨_, by simp, hil'⟩) (by
                intro _ h
                simp only [List.map_append, List.nil_append]
                exact List.mem_append_right _ h)
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact cover_exit_member (exit_right_cover (U := U) (a := U.first) hlevel hvf)
              (Or.inl ⟨_, by simp, hjl⟩) (by
                intro _ h
                simp only [List.map_append, List.nil_append]
                exact List.mem_append_left _ h)
          · exact cover_exit_member (exit_right_cover (U := U) (a := U.second) hlevel' hvf')
              (Or.inl ⟨_, by simp, hjl'⟩) (by
                intro _ h
                simp only [List.map_append, List.nil_append]
                exact List.mem_append_right _ h)
      · intro f hf
        simp only [List.map_append, map_choice_marks C (hf i j (Or.inl hp)) C.nextMark b,
          map_choice_marks C (hf i' j' (Or.inl hp')) (congrArg (· + 1) C.nextMark) c]
      · intro x hx
        have ht := hx.2.trans_lt (collapse_late_lt_one C)
        simp only [List.nil_append, List.map_append, newChildCount_append, appendTagIncrement]
        exact congrArg₂ Nat.add
          (exit_count_at_choice (U := U) (V := V) (s := V.first) hb hbo hil huf hx ht)
          (exit_count_at_choice (U := U) (V := V) (s := V.second) hc hco hil' huf' hx ht)
  | same b =>
      let U := A.same b
      let V := B.same (C.choice b)
      obtain ⟨hb, ho⟩ := hu
      have hb' := (collapse_choice_spec C b hb ho).2.2
      obtain ⟨i, hil, huf, huf', hdu, hcu, hmu⟩ := hA.2.2.2.1 b hb
      obtain ⟨j, hjl, hvf, hvf', hdv, hcv, hmv⟩ := hB.2.2.2.1 _ hb'
      have hp : RetainedVertexPair C U V i j := pair_choice C b hb ho hil hjl
      have hlevel := pair_level_one hp
      obtain ⟨hxs, ht₁, ht₂⟩ := add_two_exits (outsidePairs_nil C U V)
        (Or.inl hp) (Or.inl hp) hlevel hlevel huf hvf huf' hvf' hdu hdv (by simp) (by simp)
      refine finish_append C U V (.same b) _ hxs ?_ (matched_fresh_label C huf hvf)
        (matched_fresh_label C huf' hvf') ht₁ ht₂ hmu hmv ?_ ?_
      · refine covers_vertices (D := D) [b] ?_ (replace_extra hcu ?_) (replace_extra hcv ?_)
        · intro a ha
          obtain rfl := List.mem_singleton.1 ha
          exact ⟨i, j, hb, ho, hil, hjl⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact cover_exit_member (exit_left_cover (V := V) (b := V.first) huf)
              (Or.inl ⟨_, List.mem_cons_self, hil⟩) (by
                intro _ h
                simp only [List.map_append, List.nil_append]
                exact List.mem_append_left _ h)
          · exact cover_exit_member (exit_left_cover (V := V) (b := V.second) huf')
              (Or.inl ⟨_, List.mem_cons_self, hil⟩) (by
                intro _ h
                simp only [List.map_append, List.nil_append]
                exact List.mem_append_right _ h)
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact cover_exit_member (exit_right_cover (U := U) (a := U.first) hlevel hvf)
              (Or.inl ⟨_, List.mem_cons_self, hjl⟩) (by
                intro _ h
                simp only [List.map_append, List.nil_append]
                exact List.mem_append_left _ h)
          · exact cover_exit_member (exit_right_cover (U := U) (a := U.second) hlevel hvf')
              (Or.inl ⟨_, List.mem_cons_self, hjl⟩) (by
                intro _ h
                simp only [List.map_append, List.nil_append]
                exact List.mem_append_right _ h)
      · intro f hf
        exact map_choice_marks C (hf i j (Or.inl hp)) C.nextMark b
      · intro x hx
        have ht := hx.2.trans_lt (collapse_late_lt_one C)
        simp only [List.nil_append, List.map_append, newChildCount_append, appendTagIncrement, two_mul]
        exact congrArg₂ Nat.add
          (exit_count_at_choice (U := U) (V := V) (s := V.first) hb ho hil huf hx ht)
          (exit_count_at_choice (U := U) (V := V) (s := V.second) hb ho hil huf' hx ht)
  | branch b w =>
      let U := A.branch b w
      let V := B.branch (C.choice b) w
      obtain ⟨hb, ho, hw, hlt, _⟩ := hu
      have hb' := (collapse_choice_spec C b hb ho).2.2
      obtain ⟨i, z, hil, hzo, hzl, _, hzp, huf, huf', hdu, hcu, hmu⟩ := hA.2.2.2.2.1 b w hb hw hlt
      obtain ⟨j, z', hjl, hzo', hzl', _, hzp', hvf, hvf', hdv, hcv, hmv⟩ :=
        hB.2.2.2.2.1 (C.choice b) w hb' hw ((choice_time_le C b).trans_lt hlt)
      have hp : RetainedVertexPair C U V i j := pair_choice C b hb ho hil hjl
      have hlevel := hzl'.trans hzl.symm
      have hbase : OutsidePairs C U V [(z,z')] :=
        outsidePairs_add (outsidePairs_nil C U V) (z,z') hzo hzo' (by simp) (by simp) hlevel
          (by change VertexPair C U V [] (U.after.skeleton.parent z) (V.after.skeleton.parent z')
              rw [hzp, hzp']
              exact Or.inl hp)
      have hpz : VertexPair C U V [(z,z')] z z' := Or.inr List.mem_cons_self
      have hzlevel : V.after.skeleton.level z' = 1 ↔ U.after.skeleton.level z = 1 := by rw [hlevel]
      have hnot (a : Fin U.arity) (b : Fin V.arity) (h : U.after.skeleton.level z ≠ 1) :
          U.after.skeleton.terminal a ∉ ([(z,z')].map Prod.fst) ∧
          V.after.skeleton.terminal b ∉ ([(z,z')].map Prod.snd) := by
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        exact ⟨fun e => h (e ▸ U.after.skeleton.ends a),
          fun e => h (hzlevel.1 (e ▸ V.after.skeleton.ends b))⟩
      obtain ⟨hxs, ht₁, ht₂⟩ := add_two_exits hbase hpz hpz hzlevel hzlevel
        huf hvf huf' hvf' hdu hdv (hnot _ _) (hnot _ _)
      refine finish_append C U V (.branch b w) _ hxs ?_ (matched_fresh_label C huf hvf)
        (matched_fresh_label C huf' hvf') ht₁ ht₂ hmu hmv ?_ ?_
      · refine covers_vertices (D := D) [b] ?_ (replace_extra hcu ?_) (replace_extra hcv ?_)
        · intro a ha
          obtain rfl := List.mem_singleton.1 ha
          exact ⟨i, j, hb, ho, hil, hjl⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact Or.inr (by simp)
          · exact cover_exit_member (exit_left_cover (V := V) (b := V.first) huf)
              (Or.inr (by simp)) (by
                intro _ h
                simp only [List.map_append]
                exact List.mem_append_left _ (List.mem_append_right _ h))
          · exact cover_exit_member (exit_left_cover (V := V) (b := V.second) huf')
              (Or.inr (by simp)) (by
                intro _ h
                simp only [List.map_append]
                exact List.mem_append_right _ h)
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact Or.inr (by simp)
          · exact cover_exit_member (exit_right_cover (U := U) (a := U.first) hzlevel hvf)
              (Or.inr (by simp)) (by
                intro _ h
                simp only [List.map_append]
                exact List.mem_append_left _ (List.mem_append_right _ h))
          · exact cover_exit_member (exit_right_cover (U := U) (a := U.second) hzlevel hvf')
              (Or.inr (by simp)) (by
                intro _ h
                simp only [List.map_append]
                exact List.mem_append_right _ h)
      · intro f hf
        have hz := hf z z' (Or.inr (by simp))
        simp only [List.map_append, map_choice_marks C (hf i j (Or.inl hp)) C.nextMark b,
          List.map_cons, List.map_nil, transportMark, C.nextMark, hz]
      · intro x hx
        have ht := hx.2.trans_lt (collapse_late_lt_one C)
        have hzpU : U.after.skeleton.parent z = i := hzp
        have hz0 : (if z = U.keep.vertex x then (1 : ℕ) else 0) = 0 :=
          ite_eq_right (outside_not_kept (U := U) hzo x)
        have h₁ := (exit_count (U := U) (V := V) (b := V.first) huf ht).trans hz0
        have h₂ := (exit_count (U := U) (V := V) (b := V.second) huf' ht).trans hz0
        have hz : newChildCount U [z] x = if b = .inl x then 1 else 0 := by
          rw [newChildCount_singleton, hzpU]
          simp only [choice_at_tag (U := U) hb ho hil hx]
        simp only [List.map_append, newChildCount_append, appendTagIncrement]
        exact (congrArg₂ Nat.add (congrArg₂ Nat.add hz h₁) h₂).trans (by simp)

end SKUpper

public theorem SKUpper.classifySignedTermsFirstAppendPreimages_of_deps :
    SKUpper.ClassifySignedTermsFirstAppendPreimagesStatement := by
  intro D p q A B C
  exact ⟨SKUpper.appendFiber_exact D C, fun u hu =>
    SKUpper.first_append C A.val.first B.val.first A.val.firstGeometry B.val.firstGeometry u hu⟩
