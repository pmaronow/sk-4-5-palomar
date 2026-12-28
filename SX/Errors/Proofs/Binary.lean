module
public import SX.Errors.Statements.Current

namespace SKSharp.Errors.Proofs

open SKSharp Heat Heat.MarkedNames SKSharp.Scalar SKUpper

section Helpers

variable {X : Type}

mutual
  private theorem errB_retime_labels_tree (g : Heat.ClockLevel → Heat.ClockLevel) (T : CompactTree X) :
      (T.retimeClocks g).labels = T.labels := by
    cases T with
    | leaf A => rfl
    | fork q cs => exact errB_retime_labels_forest g cs
  termination_by structural T

  private theorem errB_retime_labels_forest (g : Heat.ClockLevel → Heat.ClockLevel) (cs : CompactForest X) :
      CompactTree.forestLabels (cs.retimeClocks g) = CompactTree.forestLabels cs := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      show (T.retimeClocks g).labels + CompactTree.forestLabels (ts.retimeClocks g) =
        T.labels + CompactTree.forestLabels ts
      rw [errB_retime_labels_tree g T, errB_retime_labels_forest g ts]
  termination_by structural cs
end

mutual
  private theorem errB_retime_size_tree (g : Heat.ClockLevel → Heat.ClockLevel) (T : CompactTree X) :
      (T.retimeClocks g).size = T.size := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      show 1 + (cs.retimeClocks g).size = 1 + cs.size
      rw [errB_retime_size_forest g cs]
  termination_by structural T

  private theorem errB_retime_size_forest (g : Heat.ClockLevel → Heat.ClockLevel) (cs : CompactForest X) :
      (cs.retimeClocks g).size = cs.size := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      show (T.retimeClocks g).size + (ts.retimeClocks g).size = T.size + ts.size
      rw [errB_retime_size_tree g T, errB_retime_size_forest g ts]
  termination_by structural cs
end

mutual
  private theorem errB_sel_labels_tree (K : X → Bool) (T : CompactTree X) :
      (selectTreeMarks K T).labels = T.labels.filter (fun z => K z = true) := by
    cases T with
    | leaf A => rfl
    | fork q cs => exact errB_sel_labels_forest K cs
  termination_by structural T

  private theorem errB_sel_labels_forest (K : X → Bool) (cs : CompactForest X) :
      CompactTree.forestLabels (selectForestMarks K cs) =
        (CompactTree.forestLabels cs).filter (fun z => K z = true) := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      show (selectTreeMarks K T).labels + CompactTree.forestLabels (selectForestMarks K ts) =
        (T.labels + CompactTree.forestLabels ts).filter (fun z => K z = true)
      rw [errB_sel_labels_tree K T, errB_sel_labels_forest K ts, Multiset.filter_add]
  termination_by structural cs
end

private theorem errB_odd_retime (g : Heat.ClockLevel → Heat.ClockLevel) (K : X → Bool)
    (T : CompactTree X) :
    SKSharp.errOddChild K (T.retimeClocks g) ↔ Odd (T.labels.filter (fun z => K z = true)).card := by
  unfold SKSharp.errOddChild
  rw [errB_sel_labels_tree, errB_retime_labels_tree]

private theorem errB_card_keepPair [DecidableEq X] (x y : X) (hxy : x ≠ y) (m : Multiset X) :
    (m.filter (fun z => keepPair x y z = true)).card = m.count x + m.count y := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.filter_cons, Multiset.card_add, ih]
    simp only [Multiset.count_cons, @eq_comm _ x a, @eq_comm _ y a]
    by_cases h1 : a = x <;> by_cases h2 : a = y <;> simp_all [keepPair] <;> omega

private theorem errB_keep_disj [DecidableEq X] {x y a b : X} (h1 : x ≠ a) (h2 : x ≠ b)
    (h3 : y ≠ a) (h4 : y ≠ b) (z : X) (hz : keepPair x y z = true) : keepPair a b z ≠ true := by
  intro hz'
  simp only [keepPair, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at hz hz'
  rcases hz with rfl | rfl <;> rcases hz' with h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h

private theorem errB_card_triple [DecidableEq X] (A B C : X → Bool)
    (hAB : ∀ z, A z = true → B z ≠ true) (hAC : ∀ z, A z = true → C z ≠ true)
    (hBC : ∀ z, B z = true → C z ≠ true) (m : Multiset X) :
    (m.filter (fun z => errTripleMask A B C z = true)).card =
      (m.filter (fun z => A z = true)).card + (m.filter (fun z => B z = true)).card +
        (m.filter (fun z => C z = true)).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.filter_cons, Multiset.card_add, ih]
    by_cases hA : A a = true <;> by_cases hB : B a = true <;> by_cases hC : C a = true <;>
      simp_all [errTripleMask] <;> omega

private theorem errB_count_zero_of_not_both [DecidableEq X] {m : Multiset X} {x y : X}
    (h : ¬(x ∈ m ∧ y ∈ m)) : m.count x = 0 ∨ m.count y = 0 := by
  by_cases hx : m.count x = 0
  · exact Or.inl hx
  · right
    by_contra hy
    exact h ⟨Multiset.count_ne_zero.mp hx, Multiset.count_ne_zero.mp hy⟩

private theorem errB_pair [DecidableEq X] {m n : Multiset X} {x y : X} (hxy : x ≠ y)
    (hx : m.count x + n.count x = 1) (hy : m.count y + n.count y = 1)
    (hm : ¬(x ∈ m ∧ y ∈ m)) (hn : ¬(x ∈ n ∧ y ∈ n)) :
    (m.filter (fun z => keepPair x y z = true)).card = 1 ∧
      (n.filter (fun z => keepPair x y z = true)).card = 1 := by
  rw [errB_card_keepPair x y hxy, errB_card_keepPair x y hxy]
  have h1 := errB_count_zero_of_not_both hm
  have h2 := errB_count_zero_of_not_both hn
  omega

private theorem errB_total [DecidableEq X] {m n L : Multiset X} (hl : m + n = L) (hnd : L.Nodup)
    {e : X} (he : e ∈ L) : m.count e + n.count e = 1 := by
  rw [← Multiset.count_add, hl, Multiset.count_eq_one_of_mem hnd he]

private theorem errB_inl_ne_mark {O : Type} (x : O) (j : ℕ) (b : Bool) :
    (Sum.inl x : O ⊕ (ℕ × Bool)) ≠ mark j b := by
  intro h
  simp [mark] at h

private theorem errB_mark_ne {O : Type} {i l : ℕ} (hil : i ≠ l) (b c : Bool) :
    mark (O := O) i b ≠ mark l c :=
  fun h => hil (congrArg Prod.fst (Sum.inr.inj h))

end Helpers

public theorem Binary : SKSharp.ErrBinaryStatement := by
  intro r i l hil U hO hA hlen
  obtain ⟨Y0, Z0, rfl⟩ : ∃ (Y0 Z0 : CompactTree r.X),
      U = CompactForest.cons Y0 (CompactForest.cons Z0 CompactForest.nil) := by
    rcases U with _ | ⟨Y0, _ | ⟨Z0, _ | ⟨W, Ws⟩⟩⟩
    · simp only [CompactForest.length] at hlen; omega
    · simp only [CompactForest.length] at hlen; omega
    · exact ⟨Y0, Z0, rfl⟩
    · simp only [CompactForest.length] at hlen; omega
  have hsz : Y0.size + Z0.size ≤ 10 := by
    have h := hO.size
    simp only [CompactForest.size, add_zero] at h
    omega
  have hP : CompactTree.forestLabels r.P = r.u ::ₘ r.v ::ₘ 0 := rfl
  have hT : (↑(r.tags i l) : Multiset r.X) =
      mark i false ::ₘ mark i true ::ₘ mark l false ::ₘ mark l true ::ₘ 0 := rfl
  have hl : Y0.labels + Z0.labels =
      mark i false ::ₘ mark i true ::ₘ mark l false ::ₘ mark l true ::ₘ (r.u ::ₘ r.v ::ₘ 0) := by
    have h := hO.labels
    rw [hT, hP] at h
    simpa only [CompactTree.forestLabels, CompactTree.labels, add_zero, Multiset.cons_add,
      Multiset.zero_add] using h

  have f1 : (mark i false : r.X) ≠ mark i true := mark_distinct i
  have f2 : (mark i false : r.X) ≠ mark l false := errB_mark_ne hil false false
  have f3 : (mark i false : r.X) ≠ mark l true := errB_mark_ne hil false true
  have f4 : (mark i false : r.X) ≠ r.u := fun h => errB_inl_ne_mark r.a i false h.symm
  have f5 : (mark i false : r.X) ≠ r.v := fun h => errB_inl_ne_mark r.b i false h.symm
  have f6 : (mark i true : r.X) ≠ mark l false := errB_mark_ne hil true false
  have f7 : (mark i true : r.X) ≠ mark l true := errB_mark_ne hil true true
  have f8 : (mark i true : r.X) ≠ r.u := fun h => errB_inl_ne_mark r.a i true h.symm
  have f9 : (mark i true : r.X) ≠ r.v := fun h => errB_inl_ne_mark r.b i true h.symm
  have f10 : (mark l false : r.X) ≠ mark l true := mark_distinct l
  have f11 : (mark l false : r.X) ≠ r.u := fun h => errB_inl_ne_mark r.a l false h.symm
  have f12 : (mark l false : r.X) ≠ r.v := fun h => errB_inl_ne_mark r.b l false h.symm
  have f13 : (mark l true : r.X) ≠ r.u := fun h => errB_inl_ne_mark r.a l true h.symm
  have f14 : (mark l true : r.X) ≠ r.v := fun h => errB_inl_ne_mark r.b l true h.symm
  have f15 : r.u ≠ r.v := by
    intro h
    simp [ErrRow.u, ErrRow.v, ErrRow.a, ErrRow.b] at h
  have hnd : (mark i false ::ₘ mark i true ::ₘ mark l false ::ₘ mark l true ::ₘ
      (r.u ::ₘ r.v ::ₘ 0) : Multiset r.X).Nodup := by
    simp [Multiset.nodup_cons, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15]

  have cu := errB_total hl hnd (e := r.u) (by simp)
  have cv := errB_total hl hnd (e := r.v) (by simp)
  have cp1 := errB_total hl hnd (e := mark i false) (by simp)
  have cp2 := errB_total hl hnd (e := mark i true) (by simp)
  have cq1 := errB_total hl hnd (e := mark l false) (by simp)
  have cq2 := errB_total hl hnd (e := mark l true) (by simp)

  have sUV := hO.protectedRoot.apart
  simp only [separatedAtFork, and_true] at sUV
  obtain ⟨sU1, sU2⟩ := sUV
  have sI := hA.first
  simp only [separatedAtFork, and_true] at sI
  obtain ⟨sI1, sI2⟩ := sI
  have sL := hA.second
  simp only [separatedAtFork, and_true] at sL
  obtain ⟨sL1, sL2⟩ := sL
  obtain ⟨pU1, pU2⟩ := errB_pair f15 cu cv sU1 sU2
  obtain ⟨pI1, pI2⟩ := errB_pair f1 cp1 cp2 sI1 sI2
  obtain ⟨pL1, pL2⟩ := errB_pair f10 cq1 cq2 sL1 sL2
  have hAB : ∀ z, keepPair r.u r.v z = true → keepPair (mark i false) (mark i true) z ≠ true :=
    fun z hz => errB_keep_disj (fun h => f4 h.symm) (fun h => f8 h.symm)
      (fun h => f5 h.symm) (fun h => f9 h.symm) z hz
  have hAC : ∀ z, keepPair r.u r.v z = true → keepPair (mark l false) (mark l true) z ≠ true :=
    fun z hz => errB_keep_disj (fun h => f11 h.symm) (fun h => f13 h.symm)
      (fun h => f12 h.symm) (fun h => f14 h.symm) z hz
  have hBC : ∀ z, keepPair (mark i false) (mark i true) z = true →
      keepPair (mark l false) (mark l true) z ≠ true :=
    fun z hz => errB_keep_disj f2 f3 f6 f7 z hz
  refine ⟨Y0.retimeClocks (varianceMap r.D), Z0.retimeClocks (varianceMap r.D), rfl, ?_⟩
  unfold ErrRow.binary
  simp only [errB_retime_size_tree, errB_odd_retime, SKSharp.errOddBoth, ErrRow.maskA,
    ErrRow.maskI]
  refine ⟨by omega, by omega, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [pU1]; exact odd_one
  · rw [pU2]; exact odd_one
  · rw [pI1]; exact odd_one
  · rw [pI2]; exact odd_one
  · rw [pL1]; exact odd_one
  · rw [pL2]; exact odd_one
  · rw [errB_card_triple (keepPair r.u r.v) (keepPair (mark i false) (mark i true))
      (keepPair (mark l false) (mark l true)) hAB hAC hBC, pU1, pI1, pL1]
    exact ⟨1, rfl⟩
  · rw [errB_card_triple (keepPair r.u r.v) (keepPair (mark i false) (mark i true))
      (keepPair (mark l false) (mark l true)) hAB hAC hBC, pU2, pI2, pL2]
    exact ⟨1, rfl⟩

end SKSharp.Errors.Proofs
