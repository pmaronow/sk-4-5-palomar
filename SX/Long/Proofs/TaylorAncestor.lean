module
public import SX.Long.Statements.TaylorCubic

namespace SKSharp.Long.Proofs

variable {Y : Type}

private def ancChildren : SKSharp.Heat.CompactForest Y → List (SKSharp.Heat.CompactTree Y)
  | .nil => []
  | .cons t ts => t :: ancChildren ts

private def cnt (keep : Y → Bool) (T : SKSharp.Heat.CompactTree Y) : ℕ :=
  (T.labels.filter (fun x => keep x = true)).card

private theorem card_forest (keep : Y → Bool) (F : SKSharp.Heat.CompactForest Y) :
    ((SKSharp.Heat.CompactTree.forestLabels F).filter (fun x => keep x = true)).card =
      ((ancChildren F).map (cnt keep)).sum := by
  induction F using SKSharp.Heat.CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [SKSharp.Heat.CompactTree.forestLabels, ancChildren]
  | cons t ts _ ih =>
    show ((SKSharp.Heat.CompactTree.labels t + SKSharp.Heat.CompactTree.forestLabels ts).filter
        (fun x => keep x = true)).card =
      ((SKSharp.Heat.CompactTree.labels t).filter (fun x => keep x = true)).card +
        ((ancChildren ts).map (cnt keep)).sum
    rw [Multiset.filter_add, Multiset.card_add, ih]

private theorem cnt_fork (keep : Y → Bool) (q : SKSharp.Heat.ClockLevel)
    (F : SKSharp.Heat.CompactForest Y) :
    cnt keep (.fork q F) = ((ancChildren F).map (cnt keep)).sum :=
  card_forest keep F

private theorem ancChildren_append (l r : SKSharp.Heat.CompactForest Y) :
    ancChildren (l.append r) = ancChildren l ++ ancChildren r := by
  induction l using SKSharp.Heat.CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [SKSharp.Heat.CompactForest.append, ancChildren]
  | cons t ts _ ih => simp [SKSharp.Heat.CompactForest.append, ancChildren, ih]

private theorem indexed_cons (t : SKSharp.Heat.CompactTree Y) (ts : SKSharp.Heat.CompactForest Y) :
    SKSharp.Thermal.indexedForest
        (fun x : Fin (ancChildren (.cons t ts)).length => (ancChildren (.cons t ts)).get x) =
      .cons t (SKSharp.Thermal.indexedForest
        (fun x : Fin (ancChildren ts).length => (ancChildren ts).get x)) := rfl

private theorem indexed_anc (F : SKSharp.Heat.CompactForest Y) :
    SKSharp.Thermal.indexedForest
        (fun x : Fin (ancChildren F).length => (ancChildren F).get x) = F := by
  induction F using SKSharp.Heat.CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons t ts _ ih => rw [indexed_cons, ih]

private theorem ordF_nil (q : SKSharp.Heat.ClockLevel) :
    SKSharp.Heat.CompactTree.orderedForest q (SKSharp.Heat.CompactForest.nil : SKSharp.Heat.CompactForest Y)
      ↔ True := Iff.rfl

private theorem ordF_cons (q : SKSharp.Heat.ClockLevel) (t : SKSharp.Heat.CompactTree Y)
    (ts : SKSharp.Heat.CompactForest Y) :
    SKSharp.Heat.CompactTree.orderedForest q (.cons t ts) ↔
      ((∀ r cs, t = .fork r cs → q < r) ∧ SKSharp.Heat.CompactTree.orderedForks t ∧
        SKSharp.Heat.CompactTree.orderedForest q ts) := Iff.rfl

private theorem ordF_fork (q : SKSharp.Heat.ClockLevel) (ts : SKSharp.Heat.CompactForest Y) :
    SKSharp.Heat.CompactTree.orderedForks (.fork q ts) ↔
      SKSharp.Heat.CompactTree.orderedForest q ts := Iff.rfl

private theorem ordF_append (q : SKSharp.Heat.ClockLevel) (l r : SKSharp.Heat.CompactForest Y) :
    SKSharp.Heat.CompactTree.orderedForest q (l.append r) ↔
      SKSharp.Heat.CompactTree.orderedForest q l ∧ SKSharp.Heat.CompactTree.orderedForest q r := by
  induction l using SKSharp.Heat.CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil =>
    show SKSharp.Heat.CompactTree.orderedForest q r ↔
      SKSharp.Heat.CompactTree.orderedForest q (SKSharp.Heat.CompactForest.nil : SKSharp.Heat.CompactForest Y) ∧
        SKSharp.Heat.CompactTree.orderedForest q r
    rw [ordF_nil]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons t ts _ ih =>
    show SKSharp.Heat.CompactTree.orderedForest q (.cons t (ts.append r)) ↔
      SKSharp.Heat.CompactTree.orderedForest q (.cons t ts) ∧
        SKSharp.Heat.CompactTree.orderedForest q r
    rw [ordF_cons, ordF_cons, ih]
    tauto

private theorem level_lt (u : SKSharp.Heat.ClockLevel) (ws : SKSharp.Heat.CompactForest Y)
    (S : SKSharp.Heat.Spine Y) :
    ∀ (q : SKSharp.Heat.ClockLevel) (L R : SKSharp.Heat.CompactForest Y),
      SKSharp.Heat.CompactTree.orderedForest q
        (L.append (.cons (S.plug (.fork u ws)) R)) → q < u := by
  induction S with
  | hole =>
    intro q L R h
    have h2 := ((ordF_append q L _).1 h).2
    rw [ordF_cons] at h2
    exact h2.1 u ws rfl
  | fork q2 L2 S2 R2 ih =>
    intro q L R h
    have h2 := ((ordF_append q L _).1 h).2
    rw [ordF_cons] at h2
    have hlt : q < q2 := h2.1 q2 (L2.append (.cons (S2.plug (.fork u ws)) R2)) rfl
    have hO : SKSharp.Heat.CompactTree.orderedForest q2
        (L2.append (.cons (S2.plug (.fork u ws)) R2)) :=
      (ordF_fork q2 _).1 h2.2.1
    exact lt_trans hlt (ih q2 L2 R2 hO)

private theorem odd_list_index (f : SKSharp.Heat.CompactTree Y → ℕ) :
    ∀ B : List (SKSharp.Heat.CompactTree Y), Odd ((B.map f).sum) →
      ∃ b : Fin B.length, Odd (f (B.get b))
  | [], h => by simp [Nat.odd_iff] at h
  | y :: B, h => by
    by_cases hy : Odd (f y)
    · exact ⟨⟨0, by simp⟩, hy⟩
    · have h' : Odd ((B.map f).sum) := by
        simp only [List.map_cons, List.sum_cons, Nat.odd_iff] at h hy ⊢
        omega
      obtain ⟨b, hb⟩ := odd_list_index f B h'
      exact ⟨⟨b.val + 1, by simp only [List.length_cons]; have := b.isLt; omega⟩, hb⟩

private theorem odd_split_index (f : SKSharp.Heat.CompactTree Y → ℕ)
    (C : SKSharp.Heat.CompactTree Y) (B : List (SKSharp.Heat.CompactTree Y)) :
    ∀ A : List (SKSharp.Heat.CompactTree Y), Odd ((A.map f).sum + (B.map f).sum) →
      ∃ j : Fin (A ++ C :: B).length, j.val ≠ A.length ∧ Odd (f ((A ++ C :: B).get j)) := by
  intro A
  induction A with
  | nil =>
    intro h
    simp only [List.map_nil, List.sum_nil, zero_add] at h
    obtain ⟨b, hb⟩ := odd_list_index f B h
    refine ⟨⟨b.val + 1, ?_⟩, ?_, hb⟩
    · simp only [List.nil_append, List.length_cons]
      have := b.isLt
      omega
    · simp
  | cons x A ih =>
    intro h
    by_cases hx : Odd (f x)
    · refine ⟨⟨0, ?_⟩, ?_, hx⟩
      · simp
      · simp
    · have h' : Odd ((A.map f).sum + (B.map f).sum) := by
        simp only [List.map_cons, List.sum_cons, Nat.odd_iff] at h hx ⊢
        omega
      obtain ⟨j, hj1, hj2⟩ := ih h'
      refine ⟨⟨j.val + 1, ?_⟩, ?_, hj2⟩
      · have := j.isLt
        simp only [List.cons_append, List.length_cons]
        omega
      · simp only [List.length_cons]
        omega

private theorem get_middle (A B : List (SKSharp.Heat.CompactTree Y)) (C : SKSharp.Heat.CompactTree Y) :
    (A ++ C :: B).get ⟨A.length, by simp only [List.length_append, List.length_cons]; omega⟩ = C := by
  induction A with
  | nil => rfl
  | cons x A ih => exact ih

private theorem odd_mid_pair (f : SKSharp.Heat.CompactTree Y → ℕ)
    (ts A B : List (SKSharp.Heat.CompactTree Y)) (C : SKSharp.Heat.CompactTree Y)
    (hts : ts = A ++ C :: B)
    (h : Odd ((A.map f).sum + (B.map f).sum)) :
    ∃ i j : Fin ts.length, i ≠ j ∧ ts.get i = C ∧ Odd (f (ts.get j)) := by
  subst hts
  obtain ⟨j, hj1, hj2⟩ := odd_split_index f C B A h
  refine ⟨⟨A.length, ?_⟩, j, ?_, get_middle A B C, hj2⟩
  · simp only [List.length_append, List.length_cons]
    omega
  · intro hij
    apply hj1
    exact (congrArg Fin.val hij).symm

private theorem ancestor_core (u : SKSharp.Heat.ClockLevel) (keep : SKSharp.Long.Taylor.X → Bool)
    (V U : SKSharp.Heat.CompactTree SKSharp.Long.Taylor.X) (hU : Odd (cnt keep U))
    (S : SKSharp.Heat.Spine SKSharp.Long.Taylor.X) :
    SKSharp.Heat.CompactTree.orderedForks (S.plug (.fork u (.cons V (.cons U .nil)))) →
      Odd (cnt keep (S.plug (.fork u (.cons V (.cons U .nil))))) ∨
        SKSharp.Long.Taylor.OddPair (S.plug (.fork u (.cons V (.cons U .nil)))) u keep := by
  induction S with
  | hole =>
    intro _
    by_cases hV : Odd (cnt keep V)
    · right
      unfold SKSharp.Long.Taylor.OddPair
      refine ⟨u, SKSharp.Heat.Spine.hole, 2, ![V, U], 0, 1, le_refl u, ?_, by decide, hV, hU⟩
      rfl
    · left
      show Odd (cnt keep (.fork u (.cons V (.cons U .nil))))
      have hc : cnt keep (.fork u (.cons V (.cons U .nil))) = cnt keep V + cnt keep U := by
        rw [cnt_fork]
        simp [ancChildren]
      rw [hc]
      simp only [Nat.odd_iff] at hV hU ⊢
      omega
  | fork q1 L S1 R ih =>
    intro hO
    have hO' : SKSharp.Heat.CompactTree.orderedForest q1
        (L.append (.cons (S1.plug (.fork u (.cons V (.cons U .nil)))) R)) := hO
    have hqu : q1 < u := level_lt u (.cons V (.cons U .nil)) S1 q1 L R hO'
    have hC'O : SKSharp.Heat.CompactTree.orderedForks (S1.plug (.fork u (.cons V (.cons U .nil)))) :=
      ((ordF_cons _ _ _).1 ((ordF_append _ _ _).1 hO').2).2.1
    show Odd (cnt keep (.fork q1 (L.append (.cons (S1.plug (.fork u (.cons V (.cons U .nil)))) R)))) ∨
      SKSharp.Long.Taylor.OddPair
        (.fork q1 (L.append (.cons (S1.plug (.fork u (.cons V (.cons U .nil)))) R))) u keep
    rcases ih hC'O with hC | hP
    · by_cases hT : Odd (cnt keep
          (.fork q1 (L.append (.cons (S1.plug (.fork u (.cons V (.cons U .nil)))) R))))
      · exact Or.inl hT
      · right
        have hts : ancChildren (L.append (.cons (S1.plug (.fork u (.cons V (.cons U .nil)))) R)) =
            ancChildren L ++ (S1.plug (.fork u (.cons V (.cons U .nil)))) :: ancChildren R := by
          simp [ancChildren_append, ancChildren]
        have hcnt : cnt keep
            (.fork q1 (L.append (.cons (S1.plug (.fork u (.cons V (.cons U .nil)))) R))) =
            ((ancChildren L).map (cnt keep)).sum +
              cnt keep (S1.plug (.fork u (.cons V (.cons U .nil)))) +
              ((ancChildren R).map (cnt keep)).sum := by
          rw [cnt_fork, ancChildren_append]
          simp only [ancChildren, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          omega
        have hodd : Odd (((ancChildren L).map (cnt keep)).sum +
            ((ancChildren R).map (cnt keep)).sum) := by
          rw [hcnt] at hT
          simp only [Nat.odd_iff] at hT hC ⊢
          omega
        obtain ⟨i, j, hij, hiC, hjO⟩ := odd_mid_pair (cnt keep)
          (ancChildren (L.append (.cons (S1.plug (.fork u (.cons V (.cons U .nil)))) R)))
          (ancChildren L) (ancChildren R) (S1.plug (.fork u (.cons V (.cons U .nil)))) hts hodd
        unfold SKSharp.Long.Taylor.OddPair
        refine ⟨q1, SKSharp.Heat.Spine.hole,
          (ancChildren (L.append (.cons (S1.plug (.fork u (.cons V (.cons U .nil)))) R))).length,
          fun x => (ancChildren (L.append (.cons (S1.plug (.fork u (.cons V (.cons U .nil)))) R))).get x,
          i, j, le_of_lt hqu, ?_, hij, ?_, ?_⟩
        · exact congrArg (SKSharp.Heat.CompactTree.fork q1) (indexed_anc _).symm
        · show Odd (cnt keep ((ancChildren (L.append (.cons (S1.plug (.fork u (.cons V (.cons U .nil)))) R))).get i))
          rw [hiC]
          exact hC
        · show Odd (cnt keep ((ancChildren (L.append (.cons (S1.plug (.fork u (.cons V (.cons U .nil)))) R))).get j))
          exact hjO
    · obtain ⟨q, S', k, U', i, j, hq, hEq, hij, hi, hj⟩ := hP
      right
      unfold SKSharp.Long.Taylor.OddPair
      refine ⟨q, SKSharp.Heat.Spine.fork q1 L S' R, k, U', i, j, hq, ?_, hij, hi, hj⟩
      show SKSharp.Heat.CompactTree.fork q1 (L.append (.cons (S1.plug (.fork u (.cons V (.cons U .nil)))) R)) =
        SKSharp.Heat.CompactTree.fork q1 (L.append (.cons (S'.plug (SKSharp.Thermal.indexedFork q U')) R))
      rw [hEq]

public theorem TaylorAncestor : SKSharp.Long.Taylor.AncestorStatement := by
  unfold SKSharp.Long.Taylor.AncestorStatement
  intro T u keep hord hnot hB
  unfold SKSharp.Long.Taylor.OddBranch at hB
  obtain ⟨S, V, U, hT, hU⟩ := hB
  subst hT
  rcases ancestor_core u keep V U hU S hord with h | h
  · exact (hnot h).elim
  · exact h

end SKSharp.Long.Proofs
