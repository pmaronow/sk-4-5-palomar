module
public import KCompactWindowFrame
public import KScalarSpineMovement
public import SpineOrder

@[expose] public section

open Set Paper
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open SKSharp.Scalar SKSharp.Thermal

variable {X : Type}

private theorem orderedForest_append_right (a : ClockLevel) (L R : CompactForest X)
    (h : Deletion.OrderedForest a (L.append R)) : Deletion.OrderedForest a R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact h
  | cons T ts _ ih => exact ih h.2

private theorem strictForest_append_right (a : ClockLevel) (L R : CompactForest X)
    (h : CompactTree.orderedForest a (L.append R)) : CompactTree.orderedForest a R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact h
  | cons T ts _ ih => exact ih h.2.2

theorem Spine.ordered_plug_split (a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (h : Deletion.Ordered a (S.plug T)) : scalarSpineOrdered a S ∧ Deletion.Ordered (S.cut a) T := by
  induction S generalizing a with
  | hole => exact ⟨trivial,h⟩
  | fork q L S R ih =>
    obtain ⟨hS,hT⟩ := ih q (orderedForest_append_right q L (.cons (S.plug T) R) h.2).1
    exact ⟨⟨h.1,hS⟩,hT⟩

theorem Spine.strict_plug_split (S : Spine X) (T : CompactTree X)
    (h : (S.plug T).orderedForks) : T.orderedForks := by
  induction S with
  | hole => exact h
  | fork q L S R ih =>
    exact ih (strictForest_append_right q L (.cons (S.plug T) R) h).2.1

theorem Spine.cut_avoidsWindow (J : Set ClockLevel) (a : ClockLevel) (S : Spine X)
    (ha : a ∉ J) (hS : S.avoidsWindow J) : S.cut a ∉ J := by
  induction S generalizing a with
  | hole => exact ha
  | fork q L S R ih => exact ih q hS.1 hS.2.2.1

theorem CompactForest.exists_indexedForest (cs : CompactForest X) :
    ∃ n : ℕ, ∃ T : Fin n → CompactTree X, indexedForest T = cs := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact ⟨0,Fin.elim0,rfl⟩
  | cons t ts _ ih =>
    obtain ⟨n,T,hT⟩ := ih
    refine ⟨n+1,Fin.cons t T,?_⟩
    simp only [indexedForest,Fin.cons_zero,Fin.cons_succ,hT]

theorem CompactForest.ordered_indexed_child (a : ClockLevel) {n : ℕ} (T : Fin n → CompactTree X)
    (hT : CompactTree.orderedForest a (indexedForest T)) (i : Fin n) :
    CompactTree.orderedForest a (.cons (T i) .nil) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have he : CompactTree.orderedForest a (.cons (T 0) (indexedForest fun j : Fin n => T j.succ)) := hT
    refine Fin.cases ⟨he.1,he.2.1,trivial⟩ (fun j => ?_) i
    exact ih (fun i => T i.succ) he.2.2 j

mutual
  theorem CompactTree.forksAfter_of_orderedForest_child (a : ClockLevel) (T : CompactTree X)
      (h : CompactTree.orderedForest a (.cons T .nil)) : T.forksAfter a := by
    cases T with
    | leaf A => trivial
    | fork r cs =>
      have har : a < r := h.1 r cs rfl
      exact ⟨har,CompactForest.forestAfter_of_orderedForest a r har.le cs h.2.1⟩
  termination_by structural T

  theorem CompactForest.forestAfter_of_orderedForest (a p : ClockLevel) (hap : a ≤ p) (cs : CompactForest X)
      (hcs : CompactTree.orderedForest p cs) : CompactTree.forestAfter a cs := by
    cases cs with
    | nil => trivial
    | cons T ts =>
      refine ⟨CompactTree.forksAfter_of_orderedForest_child a T
        ⟨fun r ds he => hap.trans_lt (hcs.1 r ds he),hcs.2.1,trivial⟩,
        CompactForest.forestAfter_of_orderedForest a p hap ts hcs.2.2⟩
  termination_by structural cs
end

set_option maxHeartbeats 1000000 in

theorem CompactTree.window_moving_frame (a l q u : ClockLevel) (ha : a ≤ l)
    (hq : q ∈ Ioo l u) (T : CompactTree X) (hT : Deletion.Ordered a T)
    (hS : T.orderedForks) (hW : T.windowForks (Ioo l u) = q ::ₘ 0) :
    ∃ (S : Spine X) (n : ℕ) (F : Fin n → CompactTree X),
      S.avoidsWindow (Ioo l u) ∧ scalarSpineOrdered a S ∧ S.cut a ≤ l ∧
      T = S.plug (indexedFork q F) ∧
      (indexedForest F).windowForks (Ioo l u) = 0 ∧
      (∀ i, CompactTree.orderedForest q (.cons (F i) .nil)) ∧
      ∀ i r ds, F i = .fork r ds → u ≤ r := by
  obtain ⟨S,cs,hE,hWin,hcs⟩ := CompactTree.windowFork_unique_spine (Ioo l u) q T hW
  obtain ⟨n,F,hF⟩ := cs.exists_indexedForest
  have hH : T = S.plug (indexedFork q F) := by simp only [indexedFork,hF,hE]
  rw [hH] at hT hS
  obtain ⟨hSord,hRoot⟩ := S.ordered_plug_split a (indexedFork q F) hT
  have hCut : S.cut a ≤ q := hRoot.1
  have hCut' : S.cut a ≤ l := by
    have hs := S.cut_avoidsWindow (Ioo l u) a (fun h => (not_lt_of_ge ha) h.1) hWin
    exact le_of_not_gt fun he => hs ⟨he,hCut.trans_lt hq.2⟩
  have hFOrd : CompactTree.orderedForest q (indexedForest F) := S.strict_plug_split (indexedFork q F) hS
  have hOrd (i : Fin n) := CompactForest.ordered_indexed_child q F hFOrd i
  have hZ : (indexedForest F).windowForks (Ioo l u) = 0 := hF ▸ hcs
  refine ⟨S,n,F,hWin,hSord,hCut',hH,hZ,hOrd,?_⟩
  intro i r ds he
  have hqr := (hOrd i).1 r ds he
  have hmem : r ∈ CompactTree.forestForkNodes (indexedForest F) := by
    have hAux {n : ℕ} (G : Fin n → CompactTree X) (j : Fin n) (z : ClockLevel)
        (hz : z ∈ (G j).forkNodes) : z ∈ CompactTree.forestForkNodes (indexedForest G) := by
      induction n with
      | zero => exact Fin.elim0 j
      | succ n ih =>
        cases j using Fin.cases with
        | zero => exact Finset.mem_union.mpr (.inl hz)
        | succ j => exact Finset.mem_union.mpr (.inr (ih (fun i => G i.succ) j hz))
    apply hAux F i r
    rw [he,CompactTree.forkNodes]
    exact Finset.mem_insert_self _ _
  apply le_of_not_gt
  intro hr
  have hh := (CompactForest.mem_windowForks (Ioo l u) r (indexedForest F)).mpr ⟨⟨hq.1.trans hqr,hr⟩,hmem⟩
  simp only [hZ,Multiset.notMem_zero] at hh

end
end SKSharp.Heat
