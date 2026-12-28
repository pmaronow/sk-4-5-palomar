module
public import SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.ReservedPrivateForkGeometryV6
import all SKUpper.Assemblies.VI.ReservedReceiverShapeBudgetV4
import SKUpper.Assemblies.VI.ReservedCanonicalMarkListsV11
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open scoped Classical

namespace SKUpper.Route

open private keepTestedVertex from SKUpper.Assemblies.III.TaggedEarlierV3
open private appendMarks_for_move from SKUpper.Assemblies.III.ReservedPrivateForkGeometryV6
open private legal_of_moveWeight_ne from SKUpper.Assemblies.VI.ReservedReceiverShapeBudgetV4

theorem append_preservesMarkedMeet {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {extra : List (HistoryMark B.after.vertices)} (marks : AppendMarks B extra)
    (i j : Fin k) (m : HistoryMark H.vertices) (hm : m ∈ H.marks)
    (atMeet : m.vertex = H.testedVertex (i,j)) :
    let m' : HistoryMark B.after.vertices := ⟨m.name, m.rank, B.keep.vertex m.vertex⟩
    let pair := (B.keep.spin i, B.keep.spin j)
    m' ∈ B.after.marks ∧ m'.vertex = B.after.testedVertex pair ∧
      B.after.testedOrigin pair = H.testedOrigin (i,j) ∧
      B.after.testedOrigin pair ≠ .unmarked := by
  let carry := reservedCarryMarkV11 B.keep.vertex
  let pair := (B.keep.spin i, B.keep.spin j)
  let old := fun a : HistoryMark H.vertices => decide (a.vertex = H.testedVertex (i,j))
  let new := fun a : HistoryMark B.after.vertices => decide (a.vertex = B.after.testedVertex pair)
  have vertex := keepTestedVertex B i j
  have injective : Function.Injective B.keep.vertex := by
    intro a b h
    apply H.vertexKeyInjective
    rw [← B.keep.vertex_key a, ← B.keep.vertex_key b, h]
  have pred : new ∘ carry = old := by
    funext a
    simp [new, old, carry, reservedCarryMarkV11, pair, vertex, injective.eq_iff]
  have find : B.after.marks.find? new =
      ((H.marks.find? old).map carry).or (extra.find? new) := by
    rw [marks.2, List.find?_append]
    change ((H.marks.map carry).find? new).or (extra.find? new) = _
    rw [List.find?_map, pred]
  have member : carry m ∈ B.after.marks := by
    rw [marks.2]
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨m, hm, rfl⟩))
  have carriedVertex : (carry m).vertex = B.after.testedVertex pair :=
    (congrArg B.keep.vertex atMeet).trans vertex.symm
  change carry m ∈ B.after.marks ∧ (carry m).vertex = B.after.testedVertex pair ∧
      B.after.testedOrigin pair = H.testedOrigin (i,j) ∧ B.after.testedOrigin pair ≠ .unmarked
  refine ⟨member, carriedVertex, ?_⟩
  cases hpick : H.marks.find? old with
  | none =>
    have bad := List.find?_eq_none.mp hpick m hm
    simp [old, atMeet] at bad
  | some chosen =>
    have oldPick : H.marks.find? (fun a => decide (a.vertex = H.testedVertex (i,j))) =
        some chosen := hpick
    have newPick : B.after.marks.find? (fun a => decide (a.vertex = B.after.testedVertex pair)) =
        some (carry chosen) := by
      change B.after.marks.find? new = _
      rw [find, hpick]
      rfl
    have same : B.after.testedOrigin pair = H.testedOrigin (i,j) := by
      simp [HistoryTree.testedOrigin, oldPick, newPick, carry, reservedCarryMarkV11]
    refine ⟨same, ?_⟩
    rw [same]
    cases hr : chosen.rank with
    | none =>
      by_cases hn : chosen.name = 0 <;> simp [HistoryTree.testedOrigin, oldPick, hr, hn]
    | some rank =>
      simp [HistoryTree.testedOrigin, oldPick, hr]

private theorem legalMove_iff_reserved {D : Trial} {k : ℕ} (H : HistoryTree k)
    (u : WithinMove H.vertices k) :
    legalMove D H.skeleton u ↔ ReservedMoveLegalV4 D H u := by
  cases u <;> rfl

theorem canonicalAppend_preservesMarkedMeet {D : Trial} {k : ℕ} {H : HistoryTree k}
    (source : AddressedSource D H) (geometry : CanonicalAppendGeometry source)
    (u : WithinMove H.vertices k) (legal : legalMove D H.skeleton u)
    (i j : Fin k) (m : HistoryMark H.vertices) (hm : m ∈ H.marks)
    (atMeet : m.vertex = H.testedVertex (i,j)) :
    let B := u.apply source
    let m' : HistoryMark B.after.vertices := ⟨m.name, m.rank, B.keep.vertex m.vertex⟩
    let pair := (B.keep.spin i, B.keep.spin j)
    m' ∈ B.after.marks ∧ m'.vertex = B.after.testedVertex pair ∧
      B.after.testedOrigin pair = H.testedOrigin (i,j) ∧
      B.after.testedOrigin pair ≠ .unmarked := by
  obtain ⟨extra, marks, _⟩ := appendMarks_for_move source geometry u
    ((legalMove_iff_reserved H u).mp legal)
  exact append_preservesMarkedMeet (u.apply source) marks i j m hm atMeet

theorem connectedAppends_preserveFirstMeetOrigin {D : Trial} {k : ℕ}
    (A : ConnectedAppends D k) (u : A.FirstChoice) (v : A.SecondChoice u)
    (legal : legalMove D (u.apply A.first).after.skeleton v)
    (m : HistoryMark (u.apply A.first).after.vertices)
    (hm : m ∈ (u.apply A.first).after.marks)
    (atMeet : m.vertex = (u.apply A.first).after.testedVertex
      ((u.apply A.first).first, (u.apply A.first).second)) :
    let U := u.apply A.first
    let V := v.apply (A.second u)
    let X := A.summand u v
    let m' : HistoryMark X.history.vertices := ⟨m.name, m.rank, V.keep.vertex m.vertex⟩
    m' ∈ X.history.marks ∧ m'.vertex = X.history.testedVertex X.first ∧
      X.history.testedOrigin X.first = U.after.testedOrigin (U.first,U.second) ∧
      X.history.testedOrigin X.first ≠ .unmarked :=
  canonicalAppend_preservesMarkedMeet (A.second u) (A.secondGeometry u) v legal
    (u.apply A.first).first (u.apply A.first).second m hm atMeet

theorem connectedAppends_firstMeetOrigin_ne_unmarked_of_nonzero {D : Trial} {k : ℕ}
    (A : ConnectedAppends D k) (u : A.FirstChoice) (v : A.SecondChoice u)
    (paying : v.coefficient D (u.apply A.first).after.skeleton ≠ 0)
    (m : HistoryMark (u.apply A.first).after.vertices)
    (hm : m ∈ (u.apply A.first).after.marks)
    (atMeet : m.vertex = (u.apply A.first).after.testedVertex
      ((u.apply A.first).first, (u.apply A.first).second)) :
    (A.summand u v).history.testedOrigin (A.summand u v).first ≠ .unmarked :=
  (connectedAppends_preserveFirstMeetOrigin A u v
    ((legalMove_iff_reserved (u.apply A.first).after v).mpr
      (legal_of_moveWeight_ne (u.apply A.first).after v paying)) m hm atMeet).2.2.2

end SKUpper.Route
