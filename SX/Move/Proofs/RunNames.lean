module
public import SX.Move.Statements.Strict
public import ShortThermalActiveSymmetry
public import ShortThermalTreeNames
public import KCompactWindowSupport
public import KSitesLinearCell
public import ShortMixedInjectionCompare

namespace SKSharp.Move.Proofs

open MeasureTheory Set SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Sites
open scoped Classical

private theorem moveRename_fix_active {P : Type} [Fintype P] (π : Equiv.Perm ℕ) (x : Name P)
    (hx : x ∈ (active (O := P) ∅).val) : moveRename π x = x := by
  rcases x with o | ⟨j, b⟩
  · rfl
  · exact absurd ((active_mark (O := P) ∅ j b).mp (Finset.mem_val.mp hx)) (Finset.notMem_empty j)

private theorem moveRename_marks {P : Type} (π : Equiv.Perm ℕ) (i : ℕ) :
    (marks (O := P) i).map (moveRename π) = marks (π i) := rfl

private theorem moveRename_marks_append {P : Type} (π : Equiv.Perm ℕ) (i l : ℕ) :
    (marks (O := P) i ++ marks l).map (moveRename π) = marks (π i) ++ marks (π l) := by
  rw [List.map_append, moveRename_marks, moveRename_marks]

private theorem run_transport {P : Type} (T : CompactTree (Name P)) (hT : T.orderedForks)
    (π : Equiv.Perm ℕ) (w : CompactWeights) (xs : List (Name P))
    (hfix : T.rename (moveRename π) = T) (F H : CompactTree (Name P) → ℝ)
    (ho : ∀ U, T.InsertionSupport ∅ xs U → F U = H (U.rename (moveRename π))) :
    T.run w 0 xs F = T.run w 0 (xs.map (moveRename π)) H := by
  have h1 := CompactTree.run_rename (moveRename π) w 0 xs T H
  rw [hfix] at h1
  rw [h1]
  exact CompactTree.run_congr_support w ∅ measure_empty 0 xs T hT F
    (fun S => H (S.rename (moveRename π))) (fun U hU => ho U hU)

public theorem RunNames : SKSharp.MoveRunNamesStatement := by
  intro P _ T hT hlab π w i F H
  have hfix : T.rename (moveRename π) = T :=
    CompactTree.rename_eq_self (moveRename π) T (fun x hx => moveRename_fix_active π x (hlab ▸ hx))
  constructor
  · intro hyp
    have ho : ∀ U, T.InsertionSupport ∅ (marks i) U → F U = H (U.rename (moveRename π)) :=
      fun U hU => hyp U hU.1 (markedTree_insert_labels T U hlab hU.2.2.1)
    have h := run_transport T hT π w (marks i) hfix F H ho
    rwa [moveRename_marks] at h
  · intro l hil hyp
    have ho : ∀ U, T.InsertionSupport ∅ (marks i ++ marks l) U → F U = H (U.rename (moveRename π)) :=
      fun U hU => hyp U hU.1 (hU.2.2.1.trans (active_append_marks i l hil T hlab))
    have h := run_transport T hT π w (marks i ++ marks l) hfix F H ho
    rwa [moveRename_marks_append] at h

end SKSharp.Move.Proofs
