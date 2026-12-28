module
public import SX.Move.Statements.Strict
public import ShortMixedRelabel

namespace SKSharp.Move.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

open SKSharp SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Sites

private theorem moveRename_injective {P : Type} (π : Equiv.Perm ℕ) :
    Function.Injective (SKSharp.moveRename (P := P) π) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Prod.map_injective.mpr ⟨π.injective, Function.injective_id⟩⟩

private theorem response_move {P : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (P → Configuration D.N) → ℝ) (π : Equiv.Perm ℕ) (U : CompactTree (Name P))
    (hU : U.labels.Nodup) (i : ℕ) :
    SKSharp.Heat.Sites.response D ht G (π i) (U.rename (SKSharp.moveRename π)) =
      SKSharp.Heat.Sites.response D ht G i U := by
  have hf := moveRename_injective (P := P) π
  have hl : (U.rename (SKSharp.moveRename π)).sharedLevel (mark (π i) false) (mark (π i) true) =
      U.sharedLevel (mark i false) (mark i true) :=
    CompactTree.sharedLevel_rename (SKSharp.moveRename π) hf U (mark i false) (mark i true)
  unfold SKSharp.Heat.Sites.response
  rw [hl]
  refine Eq.trans ?_
    (CompactTree.namedEval_rename_on_range _ _ _ U (SKSharp.moveRename π) hf hU _)
  rfl

private theorem charge_move {P : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (P → Configuration D.N) → ℝ) (π : Equiv.Perm ℕ) (U : CompactTree (Name P))
    (hU : U.labels.Nodup) (i : ℕ) :
    observedCharge D ht G i U = observedCharge D ht G (π i) (U.rename (SKSharp.moveRename π)) := by
  have hf := moveRename_injective (P := P) π
  have hs : (U.rename (SKSharp.moveRename π)).shareLeaf (mark (π i) false) (mark (π i) true) ↔
      U.shareLeaf (mark i false) (mark i true) :=
    CompactTree.shareLeaf_rename (SKSharp.moveRename π) hf U (mark i false) (mark i true)
  unfold observedCharge
  simp only [hs]
  split_ifs with h
  · rfl
  · exact (response_move D ht G π U hU i).symm

private theorem gate_move {P : Type} (π : Equiv.Perm ℕ) (U : CompactTree (Name P))
    (i : ℕ) (v : Level) (s : Bool) :
    clockGateFactor (hardClockGate v) (pairClockGate i s) U =
      clockGateFactor (hardClockGate v) (pairClockGate (π i) s) (U.rename (SKSharp.moveRename π)) := by
  have hf := moveRename_injective (P := P) π
  have hs : (U.rename (SKSharp.moveRename π)).shareLeaf (mark (π i) false) (mark (π i) true) ↔
      U.shareLeaf (mark i false) (mark i true) :=
    CompactTree.shareLeaf_rename (SKSharp.moveRename π) hf U (mark i false) (mark i true)
  have hl : (U.rename (SKSharp.moveRename π)).sharedLevel (mark (π i) false) (mark (π i) true) =
      U.sharedLevel (mark i false) (mark i true) :=
    CompactTree.sharedLevel_rename (SKSharp.moveRename π) hf U (mark i false) (mark i true)
  by_cases h : U.shareLeaf (mark i false) (mark i true)
  · simp [clockGateFactor, pairClockGate, h, hs]
  · simp [clockGateFactor, pairClockGate, h, hs, hl]

public theorem PhysicalNames : SKSharp.MovePhysicalNamesStatement := by
  unfold SKSharp.MovePhysicalNamesStatement
  intro D ht P G π U hU i
  exact ⟨charge_move D ht G π U hU i, fun v s => gate_move π U i v s⟩

end SKSharp.Move.Proofs
