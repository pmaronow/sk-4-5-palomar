module
public import SKUpper.Assemblies.III.RouteSingleForkNativeScalarFactors
import all SKUpper.Assemblies.III.RouteSingleForkNativeChildTransport
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open scoped Classical

namespace SKUpper.Route.NativeCut
open private spinAddress_nonempty from SKUpper.Assemblies.III.RouteSingleForkNativeChildTransport

theorem childBlocks_pairwise_contact (clock : ℕ → Level) (hc : Antitone clock)
    {d : ℕ} (U : FiniteTerminalGenealogy d) :
    (childBlocks clock hc U).Pairwise (fun A B => ∀ i j,
      meetLevel clock (A.child.label i) (B.child.label j) = clock d) := by
  induction U with
  | leaf => simp [childBlocks]
  | @advance d U ih =>
    by_cases eq : clock (d+1) = clock d
    · rw [childBlocks,dite_eq_left eq,List.pairwise_map]
      exact ih.imp (fun hij i j => (hij i j).trans eq.symm)
    · rw [childBlocks,dite_eq_right eq]
      exact List.pairwise_singleton _ _
  | fork U V ihU ihV =>
    rw [childBlocks,List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨ihU.imp (fun hij i j => hij i j), ihV.imp (fun hij i j => hij i j), ?_⟩
    intro A hA B hB
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hA
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hB
    intro i j
    rfl

theorem childBlocks_length_le {d n : ℕ} (U : FiniteTerminalGenealogy d)
    (clock : ℕ → Level) (hc : Antitone clock) (slot : SpinAddress U → Fin n)
    (separates : ∀ i j, meetLevel clock i j = clock d → slot i ≠ slot j) :
    (childBlocks clock hc U).length ≤ n := by
  let L := childBlocks clock hc U
  let root (i : Fin L.length) : SpinAddress U :=
    (L.get i).child.label (Classical.choice (spinAddress_nonempty (L.get i).tree))
  have injection : Function.Injective (slot ∘ root) := by
    intro i j hij
    by_contra ne
    have h := childBlocks_pairwise_contact clock hc U
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact separates _ _ (h.rel_get_of_lt lt _ _) hij
    · exact separates _ _ (h.rel_get_of_lt gt _ _) hij.symm
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ injection

end SKUpper.Route.NativeCut
