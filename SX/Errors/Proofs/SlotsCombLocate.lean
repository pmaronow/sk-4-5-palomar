module
public import SX.Errors.Statements.Slots

namespace SKSharp.Errors.Proofs

open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Placement

private theorem slotsCombLocate_aux {X : Type} (B : Observations X) :
    ∀ z ∈ B, Nonempty (SideSlot z.1 (Spine.two z.2.1 z.2.2) (comb B)) := by
  induction B with
  | nil =>
    intro z hz
    cases hz
  | cons h s ih =>
    intro z hz
    obtain ⟨q, c, d⟩ := h
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨SideSlot.left (comb s) .nil⟩
    · obtain ⟨j⟩ := ih z hz'
      exact ⟨SideSlot.step j⟩

public theorem SlotsCombLocate : SKSharp.SlotsCombLocateStatement := by
  unfold SKSharp.SlotsCombLocateStatement
  intro X B z hz
  exact slotsCombLocate_aux B z hz

end SKSharp.Errors.Proofs
