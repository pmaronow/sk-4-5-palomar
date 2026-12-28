module
public import SX.Errors.Statements.Slots

namespace SKSharp.Errors.Proofs

public theorem SlotsJointNames : SKSharp.SlotsJointNamesStatement := by
  unfold SKSharp.SlotsJointNamesStatement SKSharp.errSlotPast
  intro j u p hu
  refine ⟨?_, ?_⟩
  · unfold SKSharp.errSlotNames SKSharp.jointPast
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      simp
    · rw [List.pairwise_ofFn]
      intro a b hab x hx hy
      simp at hx hy
      rcases hx with rfl | rfl <;> rcases hy with h | h <;> simp_all
  · intro z hz
    unfold SKSharp.jointPast at hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact hu i

end SKSharp.Errors.Proofs
