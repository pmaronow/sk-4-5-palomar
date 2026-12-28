module
public import SX.Short.Statements.OrderedSlope

namespace SKSharp.Short.Proofs

private theorem rangeTwo_toList :
    (Finset.range 2).toList = [0, 1] ∨ (Finset.range 2).toList = [1, 0] := by
  have hl : (Finset.range 2).toList.Nodup := (Finset.range 2).nodup_toList
  have hlen : (Finset.range 2).toList.length = 2 := by
    rw [Finset.length_toList, Finset.card_range]
  have hmem : ∀ x, x ∈ (Finset.range 2).toList ↔ x < 2 := fun x => by
    rw [Finset.mem_toList, Finset.mem_range]
  generalize (Finset.range 2).toList = l at hl hlen hmem
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · exfalso
    simp at hlen
  · exfalso
    simp at hlen
  · have ha : a < 2 := (hmem a).mp (by simp)
    have hb : b < 2 := (hmem b).mp (by simp)
    have h0 := (hmem 0).mpr (by norm_num)
    have h1 := (hmem 1).mpr (by norm_num)
    have hab : a ≠ b := by
      intro h
      subst h
      simp at hl
    simp at h0 h1
    have key : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; rfl
    · right; rfl
  · exfalso
    simp at hlen

public theorem ShortOrderedFour : SKSharp.ShortOrderedFourStatement := by
  unfold SKSharp.ShortOrderedFourStatement
  intro c
  have hT := c.panel.tags_eq
  rcases rangeTwo_toList with h | h
  · refine ⟨⟨c, 0, 1, by decide, ?_, ?_⟩, rfl⟩
    · ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> intro hx <;> omega
    · rw [hT]
      simp [SKSharp.Cavity.tags, h]
  · refine ⟨⟨c, 1, 0, by decide, ?_, ?_⟩, rfl⟩
    · ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> intro hx <;> omega
    · rw [hT]
      simp [SKSharp.Cavity.tags, h]

end SKSharp.Short.Proofs
