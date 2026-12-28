module
public import SX.Short.Statements.ShiftFrame

namespace SKSharp.Short.Proofs

private theorem range_two_toList_length : (Finset.range 2).toList.length = 2 := by
  rw [Finset.length_toList, Finset.card_range]

public theorem ShortShiftDiagram : SKSharp.ShortShiftDiagramStatement := by
  unfold SKSharp.ShortShiftDiagramStatement
  intro chart h
  unfold SKSharp.ShortPanelExistStatement at chart
  obtain ⟨c⟩ := chart h 2 (by simp)
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp range_two_toList_length
  have hnd : [x, y].Nodup := hxy ▸ Finset.nodup_toList _
  have hne : x ≠ y := by
    simpa using hnd
  have hmem : ∀ z, z ∈ Finset.range 2 ↔ z ∈ [x, y] := by
    intro z
    rw [← hxy, Finset.mem_toList]
  have hpool : Finset.range 2 = ({x, y} : Finset ℕ) := by
    ext z
    rw [hmem z]
    simp
  have htags := c.valid.tags_eq
  simp only [SKSharp.Cavity.tags] at htags
  rw [hxy] at htags
  refine ⟨⟨c, x, y, hne, hpool, ?_⟩⟩
  rw [htags]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

end SKSharp.Short.Proofs
