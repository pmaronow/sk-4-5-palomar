module
public import SX.Errors.Statements.Slots

namespace SKSharp.Errors.Proofs

open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Placement

private theorem slotsComb_labels_aux {X : Type} (B : Observations X) :
    (comb B).labels = (↑(SKSharp.errSlotNames B) : Multiset X) := by
  induction B with
  | nil => simp [SKSharp.errSlotNames, comb, Spine.labels]
  | cons h B ih =>
      obtain ⟨q, a, b⟩ := h
      simp only [SKSharp.errSlotNames, List.flatMap_cons, comb, Spine.labels,
        CompactTree.forestLabels, CompactTree.labels, CompactTree.twig, ih,
        zero_add, add_zero, List.cons_append, List.nil_append,
        ← Multiset.cons_coe, Multiset.cons_add]

public theorem SlotsCombLabels : SKSharp.SlotsCombLabelsStatement := by
  intro X B
  constructor
  · rw [Spine.sideShape_labels]
    exact slotsComb_labels_aux B
  · intro hN z hz
    have hpair : ([z.2.1, z.2.2] : List X).Nodup := by
      exact (List.nodup_flatMap.mp hN).1 z hz
    simpa using hpair

end SKSharp.Errors.Proofs
