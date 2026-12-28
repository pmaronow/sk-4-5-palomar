module
public import SKUpper.Definitions.Profile

@[expose] public section
open Set

namespace SKUpper

def StableOrdinary (D : Trial) : Prop :=
  1 < D.β ∧ 2 ≤ D.N ∧ D.s = scheduledFloor D.N D.β ∧
    D.ρ ∈ Ico (stableStart D.N) 1 ∧ Ordinary D

theorem stableTimeRange (D : Trial) (h : StableOrdinary D) : D.ρ ∈ Ioc (0 : ℝ) 1 := by
  have hF : 0 < stableStart D.N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr D.positiveSize) _
  exact ⟨hF.trans_le h.2.2.2.1.1, h.2.2.2.1.2.le⟩

end SKUpper
