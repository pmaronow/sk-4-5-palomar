module
public import KCompactRetimingTrim
public import EnergyTrimClock
public import SpineClock

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

open ProbabilityTheory QuantitativePaper QuantitativeFollowup CompactShape

variable {n : ℕ} {M : Finset X}

mutual
  theorem Rearranged.restore_ordered (g : ClockLevel → ClockLevel) (a : ClockLevel)
      (T : CompactTree X) (ht : T.forward a) :
      Rearranged.restore g a T = T.retimeClocks g := by
    cases T with
    | leaf => rfl
    | fork p R =>
      simp only [restore,max_eq_right (show a ≤ p from ht.1),retimeClocks,
        restoreForest_ordered g p R ht.2]
  theorem Rearranged.restoreForest_ordered (g : ClockLevel → ClockLevel) (a : ClockLevel)
      (K : CompactForest X) (hk : K.forward a) :
      Rearranged.restoreForest g a K = K.retimeClocks g := by
    cases K with
    | nil => rfl
    | cons T R =>
      simp only [restoreForest,CompactForest.retimeClocks,restore_ordered g a T hk.1,
        restoreForest_ordered g a R hk.2]
end

mutual
  theorem CompactTree.forward_retime (g : ClockLevel → ClockLevel) (hg : Monotone g)
      (a : ClockLevel) (T : CompactTree X) (h : T.forward a) :
      (T.retimeClocks g).forward (g a) := by
    cases T with
    | leaf => trivial
    | fork p R => exact ⟨hg h.1,CompactForest.forward_retime g hg p R h.2⟩
  theorem CompactForest.forward_retime (g : ClockLevel → ClockLevel) (hg : Monotone g)
      (a : ClockLevel) (K : CompactForest X) (h : K.forward a) :
      (K.retimeClocks g).forward (g a) := by
    cases K with
    | nil => trivial
    | cons T R => exact ⟨T.forward_retime g hg a h.1,R.forward_retime g hg a h.2⟩
end

end
end SKSharp.Heat
