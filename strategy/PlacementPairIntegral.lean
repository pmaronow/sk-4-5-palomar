module
public import PlacementMoveDomain

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

open SKSharp.Scalar Deletion

variable {σ : Times} {S : Spine X} {L M R : CompactForest X} {U : CompactTree X}

variable {a₀ b₀ : X} {A : CompactTree X} {k : ℕ} {B : Fin k → CompactTree X}

variable {ν : Measure ClockLevel} {l r c d e f : ClockLevel}

theorem SplitSlots.ae_rev (h : SplitSlots u v p S L M R T U)
    (ho : StrictAt a ((scalarTwoArms S p L M R T U).retimeClocks (pairTimes σ u v e f)))
    (hT : Window (domain (σ p) T σ u) l r) (hU : Window (domain (σ p) U σ v) c d)
    (hν : ∀ p, ν {p}=0) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂ν,
      StrictAt a ((scalarTwoArms S p L M R T U).retimeClocks (pairTimes σ u v x y)) ↔
        x∈Ioc l r ∧ y∈Ioc c d := by
  filter_upwards [hU.ae hν] with y hy
  filter_upwards [hT.ae hν] with x hx
  exact (h.factor ho x y).trans (and_congr (Iff.of_eq hx) (Iff.of_eq hy))

theorem integrateSlots_pair (huv : u ≠ v) {F : Times → ℝ} {g : ClockLevel → ClockLevel → ℝ}
    (he : ∀ᵐ y ∂ν, ∀ᵐ x ∂ν, F (pairTimes σ u v x y) =
      if x∈Ioc l r ∧ y∈Ioc c d then g x y else 0) :
    integrateSlots ν F [v,u] σ =
      ∫ y in Ioc c d, ∫ x in Ioc l r, g x y ∂ν ∂ν := by
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  by_cases h : y∈Ioc c d
  · rw [Set.indicator_of_mem h,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [hy] with x hx
    change F (Function.update (Function.update σ v y) u x)=_
    rw [Function.update_comm huv.symm]
    exact hx.trans (by simp only [Set.indicator, h, and_true])
  rw [Set.indicator_of_notMem h]
  apply integral_eq_zero_of_ae
  filter_upwards [hy] with x hx
  change F (Function.update (Function.update σ v y) u x)=0
  rw [Function.update_comm huv.symm]
  exact hx.trans (by simp [h])

end
end SKSharp.Heat.Placement
