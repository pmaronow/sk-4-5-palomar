module
public import WeakClock
public import SitesChart

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

open SKSharp.Path SKSharp.Energy
variable {x y : O} {p q : Level}

variable [Fintype O]

theorem side_thermal (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hN : D.N=n+1) (hν : ∀ q, freeMeasure D {q}=0)
    (a : Fin 4 → O) (ha : Function.Injective a) (hxy : x ≠ y) (p q : Level)
    (ht : (sideTree a x y p q).labels = (emptyNames O).val)
    (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ) (H : PairSpin D → ℝ)
    (hc : Casts D hN G (withSide a x y H)) (hi : Invariant G) :
    let Q := ofTrial D hn hρ clock
    let T := sideTree a x y p q
    |(∫ z, projectedSidePair D p q H z * covarianceForm D p (Path.x D p z) z ∂law D) -
      thermalComparison D hρ.1 Q (withSide a x y H) (a 0) (a 1) T| ≤
      thermalPrice D Q F G (a 0) (a 1) T := by
  let Q := ofTrial D hn hρ clock
  let T := sideTree a x y p q
  have hz : original Q D.profile.val G T = 0 := by
    refine (chart_read D hn hρ clock hN a ha hxy p q ht G H (fourForkTest D) hc).trans ?_
    simp only [four_zero,mul_zero,integral_zero]
  have hG : Casts D hN (timesOverlap G (a 0) (a 1))
      (fun w => H (w x,w y) * sharedProduct D (groupFour (w ∘ a))) := by
    intro w
    rw [hc.times (a 0) (a 1) w]
    exact mul_assoc _ _ _
  have he := (chart_read D hn hρ clock hN a ha hxy p q ht _ H (sharedProduct D) hG).trans
    (shared_weighted D (by omega) hρ.1 p q H)
  dsimp only
  rw [← he]
  exact thermal_row D hn hρ clock hN hν (a 0) (a 1) F G _ hc hi T ht
    (chart_ordered _ _ _ _ _) hz

end
end SKSharp.Heat.Sites
