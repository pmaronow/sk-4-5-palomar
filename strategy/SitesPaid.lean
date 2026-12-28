module
public import WeakClock
public import SitesWeight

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

def heatError (D : Trial) (Q : CompactRow n) (a : Fin 4 → O)
    (F : (O → Configuration n) → ℝ) (T : CompactTree (Name O)) :=
  Q.firstOrderError D.profile.val (.ofFree D.s (freeMeasure D)) F (pair (a 0) (a 1)) T

omit [Fintype O] in
theorem price_le (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (a : Fin 4 → O) (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (T : CompactTree (Name O)) (hz : T.size ≤ 8) {E : ℝ}
    (hE : siteError (ofTrial D hn hρ clock) D.profile.val F G T ≤ E) :
    let Q := ofTrial D hn hρ clock
    thermalPrice D Q F G (a 0) (a 1) T ≤ heatError D Q a F T + restorationFactor D.β * E := by
  intro Q
  exact add_le_add le_rfl ((siteBudget_one Q _ _ hz (freeMass D)
    (siteError_nonneg Q D.profile.val F G T)).trans
      (mul_le_mul_of_nonneg_left hE (restorationFactor_nonneg _)))

theorem four_row (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hN : D.N=n+1) (hν : ∀ q, freeMeasure D {q}=0)
    (a : Fin 4 → O) (ha : Function.Injective a) (p : Level)
    (ht : (starTree a p).labels = (emptyNames O).val) :
    let Q := ofTrial D hn hρ clock
    let T := starTree a p
    |longitudinal D p - thermalComparison D hρ.1 Q (delta a) (a 0) (a 1) T| ≤
      heatError D Q a (delta a) T + restorationFactor D.β * spinPrice n D.β := by
  intro Q T
  exact (star_thermal D hn hρ clock hN hν a ha p ht).trans
    (price_le D hn hρ clock a _ _ T (show 5 ≤ 8 by decide)
      (delta_cost Q D.profile.val a T))

theorem six_row (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hN : D.N=n+1) (hν : ∀ q, freeMeasure D {q}=0)
    (a : Fin 4 → O) (ha : Function.Injective a) (hxy : x ≠ y)
    (p q : Level) (ht : (sideTree a x y p q).labels = (emptyNames O).val)
    {w : ℝ} (hw : 0<w) (he : siteStep n w ≤ 1) (m : ℕ) :
    let Q := ofTrial D hn hρ clock
    let T := sideTree a x y p q
    let H := localPower D q w m
    |(∫ z, projectedSidePair D p q H z * covarianceForm D p (Path.x D p z) z ∂law D) -
        thermalComparison D hρ.1 Q (withSide a x y H) (a 0) (a 1) T| ≤
      heatError D Q a (weightedDelta a x y (expectedSelfOverlap D q) w m) T +
        restorationFactor D.β * (weightPrice n D.β w m * (1 + replicaMoment D q w m)) := by
  intro Q T H
  let F := weightedDelta (n := n) a x y (expectedSelfOverlap D q) w m
  have hc := weight_cast D hN a x y q w m
  exact (side_thermal D hn hρ clock hN hν a ha hxy p q ht F _ H hc (weight_invariant a x y _ w m)).trans
    (price_le D hn hρ clock a _ _ T (side_size ..) (weighted_cost D hn hρ clock hN a ha hxy p q ht hw he m))

end
end SKSharp.Heat.Sites
