module
public import WeakClock
public import SitesTaylor
public import SitesResponse
public import HeatIntegratedThermal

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

lemma first_taylor (f : Labels → ℝ) :
    taylor (Finset.range 2) 1 f = f ∅ + (f {0} + f {1}) / 2 := by
  have e₀ : (Finset.range 2).powersetCard 0 = {∅} := by decide
  have e₁ : (Finset.range 2).powersetCard 1 = {({0} : Labels),{1}} := by decide
  simp only [taylor, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, poolAverage,e₀,e₁]
  norm_num [Finset.sum_insert (show ({0} : Labels) ∉ ({ {1} } : Finset Labels) by decide)]
  ring

def thermalComparison (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (T : CompactTree (Name O)) :=
  let B := linearResponse D ht Q G (pair a b) T
  Q.alpha/2 * ((B 0 + B 1) / 2)

def thermalPrice (D : Trial) (Q : CompactRow n)
    (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (a b : O) (T : CompactTree (Name O)) :=
  Q.firstOrderError D.profile.val (.ofFree D.s (freeMeasure D)) F (pair a b) T +
    siteBudget Q (freeMeasure D) 1 T.size (siteError Q D.profile.val F G T)

variable [Fintype O]

theorem thermal_row (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hN : D.N=n+1) (hν : ∀ q, freeMeasure D {q}=0)
    (a b : O) (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (G' : (O → Configuration D.N) → ℝ) (hG : Casts D hN G G') (hi : Invariant G)
    (T : CompactTree (Name O)) (ht : T.labels = (emptyNames O).val) (ho : T.orderedForks)
    (hz : original (ofTrial D hn hρ clock) D.profile.val G T = 0) :
    let Q := ofTrial D hn hρ clock
    |original Q D.profile.val (timesOverlap G a b) T - thermalComparison D hρ.1 Q G' a b T| ≤
      thermalPrice D Q F G a b T := by
  intro Q
  let _ : Nonempty O := ⟨a⟩
  let v := CompactWeights.ofFree D.s (freeMeasure D)
  have e : taylor (Finset.range 2) 1 (restoredCoefficient Q D.profile.val v G (pair a b) T) =
      thermalComparison D hρ.1 Q G' a b T := by
    rw [first_taylor,restored_empty,hz,
      restored_response D hn hρ clock hN hν G G' hG (pair a b) T ht ho hz 0,
      restored_response D hn hρ clock hN hν G G' hG (pair a b) T ht ho hz 1]
    unfold thermalComparison Q
    ring
  rw [← e]
  exact restore_row D hn hρ clock hN hν a b F G hi T ht ho (Finset.range 2) 1 (by decide)

end
end SKSharp.Heat.Sites
