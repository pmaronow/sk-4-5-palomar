module
public import SX.Expand.Interface
public import UEarlyMeanInput

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.EL
noncomputable section
open Heat.CompactRow

def variationTestValue (D : Trial) {m : ℕ} (hm : 0 < m)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D) (pool : Cavity.Labels)
    (q : Level) : ℝ :=
  jointTerms D ht.1 (ofTrial D hm ht hc) pool 3
    ((Fin.elim0, q) : JointTimes 0) (fun _ => 1) 3

def variationTestBound (D : Trial) : ℝ :=
  18^4 * 2048 * 10^4 * (incidentVariance D ^ 2 / 8) * defect D

def VariationTestStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ pool : Cavity.Labels, pool.card = 4 →
    let S := Ioo (0:Level) 1 ∩ freeSupport D
    let F := variationTestValue D hm ht hc pool
    let B := variationTestBound D
    (∀ a ∈ S, ∀ p : ℕ → Level, Monotone p → (∀ t, p t ∈ S) → ∀ n : ℕ,
      |F a| + (∑ t ∈ Finset.range n, |F (p (t+1)) - F (p t)|) ≤ B) ∧
    ∃ P : Level → ℝ, Measurable P ∧ BddAbove (range fun x => |P x|) ∧
      eVariationOn P univ < ⊤ ∧ scalarPrimitiveBV P ≤ B ∧
      ∀ q ∈ S, P (varianceMap D q) = -F q

end
end SKSharp.EL
