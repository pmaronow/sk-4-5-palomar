module
public import SX.Expand.Statements.StrictBase

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.CompactRow Scalar Cavity Thermal

def expStrictChargeStatement : Prop :=
  ∀ (D : Trial) (m : ℕ), 0 < m → D.N = m+1 →
    ∀ ht : D.ρ ∈ Ioo (0:ℝ) 1, WeakClock D → (∀ q, freeMeasure D {q} = 0) →
    ∀ (j i : ℕ) (G : JointTest j D.N) (c : ℝ) (U : CompactTree (Name (JointName j))),
    U.orderedForks → U.labels = (active {i}).val →
    observedCharge D ht.1 (fun _ => 1) i U = 0 ∧
    observedCharge D ht.1 (fun z => G z - c) i U = observedCharge D ht.1 G i U

def expStrictOffLiftStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (m : ℕ) (Q : CompactRow m)
    (j : ℕ) (x : JointTimes j), ExpStrictChart D x →
    ∀ (i : ℕ) (G : JointTest j D.N) (c : ℝ),
    (∀ U : CompactTree (Name (JointName j)), U.orderedForks → U.labels = (active {i}).val →
      observedCharge D ht (fun _ => 1) i U = 0 ∧
      observedCharge D ht (fun z => G z - c) i U = observedCharge D ht G i U) →
    let L := fun J : JointTest j D.N =>
      linearResponseOff D ht Q J (none,false) (none,true) (jointTree x) i x.2
    L (fun _ => 1) = 0 ∧ L (fun z => G z - c) = L G

def expStrictOffStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), (∀ q, freeMeasure D {q} = 0) →
    ∀ (j : ℕ) (x : JointTimes j), ExpStrictChart D x →
    ∀ (pool : Labels) (G : JointTest j D.N) (c : ℝ),
    let Q := ofTrial D hm ht hc
    let L := fun J : JointTest j D.N =>
      combLinear D ht.1 Q (none,false) (none,true) J (jointTree x) x.2 pool
    L (fun _ => 1) = 0 ∧ L (fun z => G z - c) = L G

def expStrictTieSplitStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (j : ℕ), ∀ x ∈ jointDomain D j (· < ·), ExpStrictChart D x →
    ∀ G : JointTest j D.N, IgnoresMovingPair (D := D) G (none,false) (none,true) →
    ∀ i : ℕ,
    let Q := ofTrial D hm ht hc
    let a : JointName j := (none,false)
    let b : JointName j := (none,true)
    linearResponse D ht.1 Q G (pair a b) (jointTree x) i -
      linearResponseOff D ht.1 Q G a b (jointTree x) i x.2 =
      scalarLinearTieValue D hc ht.1 G i (imageProfile D) (expStrictSpine D x) (varianceMap D x.2)

def expStrictTieReadStatement : Prop :=
  ∀ (D : Trial) (m : ℕ), 0 < m → D.N = m+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), (∀ q, freeMeasure D {q} = 0) →
    ∀ (j : ℕ) (x : JointTimes j), ExpStrictChart D x →
    ∀ G : JointTest j D.N, IgnoresMovingPair (D := D) G (none,false) (none,true) →
    ∀ i : ℕ,
    let Y := jointExpect D ht.1 (jointTree x) G
    let X := jointExpect D ht.1 (jointTree x) (timesOverlap G (none,false) (none,true))
    scalarLinearTieValue D hc ht.1 G i (imageProfile D) (expStrictSpine D x) (varianceMap D x.2) =
      (X - expectedSelfOverlap D x.2 * Y) * (2 * imageMultiplier D (varianceMap D x.2) / scalarSpeed D)

def expStrictTieStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    (∀ q, freeMeasure D {q} = 0) → (ofTrial D hm ht hc).alpha = incidentVariance D →
    ∀ (j : ℕ), ∀ x ∈ jointDomain D j (· < ·), ExpStrictChart D x →
    ∀ (pool : Labels), 1 ≤ pool.card →
    ∀ G : JointTest j D.N, IgnoresMovingPair (D := D) G (none,false) (none,true) →
    let Q := ofTrial D hm ht hc
    let Y := jointExpect D ht.1 (jointTree x) G
    let X := jointExpect D ht.1 (jointTree x) (timesOverlap G (none,false) (none,true))
    combLinearTie D ht.1 Q (none,false) (none,true) G (jointTree x) x.2 pool =
      blend D * imageMultiplier D (varianceMap D x.2) * (X - expectedSelfOverlap D x.2 * Y)

end
end SKSharp
