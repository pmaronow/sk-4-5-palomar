module
public import SX.Expand.Interface
public import ShortMixedCombRight

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.Placement Heat.Sites Heat.CompactRow Heat.MarkedNames Cavity Thermal

def ExpCoordinatesStatement : Prop :=
  ∀ j : ℕ, ∃ (y : JointTimes j) (σ : JointTimes j → Times),
    (∀ r, Continuous (fun x => σ x r)) ∧
    (∀ x, σ x 0 = 0 ∧ σ x 1 = 1 ∧ σ x y.2 = x.2 ∧ ∀ i, σ x (y.1 i) = x.1 i)

def ExpRetimeChartStatement : Prop :=
  ∀ (j : ℕ) (y x : JointTimes j) (σ : Times),
    σ y.2 = x.2 → (∀ i, σ (y.1 i) = x.1 i) →
    (jointTree y).retimeClocks σ = jointTree x

def ExpChartForksStatement : Prop :=
  ∀ (j : ℕ) (y : JointTimes j) (v : Level),
    v ∈ (jointTree y).forkNodes ↔ v = y.2 ∨ ∃ i, v = y.1 i

def ExpChartStatement : Prop :=
  ∀ j : ℕ, ∃ (T : CompactTree (Name (JointName j))) (u : Level) (σ : JointTimes j → Times),
    u ∈ T.forkNodes ∧ (∀ r, Continuous (fun x => σ x r)) ∧
    (∀ x, σ x 0 = 0 ∧ σ x 1 = 1 ∧ σ x u = x.2 ∧ T.retimeClocks (σ x) = jointTree x) ∧
    (∀ D : Trial, ∀ x ∈ jointDomain D j (· < ·), ∀ v ∈ insert 1 T.forkNodes, v ≠ u → σ x v ≠ σ x u)

def ExpSupportManyStatement : Prop :=
  ∀ (D : Trial), (∀ p, freeMeasure D {p} = 0) →
    ∀ q ∈ Ioo (0:Level) 1 ∩ freeSupport D, ∀ W ∈ 𝓝 q,
      (W ∩ (Ioo (0:Level) 1 ∩ freeSupport D)).Infinite

def ExpPerturbStatement : Prop :=
  ∀ D : Trial, (∀ q ∈ Ioo (0:Level) 1 ∩ freeSupport D, ∀ W ∈ 𝓝 q,
      (W ∩ (Ioo (0:Level) 1 ∩ freeSupport D)).Infinite) →
    ∀ j, jointDomain D j (· ≤ ·) ⊆ closure (jointDomain D j (· < ·))

def ExpDensityStatement : Prop :=
  ∀ D : Trial, (∀ p, freeMeasure D {p} = 0) →
    ∀ j, jointDomain D j (· ≤ ·) ⊆ closure (jointDomain D j (· < ·))

end
end SKSharp
