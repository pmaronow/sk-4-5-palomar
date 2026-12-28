module
public import SX.Expand.Statements.Terms

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.Sites Cavity

def ExpTraceUniqueStatement : Prop :=
  ∀ (D : Trial), (∀ p, freeMeasure D {p} = 0) → ∀ j : ℕ,
    let V := jointDomain D j (· ≤ ·) ×ˢ (univ : Set (JointTest j D.N))
    let U := jointDomain D j (· < ·) ×ˢ (univ : Set (JointTest j D.N))
    ∀ R S : ExpParameters D j → Fin 8 → ℝ, ContinuousOn R V → ContinuousOn S V →
      EqOn R S U → EqOn R S V

def ExpTraceMeasurableStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (j : ℕ),
    let V := jointDomain D j (· ≤ ·)
    ∀ R : ExpParameters D j → Fin 8 → ℝ, ContinuousOn R (V ×ˢ univ) →
    ∀ (Z : Type) [MeasurableSpace Z] (x : Z → JointTimes j) (G : Z → JointTest j D.N),
    Measurable x → Measurable G → (∀ z, x z ∈ V) →
    let Y := fun z => jointExpect D ht (jointTree (x z)) (G z)
    let X := fun z => jointExpect D ht (jointTree (x z)) (timesOverlap (G z) (none,false) (none,true))
    let r := fun z => R (x z,G z)
    Measurable Y ∧ Measurable X ∧ Measurable r ∧ Measurable (fun z => X z - ∑ i, r z i)

def ExpTraceStatement : Prop :=
  ExpNamedContinuityStatement ∧ ExpStampedLimitStatement ∧ ExpGateTraceStatement ∧
    ExpVectorTraceStatement ∧ ExpTraceUniqueStatement ∧ ExpTraceMeasurableStatement ∧
    OrderedTraceStatement

end
end SKSharp
