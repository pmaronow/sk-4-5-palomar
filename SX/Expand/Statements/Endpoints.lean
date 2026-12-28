module
public import SX.Expand.Statements.Chart
public import SX.Expand.Statements.Stamps
public import SX.Expand.Statements.PhysicalSpine

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.Placement Heat.Sites Heat.CompactRow Heat.MarkedNames Cavity Thermal

abbrev ExpTree (j : ℕ) := CompactTree (Name (JointName j))
abbrev ExpParameters (D : Trial) (j : ℕ) := JointTimes j × JointTest j D.N

def expScalar {m : ℕ} (D : Trial) (Q : CompactRow m) (j : ℕ) (A : Labels) : ExpTree j → ℝ :=
  scalarFactor Q D.profile.val (pair (none,false) (none,true)) A

def expPhysical (D : Trial) (ht : 0 < D.ρ) {j : ℕ} (A : Labels) (G : JointTest j D.N) :
    ExpTree j → ℝ :=
  clippedProductMoment D ht D.profile.val G A

def expCharge {m j : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow m) (A : Labels)
    (G : JointTest j D.N) (T : ExpTree j) : ℝ :=
  expScalar D Q j A T * expPhysical D ht A G T

def ExpScalarLimitStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (Q : CompactRow m) (j : ℕ) (A : Labels),
    ExpRetimeLimit (fun _ => expScalar D Q j A) (expScalar D Q j A)

def ExpPhysicalLimitStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (j : ℕ) (A : Labels)
    (G : ℕ → JointTest j D.N) (g : JointTest j D.N), Tendsto G atTop (𝓝 g) →
    ExpRetimeLimit (fun n => expPhysical D ht A (G n)) (expPhysical D ht A g)

def ExpChargeLimitStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (m : ℕ) (Q : CompactRow m) (j : ℕ) (A : Labels)
    (G : ℕ → JointTest j D.N) (g : JointTest j D.N), Tendsto G atTop (𝓝 g) →
    ExpRetimeLimit (fun n => expCharge D ht Q A (G n)) (expCharge D ht Q A g)

def ExpChargeBoundStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (m : ℕ) (Q : CompactRow m) (j : ℕ) (A : Labels)
    (G : JointTest j D.N) (C : ℝ), 0 ≤ C → (∀ w, ‖G w‖ ≤ C) →
    Admissible (expCharge D ht Q A G) ∧
    ∀ T, ‖expCharge D ht Q A G T‖ ≤ cumulantBound A * (C * 2^A.card)

def ExpSequenceBoundStatement : Prop :=
  ∀ (j N : ℕ) (G : ℕ → JointTest j N) (g : JointTest j N), Tendsto G atTop (𝓝 g) →
    ∃ C : ℝ, 0 ≤ C ∧ (∀ n w, ‖G n w‖ ≤ C) ∧ ∀ w, ‖g w‖ ≤ C

def ExpNamedContinuityStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (j : ℕ),
    ContinuousOn (fun z : ExpParameters D j => jointExpect D ht (jointTree z.1) z.2)
      (jointDomain D j (· ≤ ·) ×ˢ univ)

end
end SKSharp
