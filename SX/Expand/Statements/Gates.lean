module
public import SX.Expand.Statements.Endpoints
public import SX.Expand.Statements.StrictBase

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.Placement Heat.Sites Heat.CompactRow Heat.MarkedNames Cavity Thermal

def ExpExtends (D : Trial) {j : ℕ} (f : ExpParameters D j → ℝ) : Prop :=
  ∃ R : ExpParameters D j → ℝ, Continuous R ∧
    ∀ x ∈ jointDomain D j (· < ·), ∀ G, R (x,G) = f (x,G)

def expGate {m j : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow m) (A : Labels)
    (gs : List (ClockGate (Name (JointName j)))) (xs : List (Name (JointName j)))
    (z : ExpParameters D j) : ℝ :=
  gatedProductRun D ht Q z.2 (pair (none,false) (none,true)) A z.1.2 gs (jointTree z.1) xs

def expMarked {m j : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow m) (A : Labels)
    (gs : List (ClockGate (Name (JointName j)))) (l : List (Name (JointName j) × Level))
    (T : ExpTree j) (σ : JointTimes j → Times) (u : Level) (z : ExpParameters D j) : ℝ :=
  stampedRun (.ofFree D.s (freeMeasure D)) 0 l T (σ z.1) u gs (expCharge D ht Q A z.2)

def ExpSlotsStatement : Prop :=
  ∀ (X : Type) (T : CompactTree X) (xs : List X),
    ∃ l : List (X × Level), l.map Prod.fst = xs ∧ Unused 0 T l ∧ 1 ∉ l.map Prod.snd

def ExpMarkedContinuousStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), (∀ p, freeMeasure D {p} = 0) →
    ∀ (m : ℕ) (Q : CompactRow m) (j : ℕ) (A : Labels)
    (gs : List (ClockGate (Name (JointName j)))) (l : List (Name (JointName j) × Level))
    (T : ExpTree j) (σ : JointTimes j → Times) (u : Level),
    Unused 0 T l → u ∈ T.forkNodes → (∀ r, Continuous (fun x => σ x r)) →
    Continuous (expMarked D ht Q A gs l T σ u)

def ExpMarkedMatchStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), (∀ p, freeMeasure D {p} = 0) →
    ∀ (m : ℕ) (Q : CompactRow m) (j : ℕ) (A : Labels)
    (gs : List (ClockGate (Name (JointName j)))) (l : List (Name (JointName j) × Level))
    (T : ExpTree j) (σ : JointTimes j → Times) (u : Level),
    Unused 0 T l → u ∈ T.forkNodes → 1 ∉ l.map Prod.snd →
    ∀ x ∈ jointDomain D j (· < ·), σ x 0 = 0 → σ x 1 = 1 → σ x u = x.2 →
    T.retimeClocks (σ x) = jointTree x →
    (∀ v ∈ insert 1 T.forkNodes, v ≠ u → σ x v ≠ σ x u) →
    ∀ G : JointTest j D.N,
      expMarked D ht Q A gs l T σ u (x,G) = expGate D ht Q A gs (l.map Prod.fst) (x,G)

def ExpGateTraceStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), (∀ p, freeMeasure D {p} = 0) →
    ∀ (m : ℕ) (Q : CompactRow m) (j : ℕ) (A : Labels)
    (gs : List (ClockGate (Name (JointName j)))) (xs : List (Name (JointName j))),
    ExpExtends D (expGate D ht Q A gs xs)

end
end SKSharp
