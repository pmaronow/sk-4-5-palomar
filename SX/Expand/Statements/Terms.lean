module
public import SX.Expand.Statements.Gates

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.Placement Heat.Sites Heat.CompactRow Heat.MarkedNames Cavity Thermal

def ExpTraceSumStatement : Prop :=
  ∀ (D : Trial) (j : ℕ) (ι : Type) (s : Finset ι) (f : ι → ExpParameters D j → ℝ),
    (∀ i, ExpExtends D (f i)) → ExpExtends D (fun z => ∑ i ∈ s, f i z)

def ExpPoolTraceStatement : Prop :=
  ∀ (D : Trial) (j : ℕ) (pool : Labels) (k : ℕ) (f : Labels → ExpParameters D j → ℝ),
    (∀ A, ExpExtends D (f A)) → ExpExtends D (fun z => poolAverage pool k (fun A => f A z))

def ExpProductGateStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (m : ℕ) (Q : CompactRow m) (j : ℕ)
    (A : Labels) (z : ExpParameters D j),
    expGate D ht Q A [] (tags marks A) z =
      productResponse D ht Q z.2 (pair (none,false) (none,true)) (jointTree z.1) A

def ExpOffGateStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (m : ℕ) (Q : CompactRow m) (j i : ℕ)
    (z : ExpParameters D j),
    expGate D ht Q {i} [pairClockGate i false] (marks i) z =
      linearResponseOff D ht Q z.2 (none,false) (none,true) (jointTree z.1) i z.1.2

def ExpProductTraceStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), (∀ p, freeMeasure D {p} = 0) →
    ∀ (m : ℕ) (Q : CompactRow m) (j : ℕ) (A : Labels),
    ExpExtends D (fun z : ExpParameters D j =>
      productResponse D ht Q z.2 (pair (none,false) (none,true)) (jointTree z.1) A)

def ExpTaylorTraceStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), (∀ p, freeMeasure D {p} = 0) →
    ∀ (m : ℕ) (Q : CompactRow m) (j h : ℕ) (pool : Labels),
    ExpExtends D (fun z : ExpParameters D j =>
      combTaylorTerm D ht Q (none,false) (none,true) z.2 (jointTree z.1) pool h)

def ExpEntry (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m)
    (j k : ℕ) (pool : Labels) (i : Fin 8) : Prop :=
  ExpExtends D (fun z : ExpParameters D j => jointTerms D ht Q pool k z.1 z.2 i)

def ExpPolynomialEntriesStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), (∀ p, freeMeasure D {p} = 0) →
    ∀ (m : ℕ) (Q : CompactRow m) (j k : ℕ) (pool : Labels),
    let E := ExpEntry D ht Q j k pool
    E 0 ∧ E 6 ∧ E 7

def ExpLinearEntriesStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), (∀ p, freeMeasure D {p} = 0) →
    ∀ (m : ℕ) (Q : CompactRow m) (j k : ℕ) (pool : Labels),
    let E := ExpEntry D ht Q j k pool
    E 1 ∧ E 2

def ExpQuadraticEntriesStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), (∀ p, freeMeasure D {p} = 0) →
    ∀ (m : ℕ) (Q : CompactRow m) (j k : ℕ) (pool : Labels),
    let E := ExpEntry D ht Q j k pool
    E 3 ∧ E 4 ∧ E 5

def ExpVectorTraceStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), (∀ p, freeMeasure D {p} = 0) →
    ∀ (m : ℕ) (Q : CompactRow m) (j k : ℕ) (pool : Labels),
    ∃ R : ExpParameters D j → Fin 8 → ℝ, Continuous R ∧
      ∀ x ∈ jointDomain D j (· < ·), ∀ G, R (x,G) = jointTerms D ht Q pool k x G

end
end SKSharp
