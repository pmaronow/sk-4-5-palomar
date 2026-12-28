module
public import SKUpper.Definitions.Partitions
public import SKUpper.Definitions.Local.V.SweepPhysical

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def SweepFlankOn (h : Hierarchy) (path : List Core) (c : Core) (π : ProbabilityMeasure Level) : Prop :=
  path ∈ h.formed ∧ path.getLast? = some c ∧
    ∃ l r, c.flanks = some (l,r) ∧ (π = l ∨ π = r)

def SweepAncestorDisplacement (D : Trial) (path : List Core) (H η : ℝ)
    (bound : Core → ℝ) : Prop :=
  ∀ (j : ℕ) (a : Core), j + 1 < path.length → path[j]? = some a →
    H ≤ bound a ∧ (j = 0 → bound a = 4) ∧
    ∀ (l r : Level), l ∈ Icc a.untrimmed.lo a.untrimmed.hi →
      r ∈ Icc a.untrimmed.lo a.untrimmed.hi →
      (physicalLaw D).real {z | bound a < sweepSquaredDisplacement D l r z} ≤
        if j = 0 then 0 else 16 * (D.N : ℝ)^3 * η

structure SweepLagChoice where
  depth : ℕ
  ancestor : Core

def SweepLagChoice.On (D : Trial) (K : Constants D.β) (i j : ℕ) (path : List Core)
    (π : ProbabilityMeasure Level) (choice : SweepLagChoice) : Prop :=
  let e := sweepLagLength D K i j
  let u := bandScale D.N D.ρ
  let v := bandValue D.s i
  let g := fun c : Core => guardWidth K.guardFraction c.width u v
  choice.depth + 1 < path.length ∧ path[choice.depth]? = some choice.ancestor ∧
  0 < e ∧ 2 * e ≤ g choice.ancestor ∧
  (∀ t p, t + 1 < path.length → path[t]? = some p → 2 * e ≤ g p → t ≤ choice.depth) ∧
  (∀ q ∈ (π : Measure Level).support,
    (choice.ancestor.untrimmed.lo : ℝ) ≤ (q : ℝ) - 2 * e ∧ q ≤ choice.ancestor.untrimmed.hi) ∧
  (choice.depth + 2 < path.length →
    ∃ next, path[choice.depth + 1]? = some next ∧ 2 * e > g next ∧
      choice.ancestor.width = 2 * next.width ∧
      choice.ancestor.width ≤ (4 / K.guardFraction) * e * Real.sqrt (v/u) ∧
      e⁻¹ ≤ (2 / K.guardFraction) / endpointWidth D.N)

def SweepClockOn (D : Trial) (K : Constants D.β) (i : ℕ) (term : SweepLagTerm)
    (π : ProbabilityMeasure Level) : Prop :=
  let a := sweepElapsedLength D K i term
  let v := bandValue D.s i
  ∀ q ∈ (π : Measure Level).support, sweepEarlier q a < q ∧
    (sweepEarlier q a : ℝ) = (q : ℝ) - a ∧
    clockMass D.N D.β D.ρ * a * v^2 ≤ elapsedClock D (sweepEarlier q a) q

def HardSweepOn (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ) (h : Hierarchy)
    (cuts : CutData) (E : ExtractionInput) (firstPayment payment : ℝ) : Prop :=
  1 < D.β ∧ Standing K D.N ∧ bandValue D.s i ≤ 1 ∧ D.ρ ∈ Icc (hardStart D.N) (middleStart D.N K.cutoff) ∧
    HardHierarchyCertificate D μ K i false h cuts E firstPayment payment

end SKUpper
