module

public import SX.Short.Statements.GrowthBase

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology

namespace SKSharp
noncomputable section

open UpperFlank BudgetScale Heat Heat.Spine Heat.Sites Energy Moving

def GrowthDegree (J : ℕ) (u : ℝ) (f : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ K : ℕ, ∀ d k : ℕ, k ≤ J*(d+1) → ∀ A : ℝ, 1 ≤ A →
    0 ≤ f d k A ∧ f d k A ≤ Sides.price d K*A^u

def GrowthRankRatesStatement : Prop :=
  ∀ s : UpperWeightedScales, s.Positive → ∀ J : ℕ,
    GrowthDegree J 0 (fun _ k _ => s.side k) ∧
    GrowthDegree J 5 s.ranked ∧ GrowthDegree J 2 (fun _ k A => s.stemPrice k A)

def GrowthErrorRatesStatement : Prop :=
  ∀ s : UpperWeightedScales, s.Positive → ∀ J : ℕ,
    GrowthDegree J 0 (fun _ k _ => s.side k) →
    GrowthDegree J 5 s.ranked → GrowthDegree J 2 (fun _ k A => s.stemPrice k A) →
    GrowthDegree J (11/2) s.error ∧ GrowthDegree J (5/2) s.slope

def GrowthTotalRatesStatement : Prop :=
  ∀ s : UpperWeightedScales, s.Positive → ∀ J : ℕ,
    GrowthDegree J 0 (fun _ k _ => s.side k) →
    GrowthDegree J (11/2) s.error → GrowthDegree J (5/2) s.slope →
    GrowthDegree J 13 s.total

def GrowthDegreeStatement : Prop :=
  ∀ s : UpperWeightedScales, s.Positive → ∀ J : ℕ, GrowthDegree J 13 s.total

def growthUnary : GrowthRule := fun R k =>
  ∀ a, R.active a →
    let q := R.mark a
    Majorant R.χ (fun z => SKUpper.longitudinal R.D (q z)) (R.price k*R.A^4/R.M) ∧
    Majorant R.χ (fun z => ∫ ω, V R.D (q z) ω ∂Path.law R.D) (R.price k*R.A^4/R.M)

def growthPair : GrowthRule := fun R k =>
  ∀ a b, R.active a → R.active b →
    let q := R.mark a
    let t := R.mark b
    (∀ᵐ z ∂ R.χ, |(t z:ℝ)-(q z:ℝ)| ≤ Real.sqrt R.r) →
    Majorant R.χ (fun z => weightedJ R.D (q z) (t z) R.W R.order) (R.price k*R.A^13/R.M) ∧
    Majorant R.χ (fun z => ∫ ω, pairProjection R.D (q z) (t z) R.W R.order ω * V R.D (q z) ω
      ∂Path.law R.D) (R.price k*R.A^6/R.M)

def growthThermal : GrowthRule := fun {p} {_} R k =>
  ShortGrowthThermalAt R.D R.ζ R.χ R.x R.q R.m p.e p.P k

def GrowthUnaryStatement : Prop := GrowthNext growthBase growthUnary

def GrowthPairStatement : Prop :=
  GrowthDegreeStatement → GrowthNext growthBase growthPair

def GrowthWordStatement : Prop :=
  GrowthNext (growthBoth growthBase (growthBoth growthUnary growthPair)) growthThermal

def GrowthThermalStatement : Prop := GrowthReady growthThermal

end
end SKSharp
