module

public import SX.Short.Statements.GrowthCut

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology

namespace SKSharp
noncomputable section

open UpperFlank BudgetScale

def growthSlices : GrowthRule := fun {p} {_} R _ =>
  ∀ w : GrowthInput R, ∀ (η : Measure p.T) [IsFiniteMeasure η] (f : p.T → ℝ),
    Measurable f → (∀ z, |f z| ≤ 1) → ∀ a : ℝ,
    (∀ t, Integrable (fun z => f z * (a * w.zero z t)) η) ∧
    MemLp (fun t => ∫ z, f z * (a * w.zero z t) ∂η) 2 (physicalLaw R.D)

def growthMixedRank : GrowthRule := fun {p} {_} R _ =>
  ∀ a : Option ℝ, a = none ∨ a = some 0 →
    ∃ x : p.T → ℝ, Measurable x ∧ R.χ.map x ≤ volume ∧
      (∀ᵐ z ∂ R.χ, x z ∈ Ioo 0 (R.ζ.real univ)) ∧
      (∀ᵐ z ∂ R.χ, cellIndex R.W (R.q z) = cellIndex R.W (rankMark R.ζ 0 (x z))) ∧
      R.mark a =ᵐ[R.χ] rankMark R.ζ 0 ∘ x

def growthMixedBudget : GrowthRule := fun R k =>
  ∀ a : Option ℝ, a = none ∨ a = some 0 →
    weightedMixedMoment R.D R.χ R.q (R.mark a) R.W 2 ≤ R.price k*R.A^(1/200:ℝ)/R.M

def growthSuffix : GrowthRule := fun {p} {_} R k =>
  ∀ w : GrowthInput R, ∃ (B : Type) (_ : Fintype B) (len : B → ℕ)
    (u : ∀ b, Fin (len b) → Option ℝ) (v : ∀ b, Fin (len b) → Bool)
    (a : B → p.T → ℝ) (P : B → ℝ) (c : p.T → ℝ),
    (∀ b, 1 ≤ len b ∧ len b ≤ w.h) ∧ (∀ b i, R.active (u b i)) ∧
    (∀ b, Measurable (a b)) ∧ (∀ b, 0 < P b) ∧ (∀ b, ∀ᵐ z ∂ R.χ, |a b z| ≤ P b) ∧
    (Fintype.card B:ℝ)*(∑ b, (P b)^2) ≤ R.price k ∧
    Measurable c ∧ (∀ᵐ z ∂ R.χ, |c z| ≤ R.price k) ∧
    ∀ᵐ z ∂ R.χ, ∀ t, w.zero z t =
      c z + ∑ b, a b z*normalizedRankProduct R.D R.ζ R.x R.q R.H R.W (u b) (v b) z t

def growthFirstUnary : GrowthRule := fun R k =>
  R.m = 0 → ∀ w : GrowthInput R, w.seed = 1 →
    ShortGrowthPartitionAt R.D R.χ w.zero R.m w.seed k w.clipped

def growthFirstMixed : GrowthRule := fun R k =>
  R.m = 0 → ∀ w : GrowthInput R, w.seed = 2 →
    ShortGrowthPartitionAt R.D R.χ w.zero R.m w.seed k w.clipped

def growthLater : GrowthRule := fun R k =>
  0 < R.m → ∀ w : GrowthInput R,
    ShortGrowthPartitionAt R.D R.χ w.zero R.m w.seed k w.clipped

def growthPartition : GrowthRule := fun R k =>
  ∀ w : GrowthInput R, ShortGrowthPartitionAt R.D R.χ w.zero R.m w.seed k w.clipped

def GrowthSlicesStatement : Prop := GrowthNext growthData growthSlices
def GrowthMixedRankStatement : Prop := GrowthNext growthBase growthMixedRank
def GrowthMixedBudgetStatement : Prop :=
  GrowthNext (growthBoth growthBase growthMixedRank) growthMixedBudget
def GrowthSuffixStatement : Prop := GrowthNext growthData growthSuffix
def GrowthFirstUnaryStatement : Prop :=
  GrowthNext (growthBoth growthData growthSlices) growthFirstUnary
def GrowthFirstMixedStatement : Prop :=
  GrowthNext (growthBoth (growthBoth growthData growthSlices) growthMixedBudget) growthFirstMixed
def GrowthLaterStatement : Prop :=
  GrowthNext (growthBoth (growthBoth growthData growthSlices) growthSuffix) growthLater

def GrowthPartitionStatement : Prop :=
  ExpandStatement → JointErrorsStatement → GrowthReady growthPartition

end
end SKSharp
