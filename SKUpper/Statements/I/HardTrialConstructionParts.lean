module
public import SKUpper.Statements.I.SameTimeComparison
public import SKUpper.Statements.I.RankSlopeDensityParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace SKUpper

def HardWindow (D : Trial) (K : Constants D.β) : Prop :=
  Standing K D.N ∧ D.s = scheduledFloor D.N D.β ∧
    D.ρ ∈ Icc (hardStart D.N) (middleStart D.N K.cutoff)

def MiddleWindow (D : Trial) (K : Constants D.β) : Prop :=
  Standing K D.N ∧ D.s = scheduledFloor D.N D.β ∧
    D.ρ ∈ Icc (middleStart D.N K.cutoff) (stableStart D.N)

def blockRight (D : Trial) (i : ℕ) : ℝ :=
  min (1 - D.s) (blockLeft D.N (i + 1))

def constantParent (O : Trial) (i : ℕ) : Prop :=
  blockLeft O.N i < blockRight O i ∧ ¬ increasingBlock O i

def FixedCenterParentMoments (D O : Trial) (b : ℝ) : Prop :=
  ∀ (indices : Finset ℕ) (weight : ℕ → ℝ → ℝ),
    (∀ i ∈ indices, Measurable (weight i) ∧ constantParent O i ∧
      ∀ w : ℝ, 0 ≤ weight i w ∧ (w ∉ blockInterior O.N O.s i → weight i w = 0)) →
    (∀ᵐ w ∂freeRanks D.s, (∑ i ∈ indices, weight i w) ≤ 1) →
    (∑ i ∈ indices, ∫ w, (canonicalFreeRank D w - (blockBounds O i).1)^2 *
        weight i w ∂freeRanks D.s) ≤ (b + rampWeight D.N)^2

def HardTrialCenterGeometryStatement : Prop :=
  ∀ (O : Trial) (K : Constants O.β), 1 < O.β → HardWindow O K → Ordinary O →
    IsCenter O.s (hardCenter O) ∧
    CenterRadius O (hardCenter O) (hardRadius O.N O.ρ) ∧
    RankSlope (hardCenter O) (Ioo 0 (1 - O.s)) (rampWeight O.N / (1 - O.s)) ∧
    (∀ i : ℕ, ∀ w ∈ blockInterior O.N O.s i,
      (blockBounds O i).1 ≤ canonicalFreeRank O w ∧
      canonicalFreeRank O w ≤ (blockBounds O i).2 ∧
      (constantParent O i → hardBase O w = (blockBounds O i).1) ∧
      (increasingBlock O i →
        hardBase O w = (blockBounds O i).1 + (w - blockLeft O.N i) / centerSlopeDenom O.N O.ρ +
          min (canonicalFreeRank O w - (blockBounds O i).1)
            ((blockBounds O i).2 - (blockBounds O i).1 -
              (blockRight O i - blockLeft O.N i) / centerSlopeDenom O.N O.ρ))) ∧
    (∀ i : ℕ, increasingBlock O i →
      RankSlope (hardCenter O) (blockInterior O.N O.s i) (1 / centerSlopeDenom O.N O.ρ))

def HardTrialConstantParentMomentStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (μ : Profile D.s),
    1 < D.β → HardWindow D K → HardTrialAgainst D μ →
    FixedCenterBudget D (hardCenter (atProfile D μ)) (hardRadius D.N D.ρ) →
    FixedCenterParentMoments D (atProfile D μ) (hardRadius D.N D.ρ)

end SKUpper
