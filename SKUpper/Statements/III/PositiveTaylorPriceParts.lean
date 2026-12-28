module
public import SKUpper.Definitions.Local.III.ActiveRow

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def TaylorFourthCriterion (D : Trial) (trial : TrialClass) (widthConstant fourthConstant : ℝ) : Prop :=
  (comparisonWidth D trial widthConstant widthConstant)^2 / D.s ≤
    fourthConstant * logSize D.N ^ fourthConstant

def TaylorBandRestriction (D : Trial) (j : ℕ) : Measure Level :=
  (freeMeasure D).restrict (cdfBand D j ∩ physicalInterior)

def TaylorPriceDomain (D : Trial) (tag : MarkedTest) (j : ℕ) (C : ℝ)
    (π : Measure (Level × Level)) : Prop :=
  IsFiniteMeasure π ∧
  (∀ᵐ z ∂π, match tag with
    | .oneOriginal => prescribedOriginal D z.1 ∧ z.1 = z.2
    | .protectedPair => orderedOriginals D z.1 z.2) ∧
  π.map Prod.fst ≤ ENNReal.ofReal C • TaylorBandRestriction D j ∧
  π.map Prod.snd ≤ ENNReal.ofReal C • TaylorBandRestriction D j

def TaylorScalePrice (D : Trial) (trial : TrialClass) (tag : MarkedTest)
    (j : ℕ) (widthConstant : ℝ) : ℝ :=
  let v := bandValue D.s j
  let Δ := comparisonWidth D trial widthConstant widthConstant
  let M := clockMass D.N D.β D.ρ
  (match tag with
    | .oneOriginal => 1
    | .protectedPair => endpointWidth D.N) * (1 + Δ/v) / M

def PositiveTaylorPricePositiveThirdMomentStatement : Prop :=
  ∀ (β widthConstant fourthConstant domination : ℝ), 1 < β → 1 ≤ widthConstant →
    0 < fourthConstant → 0 < domination → ∃ C : ℝ, 0 < C ∧
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
    TaylorFourthCriterion D trial widthConstant fourthConstant →
  ∀ (tag : MarkedTest) (j : ℕ) (π : Measure (Level × Level)),
    TaylorPriceDomain D tag j domination π →
      let F := fun z : Level × Level => activeCubic D tag z.1 z.2 1 true
      Integrable F π ∧ (∫ z, |F z| ∂π) ≤
        C * logSize D.N ^ C * TaylorScalePrice D trial tag j widthConstant

def PositiveTaylorPricePositiveFourthMomentStatement : Prop :=
  ∀ (β widthConstant fourthConstant domination : ℝ), 1 < β → 1 ≤ widthConstant →
    0 < fourthConstant → 0 < domination → ∃ C : ℝ, 0 < C ∧
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
    TaylorFourthCriterion D trial widthConstant fourthConstant →
  ∀ (tag : MarkedTest) (j : ℕ) (π : Measure (Level × Level)),
    TaylorPriceDomain D tag j domination π →
      let F := fun z : Level × Level => pureFourthTaylorPrice D tag z.1 z.2
      let G := fun z : Level × Level => restoredFourthTaylorPrice D tag z.1 z.2
      let rate := match tag with
        | .oneOriginal => 1
        | .protectedPair => endpointWidth D.N
      Integrable F π ∧ Integrable G π ∧
        (∫ z, |F z| + |G z| ∂π) ≤ C * logSize D.N ^ C * rate / clockMass D.N D.β D.ρ

def PositiveTaylorPriceActualTrialWitnessStatement : Prop :=
  ∀ (β widthConstant : ℝ), 1 < β → 1 ≤ widthConstant → ∃ C : ℝ, 0 < C ∧
  ∃ N₀ : ℕ, ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
  sourceTestDomain D K trial → N₀ ≤ D.N →
    (trial ≠ .ordinary ∨ D.s = scheduledFloor D.N β ∧ hardStart D.N/2 ≤ D.ρ) →
      TaylorFourthCriterion D trial widthConstant C

end SKUpper
