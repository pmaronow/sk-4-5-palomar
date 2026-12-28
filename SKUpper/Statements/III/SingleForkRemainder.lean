module
public import SKUpper.Statements.III.PositiveTaylorPriceParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def SingleForkRemainderStatement : Prop :=
  PositiveTaylorPriceActualTrialWitnessStatement ∧
  ∀ (β widthConstant fourthConstant domination : ℝ), 1 < β → 1 ≤ widthConstant →
    0 < fourthConstant → 0 < domination → ∃ C : ℝ, 0 < C ∧
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
    TaylorFourthCriterion D trial widthConstant fourthConstant →
  ∀ (j : ℕ) (Λ : SignedMeasure Level),
    (∀ᵐ p ∂Λ.totalVariation, prescribedOriginal D p) →
    Λ.totalVariation ≤ ENNReal.ofReal domination • TaylorBandRestriction D j →
      let F := fun p => signedHigherRemainder D .oneOriginal p p
      let v := bandValue D.s j
      let M := clockMass D.N D.β D.ρ
      let Q := ∫ p, |F p| ∂Λ.totalVariation
      Integrable F Λ.totalVariation ∧
        Q ≤ C * logSize D.N ^ C * TaylorScalePrice D trial .oneOriginal j widthConstant ∧
        (v ≤ 1 → Q ≤ C * logSize D.N ^ C / (M*v))

end SKUpper
