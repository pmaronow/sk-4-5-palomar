module
public import SKUpper.Statements.III.PositiveTaylorPriceParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def TwoForkRemainderStatement : Prop :=
  ∀ (β widthConstant fourthConstant domination multiplierBound : ℝ),
    1 < β → 1 ≤ widthConstant → 0 < fourthConstant → 0 < domination → 0 < multiplierBound →
    ∃ C : ℝ, 0 < C ∧
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
    TaylorFourthCriterion D trial widthConstant fourthConstant →
  ∀ (j : ℕ) (π : Measure (Level × Level)), TaylorPriceDomain D .protectedPair j domination π →
    let F := fun z : Level × Level => signedHigherRemainder D .protectedPair z.1 z.2
    let P := C * logSize D.N ^ C * TaylorScalePrice D trial .protectedPair j widthConstant
    let early := π.map Prod.snd
    let diagonal := π.map diagonalMap
    diagonal.map Prod.fst = early ∧ diagonal.map Prod.snd = early ∧
    Integrable F π ∧ Integrable (F ∘ diagonalMap) π ∧
    (∫ z, |F z| ∂π) ≤ P ∧ (∫ z, |F (diagonalMap z)| ∂π) ≤ P ∧
    (∀ (Λ : SignedMeasure (Level × Level)), Λ.totalVariation = π →
      (SignedMeasure.totalVariation (Λ.map diagonalMap)) ≤ diagonal ∧
      Integrable F (SignedMeasure.totalVariation (Λ.map diagonalMap)) ∧
      (∫ z, |F z| ∂(SignedMeasure.totalVariation (Λ.map diagonalMap))) ≤ P) ∧
    ∀ w : Level × Level → ℝ, Measurable w → (∀ᵐ z ∂π, |w z| ≤ multiplierBound) →
      Integrable (fun z => w z * F z) π ∧ Integrable (fun z => w z * F (diagonalMap z)) π ∧
      (∫ z, |w z * F z| ∂π) ≤ P ∧ (∫ z, |w z * F (diagonalMap z)| ∂π) ≤ P

end SKUpper
