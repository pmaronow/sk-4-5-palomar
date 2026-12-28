module
public import SKUpper.Statements.III.FullInputRecoveryV3

@[expose] public section
noncomputable section
namespace SKUpper

def RecoveryBoundV3Statement : Prop :=
  ∀ (β A precision : ℝ), 1 < β → 0 < A → 0 < precision →
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (E : ExtractionInput) (i : ℕ),
      D.β = β → RecoveryDomainV3 D K tag E i precision A →
      let X := extractIndexedV2 D E precision
      let M := clockMass D.N D.β D.ρ
      let v := bandValue D.s i
      let T := endpointWidth D.N
      D.ρ * integratedVariance D E.measure ≤ recoveryTerm D X +
        C * logSize D.N ^ k * D.ρ * ((1 + (recoveryCellCount X : ℝ))/(M*v) + (M*T)⁻¹) +
        C * (D.N : ℝ) ^ (-precision)

end SKUpper
