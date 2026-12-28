module
public import SKUpper.Definitions.Response

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def ColumnTestDomain (D : Trial) (tag : TrialClass) (j : ℕ) (C₀ C₁ h : ℝ)
    (Λ : SignedMeasure (Level × Level)) : Prop :=
  (D.N : ℝ) ^ (-C₀) ≤ D.s ∧ (D.N : ℝ) ^ (-C₀) ≤ h ∧ h ≤ 1 ∧
  (match tag with | .ordinary => True | .hard | .middle => h = endpointWidth D.N) ∧
  (∀ᵐ z ∂Λ.totalVariation,
    z.1 ∈ freeSupport D ∩ physicalInterior ∧ z.2 ∈ freeSupport D ∩ physicalInterior ∧
    z.2 ≤ z.1 ∧ (z.1 : ℝ) - (z.2 : ℝ) ≤ h) ∧
  Λ.totalVariation.map Prod.fst ≤ ENNReal.ofReal C₁ • (freeMeasure D).restrict (cdfBand D j) ∧
  Λ.totalVariation.map Prod.snd ≤ ENNReal.ofReal C₁ • (freeMeasure D).restrict (cdfBand D j)

def columnDifferenceIntegrand (Z : Level → Level → ℝ) (pair : Level × Level) : ℝ :=
  Z pair.2 pair.2 - Z pair.1 pair.2

def ColumnDifferenceStatement : Prop :=
  ∀ β C₀ C₁ : ℝ, 1 < β → 0 < C₀ → 0 < C₁ →
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
    ∃ N₀ : ℕ, ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → SectionFive D K tag →
      ∀ (j : ℕ) (h : ℝ) (Λ : SignedMeasure (Level × Level)),
        ColumnTestDomain D tag j C₀ C₁ h Λ →
        Integrable (columnDifferenceIntegrand (columnResponse D)) Λ.totalVariation ∧
        |signedIntegral Λ (columnDifferenceIntegrand (columnResponse D))| ≤
          C * logSize D.N ^ k * (h / (clockMass D.N D.β D.ρ * bandValue D.s j))

end SKUpper
