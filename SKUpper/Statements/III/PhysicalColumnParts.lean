module
public import SKUpper.Statements.III.PhysicalColumnKernels
public import SKUpper.Statements.III.ColumnDifference
public import SKUpper.Statements.III.PhysicalColumnScalarFlow
public import SKUpper.Statements.III.ActiveRowCornersParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open QuantitativePaper
namespace SKUpper

def PhysicalColumnFractionalColumnInterpolationStatement : Prop :=
  ∀ β C₀ C₁ : ℝ, 1 < β → 0 < C₀ → 0 < C₁ →
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), β = D.β → N₀ ≤ D.N →
        SectionFive D K tag → ∀ (j : ℕ) (h : ℝ) (Λ : SignedMeasure (Level × Level)),
          ColumnTestDomain D tag j C₀ C₁ h Λ →
          Integrable (columnDifferenceIntegrand (columnCommonPart D)) Λ.totalVariation ∧
          |signedIntegral Λ (columnDifferenceIntegrand (columnCommonPart D))| ≤
            C * logSize D.N ^ k * (h / (clockMass D.N D.β D.ρ * bandValue D.s j))

def PhysicalColumnPrivateDifferenceStatement : Prop :=
  ∀ β C₀ C₁ : ℝ, 1 < β → 0 < C₀ → 0 < C₁ →
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), β = D.β → N₀ ≤ D.N →
        SectionFive D K tag → ∀ (j : ℕ) (h : ℝ) (Λ : SignedMeasure (Level × Level)),
          ColumnTestDomain D tag j C₀ C₁ h Λ →
          Integrable (columnDifferenceIntegrand (columnPrivatePart D)) Λ.totalVariation ∧
          |signedIntegral Λ (columnDifferenceIntegrand (columnPrivatePart D))| ≤
            C * logSize D.N ^ k * (h / (clockMass D.N D.β D.ρ * bandValue D.s j))

def PhysicalColumnFirstRestSiteTransferStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
      sourceTestDomain D K trial → ∀ p q, orderedOriginals D p q →
      |activeRowPrefactor D .protectedPair * activeMixedRow D .protectedPair p q 1 -
        firstSiteColumn D p q| ≤ C / (D.N : ℝ)

end SKUpper
