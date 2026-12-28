module
public import SKUpper.Statements.III.PhysicalColumnParts
public import SKUpper.Statements.II.BandThermalTrace

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper
open scoped BigOperators
namespace SKUpper

def columnPrivateScoreResponse (D : Trial) (p q : Level) : ℝ :=
  let P := columnStemLaw D 0 p
  let f := columnActiveConditional D p 0
  let fbar := ∫ z, f z ∂P
  let derivTerm := fun i : Fin D.N =>
    let df := fun z => deriv (fun t => columnActiveConditional D p (columnDirection i t) z) 0
    let A := fun z => deriv (fun t => columnStemLogDensity D p (columnDirection i t) z) 0
    let H := fun t (z : ColumnStemSample D) =>
      columnProtectedConditional D (columnDirection i t) z.1 q
        (edgeField (columnRow D 0) 0 0 z.2 q)
    let dh := fun z => deriv (fun t => H t z) 0
    let ddh := fun z => deriv (deriv (fun t => H t z)) 0
    let dfbar := ∫ z, df z + A z * f z ∂P
    ∫ z, (f z - fbar) * ddh z +
      2 * (df z - dfbar + A z * (f z - fbar)) * dh z ∂P
  (((D.N : ℝ) - 1) / (D.N : ℝ)) * (incidentVariance D / (2 * (D.N : ℝ))) *
    ∑ i : Fin D.N, derivTerm i

def ColumnPrivateScoreIdentificationV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ p q : Level, p ∈ physicalInterior → q ∈ physicalInterior → q ≤ p →
      columnPrivatePart D p q = columnPrivateScoreResponse D p q

def ColumnPrivateScorePointwiseV2Statement : Prop :=
  ∀ β C₀ : ℝ, 1 < β → 0 < C₀ →
    ∃ A a : ℝ, 0 < A ∧ 0 ≤ a ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
        β = D.β → N₀ ≤ D.N → SectionFive D K tag →
        ∀ (j : ℕ) (h C₁ : ℝ) (Λ : SignedMeasure (Level × Level)),
          ColumnTestDomain D tag j C₀ C₁ h Λ →
            let F := columnDifferenceIntegrand (columnPrivateScoreResponse D)
            AEStronglyMeasurable F Λ.totalVariation ∧
            ∀ᵐ z ∂Λ.totalVariation,
              let T := longitudinal D z.2 + physicalThermalSquare D z.2
              let M := clockMass D.N D.β D.ρ
              |F z| ≤ A * logSize D.N ^ a * h * (T + Real.sqrt T / Real.sqrt M)

end SKUpper
