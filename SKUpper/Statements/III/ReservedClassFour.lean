module
public import SKUpper.Definitions.Local.III.ReservedSummands
public import SKUpper.Statements.III.ClassifySignedTermsParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SKUpper

def ReservedExteriorDomain (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (i : ℕ) (π : Measure (Level × Level)) (C G : ℝ) : Prop :=
  SectionFive D K tag ∧ 0 < D.ρ ∧ 0 < signedBand D i ∧
  0 < π.real univ ∧ π.real univ ≤ C * signedBand D i ∧
  (∀ᵐ z ∂π, IsPrescribed D z.1 ∧ IsPrescribed D z.2 ∧
    z.1 ∈ cdfBand D i ∧ z.2 ∈ cdfBand D i ∧
    |responseWeight D z| ≤ C ∧ (z.2 < z.1 → (varianceMap D z.2 : ℝ) ≤ G * signedBand D i)) ∧
  (∀ c ∈ ({3,6} : Finset (Fin 13)), PairedExteriorDomain D π
    (fun z => componentClassValue D z.1 z.2 c)
    (fun z => componentClassValue D z.2 z.2 c)) ∧
  let μ := classFourVariation D i π
  let ν := ENNReal.ofReal C • (freeMeasure D).restrict (cdfBand D i)
  μ ≤ ENNReal.ofReal C • π ∧ μ.map Prod.fst ≤ ν ∧ μ.map Prod.snd ≤ ν

def reservedCone (D : Trial) (i : ℕ) (π : Measure (Level × Level)) (a : ℝ) : ℝ :=
  a / signedMass D +
    signedMesh D * Real.sqrt (signedBand D i * orderedOverflow D π a / signedMass D)

def signedPrecisionError (D : Trial) (P : ℝ) : ℝ := (D.N:ℝ)^(-P)

def ReservedGroupsClassFourPrivateForkStatement : Prop :=
  ∀ (β C G P : ℝ), 1 < β → 0 < C → 0 < G → 0 < P →
  ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
      (π : Measure (Level × Level)) (a : ℝ), D.β = β →
      ReservedExteriorDomain D K tag i π C G →
      signedMesh D ≤ a →
      |signedClassIntegral D 3 π| ≤
        A * logSize D.N ^ k * reservedCone D i π a + A * signedPrecisionError D P

end SKUpper
