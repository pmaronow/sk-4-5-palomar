module
public import SKUpper.Definitions.Local.III.Recovery
public import SKUpper.Statements.III.IndexedExtractionV3
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Statements.II.MeanBinTails
public import SKUpper.Statements.II.UnaryPin

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def RecoveryDomainV3 (D : Trial) (K : Constants D.β) (tag : TrialClass) (E : ExtractionInput)
    (i : ℕ) (precision A : ℝ) : Prop :=
  (tag = .hard ∨ tag = .middle) ∧ SectionFive D K tag ∧ MomentTrial D ∧
  0 < precision ∧ 0 < A ∧ Measurable (multiplierGap D) ∧
  (∀ q : Level, (freeMeasure D) {q} = 0) ∧
  (∀ x ∈ E.cuts.physicalHull, ∀ y ∈ E.cuts.physicalHull, |x-y| ≤ A * bandValue D.s i) ∧
  (∀ x ∈ E.cuts.meanHull, ∀ y ∈ E.cuts.meanHull, |x-y| ≤ A * bandValue D.s i) ∧
  ∃ sources physicalOrigin cdfOrigin, ExtractionDomainV2 D E i sources physicalOrigin cdfOrigin

def FullInputRecoveryFullMeanBinsV3Statement : Prop :=
  ∀ (β A : ℝ), 1 < β → 0 < A → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (E : ExtractionInput)
      (i : ℕ) (precision : ℝ),
      D.β = β → RecoveryDomainV3 D K tag E i precision A →
      let X := extractIndexedV2 D E precision
      let π := orderedTest X
      let M := clockMass D.N D.β D.ρ
      let v := bandValue D.s i
      let T := endpointWidth D.N
      ∃ bins : List (Set ℝ), RecoveryBinsOn D E bins ∧
        (bins.length : ℝ) ≤ (8 * A + 3) * (1+v/T) ∧
        (∀ J ∈ bins, ∀ positive : Bool,
          recoveryMeanTail D i J positive ≤ C * logSize D.N ^ k / (M*v)) ∧
        Integrable (diagonalRecoveryTrace D) π ∧
        D.ρ * integratedVariance D (π.map Prod.snd) ≤
          (∫ z, diagonalRecoveryTrace D z ∂π) +
            D.ρ * C * logSize D.N ^ k * ((M*v)⁻¹ + (M*T)⁻¹)

def FullInputRecoveryOrderedPairTraceV3Statement : Prop :=
  ∀ (β A precision : ℝ), 1 < β → 0 < A → 0 < precision →
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (E : ExtractionInput)
      (i : ℕ),
      D.β = β → RecoveryDomainV3 D K tag E i precision A →
      let X := extractIndexedV2 D E precision
      let π := orderedTest X
      let M := clockMass D.N D.β D.ρ
      let v := bandValue D.s i
      (∀ R ∈ X.pieces, Integrable (orderedRecoveryTrace D) (rectangleLaw R.piece R.rankIndex) ∧
        |∫ z, orderedRecoveryTrace D z ∂rectangleLaw R.piece R.rankIndex| ≤
           D.ρ * C * logSize D.N ^ k * Real.sqrt 2 / (M*v)) ∧
      Integrable (orderedRecoveryTrace D) π ∧
      |∫ z, orderedRecoveryTrace D z ∂π| ≤
        D.ρ * C * logSize D.N ^ k * (1 + (recoveryCellCount X : ℝ)) / (M*v)

def FullInputRecoveryMissedRankTailV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (E : ExtractionInput)
    (i : ℕ) (precision A : ℝ),
    RecoveryDomainV3 D K tag E i precision A →
    let X := extractIndexedV2 D E precision
    D.ρ * integratedVariance D E.measure ≤
      D.ρ * integratedVariance D ((orderedTest X).map Prod.snd) +
        (D.N : ℝ) ^ (-precision)

end SKUpper
