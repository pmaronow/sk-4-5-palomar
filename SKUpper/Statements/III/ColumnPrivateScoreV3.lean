module
public import SKUpper.Statements.III.ColumnPrivateDifferenceV2
public import SKUpper.Statements.III.ColumnCommonDensityV2

@[expose] public section
noncomputable section

open MeasureTheory Set QuantitativePaper
open scoped BigOperators

namespace SKUpper

abbrev ColumnPrivateFixedSampleV3 (D : Trial) :=
  ColumnStemSample D × (ColumnFuture D × ColumnFuture D)

def columnPrivateEntranceV3 (D : Trial) (q : Level) (z : ColumnStemSample D) :
    Fin (D.N + 1) → ℝ :=
  edgeField (columnRow D 0) 0 0 z.2 q

def columnPrivatePairLawV3 (D : Trial) (q : Level) (z : ColumnStemSample D) :
    Measure (ColumnFuture D × ColumnFuture D) :=
  let P := columnFutureLaw D 0 z.1 q (columnPrivateEntranceV3 D q z)
  P.prod P

def columnPrivateFixedLawV3 (D : Trial) (q : Level) : Measure (ColumnPrivateFixedSampleV3 D) :=
  (columnStemLaw D 0 q).bind fun z => (columnPrivatePairLawV3 D q z).map (Prod.mk z)

def columnPrivateClipResidualV3 (D : Trial) (q : Level) (z : ColumnPrivateFixedSampleV3 D) : ℝ :=
  columnProtectedTest D q z.2 - columnStemProtectedZero D q z.1

def columnPrivateOldReadoutV3 (D : Trial) (q : Level) (z : ColumnPrivateFixedSampleV3 D) :
    Couplings (D.N + 1) × (Level → Fin D.N → ℝ) ×
      ((Level → Fin D.N → ℝ) × Configuration D.N) ×
      ((Level → Fin D.N → ℝ) × Configuration D.N) :=
  let R := columnRow D 0
  let x := columnPrivateEntranceV3 D q z.1
  (z.1.1,
    (fun r i => observedSegment R 0 q 0 z.1.2 r i.castSucc),
    ((fun r i => observedSegment R q 1 x z.2.1.1 r i.castSucc), columnOldSpins D z.2.1.2),
    ((fun r i => observedSegment R q 1 x z.2.2.1 r i.castSucc), columnOldSpins D z.2.2.2))

def columnPrivateCenteredCoefficientV3 (D : Trial) (q : Level)
    (U : ColumnPrivateFixedSampleV3 D → ℝ) : ColumnPrivateFixedSampleV3 D → ℝ :=
  let P := columnPrivateFixedLawV3 D q
  let old := MeasurableSpace.comap (columnPrivateOldReadoutV3 D q) inferInstance
  let stem := MeasurableSpace.comap (Prod.fst : ColumnPrivateFixedSampleV3 D → ColumnStemSample D)
    inferInstance
  let V := MeasureTheory.condExp old P U
  V - MeasureTheory.condExp stem P V

def columnPrivateActiveAtV3 (D : Trial) (p : Level) (θ : Fin D.N → ℝ)
    (g : Couplings (D.N + 1)) (x : Fin (D.N + 1) → ℝ) : ℝ :=
  (∫ y, columnProbeSpin D y.2 ∂columnFutureLaw D θ g p x) ^ 2

def columnPrivateActiveCenterV3 (D : Trial) (p : Level) (z : ColumnStemSample D) : ℝ :=
  columnActiveConditional D p 0 z - ∫ s, columnActiveConditional D p 0 s ∂columnStemLaw D 0 p

def columnPrivateActiveFirstV3 (D : Trial) (p : Level) (i : Fin D.N) (z : ColumnStemSample D) : ℝ :=
  deriv (fun t => columnStemActiveDirection D p i t z) 0

def columnPrivateLogFirstV3 (D : Trial) (p : Level) (i : Fin D.N) (z : ColumnStemSample D) : ℝ :=
  deriv (fun t => columnStemLogDirection D p i t z) 0

def columnPrivateActiveFirstMeanV3 (D : Trial) (p : Level) (i : Fin D.N) : ℝ :=
  ∫ s, columnPrivateActiveFirstV3 D p i s +
    columnPrivateLogFirstV3 D p i s * columnActiveConditional D p 0 s ∂columnStemLaw D 0 p

def columnPrivateMixedAtStemV3 (D : Trial) (p : Level) (i : Fin D.N) (z : ColumnStemSample D) : ℝ :=
  columnPrivateActiveFirstV3 D p i z - columnPrivateActiveFirstMeanV3 D p i +
    columnPrivateLogFirstV3 D p i z * columnPrivateActiveCenterV3 D p z

def columnPrivateExtensionLogV3 (D : Trial) (p q : Level) (θ : Fin D.N → ℝ)
    (g : Couplings (D.N + 1)) (x : Fin (D.N + 1) → ℝ)
    (w : VectorBrownianSample (D.N + 1)) : ℝ :=
  let R := columnRow D θ
  if q = p then 0 else
    (D.profile.val : Measure Level).real (Iio p) * rowPotential R g p (edgeField R q x w p) -
    cdf D q * rowPotential R g q x -
    ∫ r in Ioo q p, rowPotential R g r (edgeField R q x w r) ∂freeMeasure D

def columnPrivateTransportedActiveV3 (D : Trial) (p q : Level) (z : ColumnStemSample D) : ℝ :=
  let R := columnRow D 0
  let x := columnPrivateEntranceV3 D q z
  let fbar := ∫ s, columnActiveConditional D p 0 s ∂columnStemLaw D 0 p
  ∫ w, columnPrivateActiveAtV3 D p 0 z.1 (edgeField R q x w p) - fbar ∂freshEdge R z.1 q p x

def columnPrivateTransportedMixedV3 (D : Trial) (p q : Level) (i : Fin D.N)
    (z : ColumnStemSample D) : ℝ :=
  let R := columnRow D 0
  let x := columnPrivateEntranceV3 D q z
  let fbar := ∫ s, columnActiveConditional D p 0 s ∂columnStemLaw D 0 p
  ∫ w, (
    let y := edgeField R q x w p
    let df := deriv (fun t => columnPrivateActiveAtV3 D p (columnDirection i t) z.1 y) 0
    let A := columnPrivateLogFirstV3 D q i z +
      deriv (fun t => columnPrivateExtensionLogV3 D p q (columnDirection i t) z.1 x w) 0
    df - columnPrivateActiveFirstMeanV3 D p i + A * (columnPrivateActiveAtV3 D p 0 z.1 y - fbar))
    ∂freshEdge R z.1 q p x

def columnPrivateMixedAtOriginalV3 (D : Trial) (p q : Level) : ℝ :=
  ((D.N : ℝ)⁻¹) * ∑ i : Fin D.N,
    ∫ z, let H := fun t => columnProtectedConditional D (columnDirection i t) z.1 q
                (columnPrivateEntranceV3 D q z)
         2 * columnPrivateMixedAtStemV3 D p i z * deriv H 0 ∂columnStemLaw D 0 p

def columnPrivateQuadraticAtOriginalV3 (D : Trial) (p q : Level) : ℝ :=
  ((D.N : ℝ)⁻¹) * ∑ i : Fin D.N,
    ∫ z, let H := fun t => columnProtectedConditional D (columnDirection i t) z.1 q
                (columnPrivateEntranceV3 D q z)
         columnPrivateActiveCenterV3 D p z * deriv (deriv H) 0 ∂columnStemLaw D 0 p

def columnPrivateMixedCoefficientV3 (D : Trial) (p q : Level) (z : ColumnPrivateFixedSampleV3 D) : ℝ :=
  ((D.N : ℝ)⁻¹) * ∑ i : Fin D.N,
    2 * (columnPrivateTransportedMixedV3 D q q i z.1 - columnPrivateTransportedMixedV3 D p q i z.1) *
      columnChildPairScore D i z.1.1 q (columnPrivateEntranceV3 D q z.1) z.2

def columnPrivateDistinctCoefficientV3 (D : Trial) (p q : Level)
    (z : ColumnPrivateFixedSampleV3 D) : ℝ :=
  let x := columnPrivateEntranceV3 D q z.1
  ((D.N : ℝ)⁻¹) * ∑ i : Fin D.N,
    (columnPrivateTransportedActiveV3 D q q z.1 - columnPrivateTransportedActiveV3 D p q z.1) *
      (2 * columnChildScore D i z.1.1 q x z.2.1 * columnChildScore D i z.1.1 q x z.2.2)

def columnPrivateSameCoefficientV3 (D : Trial) (p q : Level)
    (z : ColumnPrivateFixedSampleV3 D) : ℝ :=
  let x := columnPrivateEntranceV3 D q z.1
  ((D.N : ℝ)⁻¹) * ∑ i : Fin D.N,
    (columnPrivateTransportedActiveV3 D q q z.1 - columnPrivateTransportedActiveV3 D p q z.1) *
      ((columnChildScore D i z.1.1 q x z.2.1) ^ 2 + (columnChildScore D i z.1.1 q x z.2.2) ^ 2)

def columnPrivateLogCoefficientV3 (D : Trial) (p q : Level)
    (z : ColumnPrivateFixedSampleV3 D) : ℝ :=
  let x := columnPrivateEntranceV3 D q z.1
  ((D.N : ℝ)⁻¹) * ∑ i : Fin D.N,
    (columnPrivateTransportedActiveV3 D q q z.1 - columnPrivateTransportedActiveV3 D p q z.1) *
      (columnChildLogHessian D i z.1.1 q x z.2.1 + columnChildLogHessian D i z.1.1 q x z.2.2)

def columnPrivateCoefficientPairingV3 (D : Trial) (q : Level)
    (U : ColumnPrivateFixedSampleV3 D → ℝ) : ℝ :=
  ∫ z, columnPrivateClipResidualV3 D q z * columnPrivateCenteredCoefficientV3 D q U z
    ∂columnPrivateFixedLawV3 D q

def ColumnPrivateStrictPairV3 (D : Trial) (p q : Level) : Prop :=
  p ∈ freeSupport D ∩ physicalInterior ∧ q ∈ freeSupport D ∩ physicalInterior ∧ q < p

def ColumnPrivateMixedTransportV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ p q : Level, ColumnPrivateStrictPairV3 D p q →
      columnPrivateMixedAtOriginalV3 D q q - columnPrivateMixedAtOriginalV3 D p q =
        columnPrivateCoefficientPairingV3 D q (columnPrivateMixedCoefficientV3 D p q)

def ColumnPrivateQuadraticTransportV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ p q : Level, ColumnPrivateStrictPairV3 D p q →
      columnPrivateQuadraticAtOriginalV3 D q q - columnPrivateQuadraticAtOriginalV3 D p q =
        columnPrivateCoefficientPairingV3 D q (columnPrivateDistinctCoefficientV3 D p q) +
        columnPrivateCoefficientPairingV3 D q (columnPrivateSameCoefficientV3 D p q) +
        columnPrivateCoefficientPairingV3 D q (columnPrivateLogCoefficientV3 D p q)

def columnPrivateThermalV3 (D : Trial) (q : Level) : ℝ :=
  longitudinal D q + physicalThermalSquare D q

def ColumnPrivateClipMomentV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ q : Level, q ∈ freeSupport D ∩ physicalInterior →
      let μ := columnPrivateFixedLawV3 D q
      let J := columnPrivateClipResidualV3 D q
      Integrable (fun z => (J z) ^ 2) μ ∧
        (∫ z, (J z) ^ 2 ∂μ) ≤ columnPrivateThermalV3 D q

def columnPrivateCoefficientScaleV3 (D : Trial) (q : Level) : ℝ :=
  Real.sqrt (columnPrivateThermalV3 D q) + (Real.sqrt (clockMass D.N D.β D.ρ))⁻¹

def ColumnPrivateCoefficientBoundV3
    (coefficient : (D : Trial) → Level → Level → ColumnPrivateFixedSampleV3 D → ℝ)
    (scale : Trial → Level → ℝ) : Prop :=
  ∀ β C₀ : ℝ, 1 < β → 0 < C₀ →
    ∃ A a : ℝ, 0 < A ∧ 0 ≤ a ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
        D.β = β → N₀ ≤ D.N → SectionFive D K tag → (D.N : ℝ) ^ (-C₀) ≤ D.s →
        ∀ p q : Level, ColumnPrivateStrictPairV3 D p q →
          let μ := columnPrivateFixedLawV3 D q
          let V := columnPrivateCenteredCoefficientV3 D q (coefficient D p q)
          Integrable (fun z => (V z) ^ 2) μ ∧
            Real.sqrt (∫ z, (V z) ^ 2 ∂μ) ≤
              A * logSize D.N ^ a * ((p : ℝ) - (q : ℝ)) * scale D q

def ColumnPrivateMixedBoundV3Statement : Prop :=
  ColumnPrivateCoefficientBoundV3 columnPrivateMixedCoefficientV3 columnPrivateCoefficientScaleV3

def ColumnPrivateDistinctBoundV3Statement : Prop :=
  ColumnPrivateCoefficientBoundV3 columnPrivateDistinctCoefficientV3
    (fun D q => Real.sqrt (columnPrivateThermalV3 D q))

def ColumnPrivateSameBoundV3Statement : Prop :=
  ColumnPrivateCoefficientBoundV3 columnPrivateSameCoefficientV3 columnPrivateCoefficientScaleV3

def ColumnPrivateLogBoundV3Statement : Prop :=
  ColumnPrivateCoefficientBoundV3 columnPrivateLogCoefficientV3 columnPrivateCoefficientScaleV3

end SKUpper
