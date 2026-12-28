module
public import SKUpper.Definitions.Local.III.Extraction
public import SKUpper.Definitions.Observables

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def diagonalRecoveryTrace (D : Trial) (z : Level × Level) : ℝ :=
  D.ρ / multiplierGap D z.2 * (multiplierGap D z.2 * clippedCovariance D z.2 z.2)

def orderedRecoveryTrace (D : Trial) (z : Level × Level) : ℝ :=
  D.ρ / multiplierGap D z.2 * (multiplierGap D z.1 * clippedCovariance D z.1 z.2)

def recoveryCellCount (X : IndexedTest) : ℕ :=
  (X.overlay.map overlayCount).getD 0

def fullRecoveryMeanBin (D : Trial) (i : ℕ) (J : Set ℝ) : Measure Level :=
  (freeMeasure D).restrict (cdfBand D i ∩ expectedSelfOverlap D ⁻¹' J)

def recoveryMeanTail (D : Trial) (i : ℕ) (J : Set ℝ) (positive : Bool) : ℝ :=
  ∫ q, (∫ z in {z | endpointWidth D.N / 2 <
      (if positive then 1 else -1) * centeredSelf D q z},
      centeredSelf D q z ^ 2 ∂physicalLaw D) ∂fullRecoveryMeanBin D i J

def RecoveryBinsOn (D : Trial) (E : ExtractionInput) (bins : List (Set ℝ)) : Prop :=
  (⋃ J ∈ bins, J) = E.cuts.meanHull ∧
  (∀ J ∈ bins, MeasurableSet J ∧ J.OrdConnected ∧
    ∀ x ∈ J, ∀ y ∈ J, |x-y| ≤ endpointWidth D.N/8) ∧
  ∀ j k : Fin bins.length, j ≠ k → Disjoint (bins[j.val]'j.isLt) (bins[k.val]'k.isLt)

end SKUpper
