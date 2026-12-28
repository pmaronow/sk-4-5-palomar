module
public import SKUpper.Definitions.Local.III.ActiveRow

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace SKUpper

def activeOriginalDomain (D : Trial) (tag : MarkedTest) (p q : Level) : Prop :=
  match tag with
  | .oneOriginal => prescribedOriginal D p
  | .protectedPair => orderedOriginals D p q

def ActiveRowCornersPureTaylorCornerStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
  ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
    let J := activePureRow D tag p q
    let L := activeMixedRow D tag p q
    let I := Icc (0 : ℝ) 1
    let j := fun n => iteratedDerivWithin n J I
    let l := fun n => iteratedDerivWithin n L I
    ContDiffOn ℝ 4 J I ∧ ContDiffOn ℝ 3 L I ∧ L 0 = j 1 0 ∧
    J 1 - J 0 - L 1 = j 2 0 / 2 - l 1 0 + (j 3 0 / 6 - l 2 0 / 2) +
      fourthTaylorTerms (j 4) (l 3)

def ActiveRowCornersMixedSummedCornerStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
  ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
    let H := activeRowValue D tag p q
    let J := activePureRow D tag p q
    let L := activeMixedRow D tag p q
    let I := Icc (0 : ℝ) 1
    let secondOrder := derivWithin (fun x => derivWithin (H x) I 0) I 0
    (∀ x ∈ I, L x = activeSplitCorner D tag p q [0] x false) ∧
    derivWithin L I 0 = secondOrder ∧
    activeRowPrefactor D tag * (iteratedDerivWithin 2 J I 0 / 2 -
      (derivWithin L I 0 + secondOrder) / 2) = activeQuadratic D tag p q 0 ∧
    activeRowPrefactor D tag * (iteratedDerivWithin 3 J I 0 / 6 - iteratedDerivWithin 2 L I 0 / 2) -
      derivWithin (activeQuadratic D tag p q) I 0 = activeCubic D tag p q 0 false

def firstSiteColumn (D : Trial) (p q : Level) : ℝ :=
  columnResponse D p q + responseFactor D * imageMultiplier D (varianceMap D p) * clippedCovariance D p q

def ActiveRowCornersFullSiteTransferStatement : Prop :=
  ∀ (β : ℝ), 1 < β → ∃ C : ℝ, 0 < C ∧
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
    (freeMeasure D) {(1 : Level)} = 0 ∧
    (∀ p, prescribedOriginal D p →
      activePureRow D .oneOriginal p p 0 = imageGamma D (varianceMap D p) ∧
      activePureRow D .oneOriginal p p 1 = expectedSelfOverlap D p ∧
      activeMixedRow D .oneOriginal p p 1 = 0) ∧
    ∀ p q, orderedOriginals D p q →
      activePureRow D .protectedPair p q 0 = 0 ∧
      |activePureRow D .protectedPair p q 1 - clippedCovariance D p q| ≤ C/(D.N : ℝ) ∧
      |activeRowPrefactor D .protectedPair * activeMixedRow D .protectedPair p q 1 - firstSiteColumn D p q|
        ≤ C/(D.N : ℝ)

def SingleForkExpansionStatement : Prop :=
  ∀ (β : ℝ), 1 < β → ∃ C : ℝ, 0 < C ∧
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
  ∀ p, prescribedOriginal D p →
    activeMixedRow D .oneOriginal p p 1 = 0 ∧
    ∃ site : ℝ, |site| ≤ C/(D.N : ℝ) ∧
      expectedSelfOverlap D p - imageGamma D (varianceMap D p) =
        quadraticCorner D .oneOriginal p p + signedHigherRemainder D .oneOriginal p p + site

def OrderedForkExpansionStatement : Prop :=
  ∀ (β : ℝ), 1 < β → ∃ C : ℝ, 0 < C ∧
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
  ∀ p q, orderedOriginals D p q →
    ∃ site : ℝ, |site| ≤ C/(D.N : ℝ) ∧
      multiplierGap D p * clippedCovariance D p q = columnResponse D p q +
        quadraticCorner D .protectedPair p q + signedHigherRemainder D .protectedPair p q + site

def ActiveRowCornersRestoreCoefficientsStatement : Prop :=
  (∀ (β : ℝ), 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
      let I := Icc (0 : ℝ) 1
      let Q := activeQuadratic D tag p q
      let W := fun x => activeCubic D tag p q x false
      let J := activePureRow D tag p q
      let L := activeMixedRow D tag p q
      ContDiffOn ℝ 2 Q I ∧ ContDiffOn ℝ 1 W I ∧
      HasDerivWithinAt Q (quadraticRestorationSlope D tag p q 0 false) I 0 ∧
      Q 0 = Q 1 + quadraticRestoration (derivWithin Q I 0) (iteratedDerivWithin 2 Q I) ∧
      W 0 = W 1 + cubicRestoration (derivWithin W I) ∧
      |Q 1 - quadraticCorner D tag p q| + |W 1 - activeCubic D tag p q 1 true| ≤ C/(D.N : ℝ) ∧
      activeRowPrefactor D tag * (J 1 - J 0 - L 1) = Q 1 + W 1 +
        pureFourthTaylorPrice D tag p q + restoredFourthTaylorPrice D tag p q) ∧
  SingleForkExpansionStatement ∧ OrderedForkExpansionStatement

end SKUpper
