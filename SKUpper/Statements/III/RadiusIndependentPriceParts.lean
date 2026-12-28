module
public import SKUpper.Statements.III.ClassifySignedTermsV2
public import SKUpper.Statements.III.TwoForkRemainder
public import SKUpper.Definitions.Local.III.Recovery

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

def NonreservedPricingDomain (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (i : ℕ) (E : ExtractionInput) (Kext Δ Cw Cg : ℝ) : Prop :=
  NonreservedActualBandDomain D K tag i E Kext Δ Cw Cg ∧
  bandScale D.N D.ρ ≤ Cg * signedBand D i

def nonreservedClasses : Finset (Fin 13) := Finset.univ.erase 3 |>.erase 6

def orderedHigher (D : Trial) (p q : Level) := signedHigherRemainder D .protectedPair p q

def orderedSiteError (D : Trial) (p q : Level) : ℝ :=
  multiplierGap D p * clippedCovariance D p q -
    columnResponse D p q - orderedQuadratic D p q - orderedHigher D p q

def orderedEvaluation (diagonal : Bool) (F : Level → Level → ℝ) (z : Level × Level) :=
  F (if diagonal then z.2 else z.1) z.2

def signedColumnDifference (D : Trial) (π : Measure (Level × Level)) : ℝ :=
  pairedExterior D π (orderedEvaluation false (columnResponse D)) (orderedEvaluation true (columnResponse D))

def signedHigherIntegral (D : Trial) (π : Measure (Level × Level)) (diagonal : Bool) : ℝ :=
  weightedResponseIntegral D π (orderedEvaluation diagonal (orderedHigher D))

def signedSiteIntegral (D : Trial) (π : Measure (Level × Level)) (diagonal : Bool) : ℝ :=
  weightedResponseIntegral D π (orderedEvaluation diagonal (orderedSiteError D))

def signedNonreservedSum (D : Trial) (π : Measure (Level × Level)) : ℝ :=
  signedColumnDifference D π + (signedHigherIntegral D π true - signedHigherIntegral D π false) +
    (signedSiteIntegral D π true - signedSiteIntegral D π false) +
    ∑ c ∈ nonreservedClasses, signedClassIntegral D c π

def nonreservedCoreAbsoluteSum (D : Trial) (π : Measure (Level × Level)) : ℝ :=
  |signedColumnDifference D π| + |signedHigherIntegral D π true| + |signedHigherIntegral D π false| +
    ∑ c ∈ nonreservedClasses, |signedClassIntegral D c π|

def nonreservedSiteAbsoluteSum (D : Trial) (π : Measure (Level × Level)) : ℝ :=
  |signedSiteIntegral D π true| + |signedSiteIntegral D π false|

def nonreservedAbsoluteSum (D : Trial) (π : Measure (Level × Level)) : ℝ :=
  nonreservedCoreAbsoluteSum D π + nonreservedSiteAbsoluteSum D π

def irregularMiddlePrice (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) : ℝ :=
  match tag with
  | .middle => if regularMiddle D K (signedBand D i) then 0 else signedBand D i + uninflatedWidth D
  | _ => 0

def regularSignedBand (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) : Prop :=
  match tag with
  | .middle => regularMiddle D K (signedBand D i)
  | _ => True

def NonreservedResponseOn (D : Trial) (X : IndexedTest) : Prop :=
  let π := orderedTest X
  recoveryTerm D X = signedNonreservedSum D π + signedClassIntegral D 3 π + signedClassIntegral D 6 π ∧
  |signedNonreservedSum D π| ≤ nonreservedAbsoluteSum D π

def NonreservedBandPrice (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
    (E : ExtractionInput) (Kext P A k S : ℝ) : Prop :=
  let X := extractIndexed D E Kext
  let π := orderedTest X
  let main := A * logSize D.N ^ k * ((signedBottom D + irregularMiddlePrice D K tag i)/signedMass D)
  let site := S * π.real univ/(D.N:ℝ)
  let error := A * (D.N:ℝ)^(-P)
  NonreservedResponseOn D X ∧
  nonreservedAbsoluteSum D π ≤ main + site + error ∧
  nonreservedCoreAbsoluteSum D π ≤ main + error ∧
  nonreservedSiteAbsoluteSum D π ≤ site

def BandFamilyAt (D : Trial) (K : Constants D.β) (tag : TrialClass) (J : Finset ℕ)
    (E : ℕ → ExtractionInput) (Kext Δ Cw Cg : ℝ) : Prop :=
  (∀ i ∈ J, NonreservedPricingDomain D K tag i (E i) Kext Δ Cw Cg) ∧
  (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (cdfBand D i) (cdfBand D j))

def RadiusIndependentPriceRegularRadiusPriceStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ S : ℝ, 0 < S ∧
  ∀ (Cw Cg P : ℝ), 0 < Cw → 0 < Cg → 0 < P →
  ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    (∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedPricingDomain D K tag i E Kext Δ Cw Cg →
      regularSignedBand D K tag i → NonreservedBandPrice D K tag i E Kext P A k S) ∧
    (∀ (D : Trial) (K : Constants D.β) (J : Finset ℕ) (E : ℕ → ExtractionInput)
      (Kext Δ : ℝ), D.β = β → BandFamilyAt D K .hard J E Kext Δ Cw Cg →
      (∑ i ∈ J, nonreservedAbsoluteSum D (orderedTest (extractIndexed D (E i) Kext))) ≤
        A * logSize D.N ^ k * (signedBottom D/signedMass D) + S/(D.N:ℝ))

def RadiusIndependentPriceIrregularRadiusPriceStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ S : ℝ, 0 < S ∧
  ∀ (Cw Cg P : ℝ), 0 < Cw → 0 < Cg → 0 < P →
  ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    (∀ (D : Trial) (K : Constants D.β) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedPricingDomain D K .middle i E Kext Δ Cw Cg →
      ¬ regularSignedBand D K .middle i →
      NonreservedBandPrice D K .middle i E Kext P A k S) ∧
    (∀ (D : Trial) (K : Constants D.β) (J : Finset ℕ) (E : ℕ → ExtractionInput)
      (Kext Δ : ℝ), D.β = β → BandFamilyAt D K .middle J E Kext Δ Cw Cg →
      (∑ i ∈ J, nonreservedAbsoluteSum D (orderedTest (extractIndexed D (E i) Kext))) ≤
        A * logSize D.N ^ k * (signedBottom D * (1 + Real.sqrt (defectRatio D))/signedMass D) +
        S/(D.N:ℝ))

end SKUpper
