module
public import SKUpper.Definitions.Local.VI.ReservedReceivingV2
public import SKUpper.Statements.VI.ReservedNativeCertificateV2
public import SKUpper.Statements.III.ReservedClassFourV2

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

structure ReservedReceiverCoverFamilyV2 (β : ℝ) (K : Constants β) (B : ℝ) where
  localPrice : ℝ
  variation : ℝ
  localPricePositive : 0 < localPrice
  variationPositive : 0 < variation
  threshold : ℕ
  cover : ∀ (D : Trial) (hβ : D.β = β), threshold ≤ D.N →
    let K' := cast (congrArg Constants hβ.symm) K
    ∀ i E precision X, ReservedTrialTestV2On D K' i E precision X → orderedTest X ≠ 0 →
    ReservedExteriorOn D i X B → ∀ a : ℝ, endpointWidth D.N ≤ a →
      ReservedReceiverCoverV2 D (orderedTest X) i localPrice variation (min a 1)

def ReservedCertificateReceiverCoverV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (B : ℝ), 1 < β → 0 < B →
    Nonempty (ReservedReceiverCoverFamilyV2 β K B)

def ReservedCertificatePhaseExhaustionV2Statement {β : ℝ} {K : Constants β} {B : ℝ}
    (family : ReservedReceiverCoverFamilyV2 β K B) : Prop :=
  ∀ (D : Trial) (hβ : D.β = β) (hb : family.threshold ≤ D.N),
    let K' := cast (congrArg Constants hβ.symm) K
    ∀ i E precision X (test : ReservedTrialTestV2On D K' i E precision X)
      (nonzero : orderedTest X ≠ 0) (exterior : ReservedExteriorOn D i X B),
      ∀ (a : ℝ) (ha : endpointWidth D.N ≤ a) (rawError : Bool) (depth : ℕ),
        let cover := family.cover D hβ hb i E precision X test nonzero exterior a ha
        ReservedPairedPhaseExhaustionV3 (cover.nativePieces rawError depth)

def ReservedCertificateCoverOccurrenceV2Statement {β : ℝ} {K : Constants β} {B : ℝ}
    (family : ReservedReceiverCoverFamilyV2 β K B) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (hβ : D.β = β) (hb : family.threshold ≤ D.N), N₀ ≤ D.N →
      let K' := cast (congrArg Constants hβ.symm) K
      ∀ i E precision X (test : ReservedTrialTestV2On D K' i E precision X)
        (nonzero : orderedTest X ≠ 0) (exterior : ReservedExteriorOn D i X B),
        ∀ (a : ℝ) (ha : endpointWidth D.N ≤ a),
          ReservedCoverOccurrenceV2 (family.cover D hβ hb i E precision X test nonzero exterior a ha) C

def ReservedCertificateUnusedThermalV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) i E precision X,
    ReservedTrialTestV2On D K i E precision X →
    ∀ (a : ℝ), endpointWidth D.N ≤ a →
    ∀ (exterior : Set (Level × Level)) (paired : ReservedPairedAppendsV3 D exterior)
      (key : ReservedSourceKeyV2) (P : ReservedPairedNativePieceV3 D (orderedTest X) (min a 1) false paired key),
      key.freshPart = .thermal →
      ∀ (y : P.native.occupied) (retainStemSpin : Bool),
        P.thermalDeparture y retainStemSpin → P.unusedThermalKernel y retainStemSpin

def ReservedCertificateExteriorDomainV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (B : ℝ), 1 < β → 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
      let K' := cast (congrArg Constants hβ.symm) K
      ∀ i E precision X, ReservedTrialTestV2On D K' i E precision X → orderedTest X ≠ 0 →
        ReservedExteriorOn D i X B →
        ∃ tag : TrialClass, ReservedExteriorDomainV2 D K' tag i (orderedTest X) C K'.far

end SKUpper
