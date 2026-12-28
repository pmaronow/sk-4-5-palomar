module
public import SKUpper.Statements.VI.ReservedCertificateV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

def ReservedPairedPhaseAgreementV3 {D : Trial} (π : Measure (Level × Level)) (a : ℝ)
    (rawError : Bool) {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) : Prop :=
  ∀ᵐ z ∂π,
    reservedReplacementPhaseV2 D a rawError true z + reservedReplacementPhaseV2 D a rawError false z =
      reservedPairedReplacementPhaseV3 paired a rawError true z +
        reservedPairedReplacementPhaseV3 paired a rawError false z

structure ReservedCoverJointOccurrenceV3 {D : Trial} {π : Measure (Level × Level)}
    {payBand : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π payBand C V a)
    (P : ℝ) : Prop where
  base : ∀ rawError K,
    (∑ j, (cover.pieces rawError K j).term.variation) ≤ ENNReal.ofReal P • π
  selected : ∀ rawError K rankBand depth j,
    (∑ l, let piece := cover.pieces rawError K l
      if piece.bands piece.term.native.slot = rankBand then piece.selected depth j else 0) ≤
        ENNReal.ofReal P • π
  parent : ∀ rawError K rankBand depth j,
    (∑ l, let piece := cover.pieces rawError K l
      if piece.bands piece.term.native.slot = rankBand then piece.parent depth j else 0) ≤
        ENNReal.ofReal P • π

def ReservedCertificateCoherentCoverV3Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (B : ℝ), 1 < β → 0 < B →
    ∃ (family : ReservedReceiverCoverFamilyV2 β K B) (P : ℝ), 0 < P ∧
      ∀ (D : Trial) (hβ : D.β = β) (hb : family.threshold ≤ D.N),
        let K' := cast (congrArg Constants hβ.symm) K
        ∀ i E precision X (test : ReservedTrialTestV2On D K' i E precision X)
          (nonzero : orderedTest X ≠ 0) (exterior : ReservedExteriorOn D i X B),
          ∀ (a : ℝ) (ha : endpointWidth D.N ≤ a),
            let cover := family.cover D hβ hb i E precision X test nonzero exterior a ha
            (∀ rawError, ReservedPairedPhaseAgreementV3 (orderedTest X) (min a 1) rawError cover.paired) ∧
            ReservedCoverJointOccurrenceV3 cover P

def ReservedCertificateFinitePhasesV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) i E precision X,
    ReservedTrialTestV2On D K i E precision X →
    ∀ B : ℝ, ReservedExteriorOn D i X B →
    ∀ a : ℝ, endpointWidth D.N ≤ a →
    ∀ (rawError : Bool) (exterior : Set (Level × Level)),
      MeasurableSet exterior → (orderedTest X).restrict exterior = orderedTest X →
      ∀ (paired : ReservedPairedAppendsV3 D exterior) (n : ℕ)
        (pieces : Fin n → ReservedPairedNativeCoverPieceV3 D (orderedTest X) (min a 1) rawError paired),
        ReservedPairedSourcePartitionV3 paired pieces →
        ReservedPairedPhaseAgreementV3 (orderedTest X) (min a 1) rawError paired →
        ReservedPairedPhaseExhaustionV3 pieces

structure ReservedExteriorAnalyticReceiptsV3 (D : Trial) (i : ℕ)
    (π : Measure (Level × Level)) (C : ℝ) : Prop where
  strict : ∀ c ∈ ({3,6} : Finset (Fin 13)),
    Integrable (fun z => responseWeight D z * componentClassValue D z.1 z.2 c) π
  tied : ∀ c ∈ ({3,6} : Finset (Fin 13)),
    Integrable (fun z => responseWeight D z * componentClassValue D z.2 z.2 c) π
  joint : classFourVariation D i π ≤ ENNReal.ofReal C • π

def ReservedCertificateExteriorAnalyticV3Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (B : ℝ), 1 < β → 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
      let K' := cast (congrArg Constants hβ.symm) K
      ∀ i E precision X, ReservedTrialTestV2On D K' i E precision X → orderedTest X ≠ 0 →
        ReservedExteriorOn D i X B → ReservedExteriorAnalyticReceiptsV3 D i (orderedTest X) C

end SKUpper
