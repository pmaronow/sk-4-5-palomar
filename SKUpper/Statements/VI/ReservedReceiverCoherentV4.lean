module
public import SKUpper.Statements.VI.ReservedCertificateInputsV3

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

def reservedParentIsContrastV4 (rawError : Bool) (route : ReservedMeetV2) : Prop :=
  match route with
  | .onStem | .forward | .reverse => True
  | .fixedJoint => rawError = false
  | .fixed | .unusedThermal | .jointThermal | .tiny => False

def ReservedNativeParentGroupingV4 {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π i C V a) (H : ℝ) : Prop :=
  ∀ rawError K rankBand depth j (key : ReservedSourceKeyV2),
    (∑ l, let piece := cover.pieces rawError K l
      if piece.key = key ∧ piece.bands piece.term.native.slot = rankBand ∧
        reservedParentIsContrastV4 rawError piece.route then piece.parent depth j else 0) ≤
      ENNReal.ofReal H • π

structure ReservedCoordinatedReceiverV4 (D : Trial) (π : Measure (Level × Level))
    (i : ℕ) (C V a : ℝ) where
  cover : ReservedReceiverCoverV2 D π i C V a
  exteriorWeight : ∀ z ∈ cover.exterior, |responseWeight D z| ≤ 2

structure ReservedCoordinatedReceiverFamilyV4 (β : ℝ) (K : Constants β) (B : ℝ) where
  localPrice : ℝ
  variation : ℝ
  localPricePositive : 0 < localPrice
  variationPositive : 0 < variation
  threshold : ℕ
  receiver : ∀ (D : Trial) (hβ : D.β = β), threshold ≤ D.N →
    let K' := cast (congrArg Constants hβ.symm) K
    ∀ i E precision X, ReservedTrialTestV2On D K' i E precision X → orderedTest X ≠ 0 →
      ReservedExteriorOn D i X B → ∀ a : ℝ, endpointWidth D.N ≤ a → MomentTrial D →
        ReservedCoordinatedReceiverV4 D (orderedTest X) i localPrice variation (min a 1)

def ReservedCertificateCoordinatedReceiversV4Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (B : ℝ), 1 < β → 0 < B →
    ∃ (family : ReservedCoordinatedReceiverFamilyV4 β K B) (H : ℝ), 0 < H ∧
      ∀ (D : Trial) (hβ : D.β = β) (hb : family.threshold ≤ D.N),
        let K' := cast (congrArg Constants hβ.symm) K
        ∀ i E precision X (test : ReservedTrialTestV2On D K' i E precision X)
          (nonzero : orderedTest X ≠ 0) (saved : ReservedExteriorOn D i X B)
          (a : ℝ) (ha : endpointWidth D.N ≤ a) (moment : MomentTrial D),
            ReservedNativeParentGroupingV4
              (family.receiver D hβ hb i E precision X test nonzero saved a ha moment).cover H

def ReservedReplacementReferenceDifferenceV4Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) i E precision X,
    ReservedTrialTestV2On D K i E precision X → orderedTest X ≠ 0 →
    ∀ B : ℝ, ReservedExteriorOn D i X B →
      ∀ (a : ℝ), endpointWidth D.N ≤ a → ∀ C V : ℝ,
        ∀ receiver : ReservedCoordinatedReceiverV4 D (orderedTest X) i C V (min a 1),
          ∀ (rawError : Bool) (z : receiver.cover.exterior),
            withProtectedAppends D z.val.2 z.val.2
              (fun A => reservedReplacementWith D z.val.2 (min a 1) A rawError) -
            withProtectedAppends D z.val.1 z.val.2
              (fun A => reservedReplacementWith D z.val.2 (min a 1) A rawError) =
            reservedReplacementWith D z.val.2 (min a 1) (receiver.cover.paired.appends true z) rawError -
            reservedReplacementWith D z.val.2 (min a 1) (receiver.cover.paired.appends false z) rawError

end SKUpper
