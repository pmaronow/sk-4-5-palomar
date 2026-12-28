module
public import SKUpper.Assemblies.III.PairedSignedPartition
public import SKUpper.Statements.III.NonreservedWidthAdmissionV4
public import SKUpper.Statements.II.IntegratedCube

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Classical

namespace SKUpper

def fusionUnitAddressMeasure {k v : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    Measure (AddressChoice v) :=
  ∑ i : Fin (v + 1),
    ((if 2 ≤ outgoingCount T i then Measure.dirac (.inl i) else 0) +
      ((freeRanks D.s).restrict {w | legalAddress T (i, freeQuantile D w)}).map
        (fun w => .inr (i, w)))

def fusionUnitMoveIntegral {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) : ℝ :=
  let ω := fusionUnitAddressMeasure D H.skeleton
  (∑ i : Fin k, ∑ j : Fin k, if h : i ≠ j then F (.oldPair i j h) else 0) +
    (∑ i : Fin k, ∫ a, F (.oldFresh i a) ∂ω) +
    (∫ a, ∫ b, F (.separate a b) ∂ω ∂ω) +
    (∫ a, F (.same a) ∂ω) +
    (∫ a, ∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
      F (.branch a w) ∂freeRanks D.s ∂ω)

def fusionRawTripleNorm (D : Trial) (q : Level) (A : ConnectedAppends D 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let X := A.summand u v
  ∫ z, |protectedValue q X z.2.1 *
    physicalRawPair D X.history.original X.first z.2.1 *
    physicalRawPair D X.history.original X.second z.2.1|
    ∂physicalSummandLaw D X 2 3

def pairedFusionCubePayoffV5 {D : Trial} {p q : Level}
    (choice : ProtectedReuseChoiceV2 D p q) :
    ProtectedReuseChoiceV2.AppendPayoff choice.tied.val :=
  let A := choice.tied.val
  fun u v =>
    let X := A.summand u v
    if OffStripMove (p := p) (q := q) D A.base u ∧
        OffStripMove (p := p) (q := q) D (u.apply A.first).after v ∧
        repeatedCreation (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) then
      fusionRawTripleNorm D q A u v
    else 0

def pairedFusionCubeEnvelopeWithV5 {D : Trial} {p q : Level}
    (choice : ProtectedReuseChoiceV2 D p q) : ℝ :=
  let A := choice.tied.val
  sourcePrefactor D true * fusionUnitMoveIntegral (D := D) A.base (fun u =>
    fusionUnitMoveIntegral (D := D) (u.apply A.first).after (pairedFusionCubePayoffV5 choice u))

def pairedFusionCubeEnvelopeV5 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (x : Level × Level) : ℝ :=
  protectedReuseOnV2 selection pairedFusionCubeEnvelopeWithV5 x.1 x.2

def FusionUnitMoveIntegrable {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) : Prop :=
  let ω := fusionUnitAddressMeasure D H.skeleton
  (∀ i, Integrable (F ∘ WithinMove.oldFresh i) ω) ∧
  Integrable (fun z : AddressChoice H.vertices × AddressChoice H.vertices =>
    F (.separate z.1 z.2)) (ω.prod ω) ∧
  Integrable (F ∘ WithinMove.same) ω ∧
  Integrable (fun z : AddressChoice H.vertices × ℝ =>
    if (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 then F (.branch z.1 z.2) else 0)
    (ω.prod (freeRanks D.s))

def PairedFusionSectionsV5 {D : Trial} {p q : Level}
    (choice : ProtectedReuseChoiceV2 D p q) : Prop :=
  let A := choice.strict.val
  let B := choice.tied.val
  let F := pairedFusionCubePayoffV5 choice
  ProtectedReuseChoiceV2.AppendIntegrable A (ProtectedReuseChoiceV2.reusePieces D p q A true 2) ∧
  ProtectedReuseChoiceV2.AppendIntegrable B (ProtectedReuseChoiceV2.reusePieces D p q B false 2) ∧
  (∀ u, FusionUnitMoveIntegrable (D := D) (u.apply B.first).after (F u)) ∧
  FusionUnitMoveIntegrable (D := D) B.base (fun u =>
    fusionUnitMoveIntegral (D := D) (u.apply B.first).after (F u))

def PairedFusionExteriorOnV5 (D : Trial) (π : Measure (Level × Level))
    (selection : ProtectedReuseSelectionV2 D) : Prop :=
  AEStronglyMeasurable (fun x => responseWeight D x *
    pairedFusionReuseDifferenceV2 selection x.1 x.2) π ∧
  AEStronglyMeasurable (pairedFusionCubeEnvelopeV5 selection) π ∧
  ∀ᵐ x ∂π, ∀ (h : 0 < x.2 ∧ x.2 < x.1 ∧ x.1 < 1),
    PairedFusionSectionsV5 (selection x.1 x.2 h.1 h.2.1 h.2.2)

def FusionSummandMeetMatchV5 {H J : HistoryTree 4} (p q : Level)
    (X : ConnectedSummand H) (Y : ConnectedSummand J) : Prop :=
  ∃ e : Fin X.arity ≃ Fin Y.arity,
    (∀ i, e (X.original i) = Y.original i) ∧
    (e X.first.1, e X.first.2) = Y.first ∧ (e X.second.1, e X.second.2) = Y.second ∧
    ∀ i j, retimeExterior p q (pairMeet X.history.original (i, j)) =
      pairMeet Y.history.original (e i, e j)

def PairedFusionScalarBlockMotionV5Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β → SectionFive D K tag →
    ∀ (p q : Level), 0 < q → q < p → p < 1 → (p : ℝ) - (q : ℝ) ≤ signedMesh D →
    ∀ (choice : ProtectedReuseChoiceV2 D p q)
      (u : choice.strict.val.FirstChoice) (v : choice.strict.val.SecondChoice u)
      (u' : choice.tied.val.FirstChoice) (v' : choice.tied.val.SecondChoice u'),
      let X := choice.strict.val.summand u v
      let Y := choice.tied.val.summand u' v'
      FusionSummandMeetMatchV5 p q X Y → ∀ B : Finset (Fin 3),
        |scalarPairMoment D X 0 1 B| ≤ 1 ∧ |scalarPairMoment D Y 0 1 B| ≤ 1 ∧
        |scalarPairMoment D X 0 1 B - scalarPairMoment D Y 0 1 B| ≤ C * signedMesh D

def PairedFusionWeightDominationV5Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      ∀ (selection : ProtectedReuseSelectionV2 D),
      let π := orderedTest (extractIndexedV2 D E Kext)
      PairedFusionExteriorOnV5 D π selection →
      ∀ᵐ x ∂π, |pairedFusionReuseDifferenceV2 selection x.1 x.2| ≤
        (C * signedMesh D) * pairedFusionCubeEnvelopeV5 selection x

def PairedFusionTripleCubeV5Statement : Prop :=
  NonreservedWidthAdmissionV4Statement →
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      MomentTrial D → ∀ (selection : ProtectedReuseSelectionV2 D),
      let π := orderedTest (extractIndexedV2 D E Kext)
      PairedFusionExteriorOnV5 D π selection →
      Integrable (pairedFusionCubeEnvelopeV5 selection) π ∧
      (∫ x, pairedFusionCubeEnvelopeV5 selection x ∂π) ≤
        C * logSize D.N ^ C * ((1 + Δ / signedBand D i) / signedMass D)

def ClassifySignedTermsFusionWeightDiscrepancyV5Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      ∀ (selection : ProtectedReuseSelectionV2 D),
      let π := orderedTest (extractIndexedV2 D E Kext)
      PairedFusionExteriorOnV5 D π selection →
      Integrable (fun x => responseWeight D x * pairedFusionReuseDifferenceV2 selection x.1 x.2) π ∧
      |weightedResponseIntegral D π (fun x => pairedFusionReuseDifferenceV2 selection x.1 x.2)| ≤
        C * logSize D.N ^ C * (signedMesh D * (1 + Δ / signedBand D i) / signedMass D)

end SKUpper
