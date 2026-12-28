module
public import SKUpper.Statements.VI.ReservedClassSevenLanePricesV3
public import SKUpper.Assemblies.VI.ReservedClassSevenRawThermalV4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace SKUpper

def reservedRawPrefixRouteFiberV4 {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π i C V a)
    (J : ℕ) (route : ReservedMeetV2) (z : Level × Level) : ℝ :=
  ∑ j, let P := cover.pieces true J j
    if P.route = route ∧ P.key.freshPart = .prefix then
      ∫ w, reservedPairedPieceIntegrandV3 (P.toReservedPairedNativeCoverPieceV3) (z,w)
        ∂Measure.pi (fun _ : Fin P.toReservedPairedNativeCoverPieceV3.key.rankCount => freeRanks D.s)
    else 0

def reservedRawPrefixRoutePriceV4 {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π i C V a)
    (J : ℕ) (route : ReservedMeetV2) : ℝ :=
  ∑ j, let P := cover.pieces true J j
    if P.route = route ∧ P.key.freshPart = .prefix then P.term.price else 0

structure ReservedRawPrefixRankCellOnV4 {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π i C V a)
    (J : ℕ) (route : ReservedMeetV2) (z : Level × Level) where
  anchorPiece : Fin (cover.count true J)
  anchor : (cover.pieces true J anchorPiece).key.Labels
  anchorOccupied : anchor ∈ (cover.pieces true J anchorPiece).term.native.occupied
  anchorExterior : anchor.1 = z
  anchorRoute : (cover.pieces true J anchorPiece).route = route
  anchorPrefix : (cover.pieces true J anchorPiece).key.freshPart = .prefix
  model : ReservedMeasuredTypeV2
  law : ProbabilityMeasure model.carrier
  sample : model.carrier → Sample D
  sampleMeasurable : Measurable sample
  sampleLaw : law.toMeasure.map sample = physicalLaw D
  terminal : model.carrier → ℝ
  terminalMeasurable : Measurable terminal
  terminalMemLp : MemLp terminal 2 law.toMeasure
  terminalSquare : (∫ x, (terminal x)^2 ∂law.toMeasure) ≤
    ∫ x, (x.2.1)^2 ∂(cover.pieces true J anchorPiece).term.native.paying.testLaw anchor
  projection : Option ((Level → {m : MeasurableSpace model.carrier // m ≤ model.measurable}) × Level)
  projectionMode : projection.isSome = true ↔ route = .fixed
  band : ℕ
  weight : ℝ → ℝ
  weightMeasurable : Measurable weight
  bound : ℝ
  boundNonneg : 0 ≤ bound
  weightBound : ∀ w, |weight w| ≤ bound
  native : ∀ w, weight w ≠ 0 →
    ∃ (j : Fin (cover.count true J))
      (key_eq : (cover.pieces true J j).key = (cover.pieces true J anchorPiece).key)
      (y : (cover.pieces true J j).key.Labels),
      let piece := cover.pieces true J j
      let M := piece.term.native.source y
      let used : (cover.pieces true J anchorPiece).key.Labels := key_eq ▸ y
      let slot := (cover.pieces true J anchorPiece).term.native.slot
      y ∈ piece.term.native.occupied ∧ piece.route = route ∧ piece.key.freshPart = .prefix ∧ y.1 = z ∧
      (key_eq ▸ piece.term.native.slot : Fin (cover.pieces true J anchorPiece).key.rankCount) = slot ∧
      piece.bands piece.term.native.slot = band ∧
      used.2 slot = w ∧ (∀ j' : Fin (cover.pieces true J anchorPiece).key.rankCount,
        j' ≠ slot → used.2 j' = anchor.2 j') ∧
      weight w = piece.term.native.paying.coefficient y ∧
      (∫ x, x.2.1 * x.2.2 ∂piece.term.native.paying.testLaw y) =
        match projection with
        | none => ∫ x, terminal x * centeredSelf D (freeQuantile D w) (sample x) ∂law.toMeasure
        | some d =>
          ∫ x, law.toMeasure[terminal | (d.1 (reservedFixedDepartureV2 piece.key true M)).val] x *
            centeredSelf D (freeQuantile D w) (sample x) ∂law.toMeasure

namespace ReservedRawPrefixRankCellOnV4

def projectedTerminal {D : Trial} {π : Measure (Level × Level)} {i J : ℕ} {C V a : ℝ}
    {cover : ReservedReceiverCoverV2 D π i C V a} {route : ReservedMeetV2} {z : Level × Level}
    (cell : ReservedRawPrefixRankCellOnV4 cover J route z) : cell.model.carrier → ℝ :=
  match cell.projection with
    | none => cell.terminal
    | some p => cell.law.toMeasure[cell.terminal | (p.1 p.2).val]

def value {D : Trial} {π : Measure (Level × Level)} {i J : ℕ} {C V a : ℝ}
    {cover : ReservedReceiverCoverV2 D π i C V a} {route : ReservedMeetV2} {z : Level × Level}
    (cell : ReservedRawPrefixRankCellOnV4 cover J route z) : ℝ :=
  ∫ w, cell.weight w *
    (∫ x, cell.projectedTerminal x * centeredSelf D (freeQuantile D w) (cell.sample x) ∂cell.law.toMeasure)
    ∂(freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D cell.band)

end ReservedRawPrefixRankCellOnV4

def ReservedRawPrefixRouteGroupingOnV4 {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π i C V a)
    (J : ℕ) (route : ReservedMeetV2) (B E : ℝ) : Prop :=
  ∃ err : (Level × Level) → ℝ, Integrable err π ∧ (∫ z, err z ∂π) ≤ E ∧
    ∀ᵐ z ∂π, ∃ (Ω : ReservedMeasuredTypeV2) (ν : Measure Ω.carrier)
      (cell : Ω.carrier → ReservedRawPrefixRankCellOnV4 cover J route z),
      Integrable (fun x => (cell x).value) ν ∧ Integrable (fun x => (cell x).bound) ν ∧
      (∫ x, (cell x).bound ∂ν) ≤ B ∧
      |reservedRawPrefixRouteFiberV4 cover J route z - ∫ x, (cell x).value ∂ν| ≤ err z

def ReservedRawPrefixRouteGroupingV4 (route : ReservedMeetV2) : Prop :=
  ∀ (β C G V P : ℝ), 1 < β → 0 < C → 0 < G → 0 < V → 0 < P →
    ∃ (A k : ℝ) (J₀ : ℕ), 0 < A ∧ 0 ≤ k ∧
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
        (π : Measure (Level × Level)) (a C₀ : ℝ), D.β = β →
        ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a → 0 < C₀ → C₀ ≤ C →
        ∀ (cover : ReservedReceiverCoverV2 D π i C₀ V (min a 1)),
          (∀ flag J, ReservedPairedPhaseExhaustionV3 (cover.nativePieces flag J)) →
          ReservedCoverOccurrenceV2 cover C → ReservedCoverUnusedThermalV3 cover →
          ∀ J, J₀ ≤ J → ReservedRawPrefixRouteGroupingOnV4 cover J route
            (A * logSize D.N ^ k) (A * signedPrecisionError D P)

def ReservedRawPrefixFixedGroupingV4Statement : Prop := ReservedRawPrefixRouteGroupingV4 .fixed
def ReservedRawPrefixJointGroupingV4Statement : Prop := ReservedRawPrefixRouteGroupingV4 .fixedJoint

end SKUpper
