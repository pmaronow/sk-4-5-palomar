module
public import SKUpper.Statements.VI.ReservedClassSevenPartsV2

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace SKUpper

def reservedClassSevenOccupiedOriginalV3 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (key : ReservedSourceKeyV2) (y : key.Labels) : ℝ :=
  if y ∈ paired.occupied key then
    match paired.moves key y with
    | some M =>
      key.outside D y.1 M * M.coefficient *
        (if key.originalFirst then
          physicalComponentMoment (D := D) y.1.2 M.reservedSummand .prefix key.freshPart .whole
        else
          physicalComponentMoment (D := D) y.1.2 M.reservedSummand key.freshPart .prefix .whole)
    | none => 0
  else 0

def reservedClassSevenCoverKeysV3 {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π i C V a) :
    Finset ReservedSourceKeyV2 :=
  (Finset.univ.image (fun j => (cover.nativePieces false 1 j).key)) ∪
    (Finset.univ.image (fun j => (cover.nativePieces true 1 j).key))

def reservedClassSevenPairedOriginalPhaseV3 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (tied : Bool) (z : Level × Level) : ℝ :=
  if h : z ∈ exterior then
    (if tied then 1 else -1) * responseWeight D z *
      componentClassValueWith D z.2 (paired.appends tied ⟨z,h⟩) (!tied) 6
  else 0

def ReservedClassSevenOccupiedOriginalExhaustionV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
    (π : Measure (Level × Level)) (a C G V : ℝ),
    ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a →
    ∀ (C₀ : ℝ) (cover : ReservedReceiverCoverV2 D π i C₀ V (min a 1)),
      (∀ rawError depth, ReservedPairedPhaseExhaustionV3 (cover.nativePieces rawError depth)) →
      ∀ᵐ z ∂π, responseWeight D z * signedClassIntegrand D 6 z =
        ∑ key ∈ reservedClassSevenCoverKeysV3 cover,
          ∫ w, reservedClassSevenOccupiedOriginalV3 cover.paired key (z,w)
            ∂Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s)

end SKUpper
