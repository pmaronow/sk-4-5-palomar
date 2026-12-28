module

public import SKUpper.Statements.VI.ReservedClassSevenPartsV2

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical BigOperators
namespace SKUpper

def reservedClassSevenLanePriceV3 {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π i C V a)
    (rawError : Bool) (J : ℕ) (part : OverlapPart) : ℝ :=
  ∑ j, if (cover.pieces rawError J j).key.freshPart = part then (cover.pieces rawError J j).term.price else 0

def reservedClassSevenRadiusPriceV3 (D : Trial) (i : ℕ) (π : Measure (Level × Level))
    (a : ℝ) (rawError : Bool) : ℝ :=
  if rawError then reservedCone D i π a else a / signedMass D

def ReservedClassSevenLanePriceV3 (rawError : Bool) (part : OverlapPart) : Prop :=
  ∀ (β C G V P : ℝ), 1 < β → 0 < C → 0 < G → 0 < V → 0 < P →
    ∃ (A k : ℝ) (J₀ : ℕ), 0 < A ∧ 0 ≤ k ∧
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
        (π : Measure (Level × Level)) (a C₀ : ℝ), D.β = β →
        ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a →
        0 < C₀ → C₀ ≤ C →
        ∀ (cover : ReservedReceiverCoverV2 D π i C₀ V (min a 1)),
          (∀ flag J, ReservedPairedPhaseExhaustionV3 (cover.nativePieces flag J)) →
          ReservedCoverOccurrenceV2 cover C → ReservedCoverUnusedThermalV3 cover →
          ∀ J, J₀ ≤ J → |reservedClassSevenLanePriceV3 cover rawError J part| ≤
            A * logSize D.N ^ k * reservedClassSevenRadiusPriceV3 D i π a rawError +
              A * signedPrecisionError D P

def ReservedClassSevenCenteredPrefixV3Statement : Prop := ReservedClassSevenLanePriceV3 false .prefix
def ReservedClassSevenCenteredThermalV3Statement : Prop := ReservedClassSevenLanePriceV3 false .thermal
def ReservedClassSevenRawPrefixV3Statement : Prop := ReservedClassSevenLanePriceV3 true .prefix
def ReservedClassSevenRawThermalV3Statement : Prop := ReservedClassSevenLanePriceV3 true .thermal

end SKUpper
