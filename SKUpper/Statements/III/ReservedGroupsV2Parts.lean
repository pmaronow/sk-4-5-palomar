module
public import SKUpper.Definitions.Local.III.ReservedActualCover
public import SKUpper.Statements.III.ReservedClassFourV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SKUpper

def ReservedGroupsClassSevenWholeSlotV2Statement : Prop :=
  ∀ (β C G V P : ℝ), 1 < β → 0 < C → 0 < G → 0 < V → 0 < P →
  ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
      (π : Measure (Level × Level)) (a : ℝ), D.β = β →
      ReservedExteriorDomainV2 D K tag i π C G →
      signedMesh D ≤ a → ReservedActualMeetCertificate D π i C V (min a 1) →
      |reservedReplacementIntegral D π (min a 1) false| ≤
        A * logSize D.N ^ k * (a/signedMass D) + A * signedPrecisionError D P

def ReservedGroupsClassSevenRawOverflowV2Statement : Prop :=
  ∀ (β C G V P : ℝ), 1 < β → 0 < C → 0 < G → 0 < V → 0 < P →
  ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
      (π : Measure (Level × Level)) (a : ℝ), D.β = β →
      ReservedExteriorDomainV2 D K tag i π C G →
      signedMesh D ≤ a → ReservedActualMeetCertificate D π i C V (min a 1) →
      signedClassIntegral D 6 π =
        reservedReplacementIntegral D π (min a 1) false +
        reservedReplacementIntegral D π (min a 1) true ∧
      |reservedReplacementIntegral D π (min a 1) true| ≤
        A * logSize D.N ^ k * reservedCone D i π a + A * signedPrecisionError D P

end SKUpper
