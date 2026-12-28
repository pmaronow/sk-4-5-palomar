module
public import SKUpper.Statements.VI.ReservedCertificateV2

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def ReservedGroupsClassSevenOnDomainV2Statement : Prop :=
  ∀ (β C G V P : ℝ), 1 < β → 0 < C → 0 < G → 0 < V → 0 < P →
    ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
        (π : Measure (Level × Level)) (a : ℝ), D.β = β →
        ReservedExteriorDomainV2 D K tag i π C G →
        signedMesh D ≤ a → ReservedProjectionCertificateV2 D π i C V (min a 1) →
        |signedClassIntegral D 6 π| ≤
          A * logSize D.N ^ k * reservedCone D i π a + A * signedPrecisionError D P

def ReservedPriceOnDomainV2Statement : Prop :=
  (∀ D : Trial, signedClassIntegral D 3 0 = 0 ∧ signedClassIntegral D 6 0 = 0 ∧
    ∀ a : ℝ, orderedOverflow D 0 a = 0) ∧
  ∀ (β C G V P : ℝ), 1 < β → 0 < C → 0 < G → 0 < V → 0 < P →
    ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
        (π : Measure (Level × Level)) (a : ℝ), D.β = β →
        ReservedExteriorDomainV2 D K tag i π C G →
        signedMesh D ≤ a → ReservedProjectionCertificateV2 D π i C V (min a 1) →
        |signedClassIntegral D 3 π| + |signedClassIntegral D 6 π| ≤
          A * logSize D.N ^ k * reservedCone D i π a + A * signedPrecisionError D P

end SKUpper
