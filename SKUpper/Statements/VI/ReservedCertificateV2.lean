module
public import SKUpper.Statements.VI.ReservedCertificatePartsV2

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def ReservedCertificateReverseWholeFamilyV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧ ∃ N₀ : ℕ, ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
      let K' := cast (congrArg Constants hβ.symm) K
      ∀ i E precision X, ReservedTrialTestV2On D K' i E precision X → orderedTest X ≠ 0 →
        ∀ a : ℝ, endpointWidth D.N ≤ a →
          ReservedProjectionCertificateV2 D (orderedTest X) i C V (min a 1)

def ReservedCertificateDepthwiseJointOccurrenceV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧ ∃ N₀ : ℕ, ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
      let K' := cast (congrArg Constants hβ.symm) K
      ∀ i E precision X, ReservedTrialTestV2On D K' i E precision X → orderedTest X ≠ 0 →
        ∃ tag : TrialClass, ReservedExteriorDomainV2 D K' tag i (orderedTest X) C K'.far ∧
        ∀ a : ℝ, endpointWidth D.N ≤ a →
          ReservedRadiusOn D X a ∧
          ReservedProjectionCertificateV2 D (orderedTest X) i C V (min a 1)

def ReservedCertificateV2Statement : Prop :=
  ReservedCertificateStrictAndTiedHistoryV2Statement ∧
  ReservedCertificateUnusedThermalV3Statement ∧
  ReservedCertificateReverseWholeFamilyV2Statement ∧
  ReservedCertificateDepthwiseJointOccurrenceV2Statement

theorem reservedCertificateReverseWholeFamilyV2_of_depthwise
    (h : ReservedCertificateDepthwiseJointOccurrenceV2Statement) :
    ReservedCertificateReverseWholeFamilyV2Statement := by
  intro β K hβ
  obtain ⟨C, V, hC, hV, N₀, depths⟩ := h β K hβ
  refine ⟨C, V, hC, hV, N₀, ?_⟩
  intro D hD hN K' i E precision X test nonzero a ha
  obtain ⟨_, _, priced⟩ := depths D hD hN i E precision X test nonzero
  exact (priced a ha).2

theorem reservedCertificateV2_of_deps :
    ReservedCertificateStrictAndTiedHistoryV2Statement →
    ReservedCertificateUnusedThermalV3Statement →
    ReservedCertificateDepthwiseJointOccurrenceV2Statement → ReservedCertificateV2Statement :=
  fun histories fixed depthwise =>
    ⟨histories, fixed, reservedCertificateReverseWholeFamilyV2_of_depthwise depthwise, depthwise⟩

end SKUpper
