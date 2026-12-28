module
public import SKUpper.Assemblies.III.PairedProtectedRawCornerV5
public import SKUpper.Assemblies.III.PairedResponseV5

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SKUpper

def PairedProtectedQuadraticEndpointV5Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ A : ℝ, 0 < A ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β →
      sourceTestDomain D K tag → ∀ (p q : Level), orderedOriginals D p q →
      ∀ (source : SourceChoices D) (realized : RealizedSourceChoices D source)
        (packet : protectedAppendsChoice D p q),
        packet.val = Marked.connectedAppendsOfRealized packet.val.base (by decide) source realized →
        |activeQuadratic D .protectedPair p q 1 - protectedQuadraticWith D q packet.val| ≤
          A / (D.N : ℝ)

def PairedProtectedSiteMassV5Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β →
      sourceTestDomain D K tag →
      ∀ (source : SourceChoices D) (realized : RealizedSourceChoices D source)
        (π : Measure (Level × Level)) [IsFiniteMeasure π],
      let selection := protectedReuseSelectionOfRealizedV5 D source realized
      (∀ᵐ z ∂π, IsPrescribed D z.1 ∧ IsPrescribed D z.2 ∧ z.2 < z.1 ∧ |responseWeight D z| ≤ 2) →
      (∀ tied : Bool, AEStronglyMeasurable
        (fun z => responseWeight D z * pairedSitePhaseV5 selection tied z) π) →
      (∀ tied : Bool, Integrable
        (fun z => responseWeight D z * pairedSitePhaseV5 selection tied z) π) ∧
      |pairedSiteIntegralV5 selection π true| + |pairedSiteIntegralV5 selection π false| ≤
        C * π.real univ / (D.N : ℝ)

end SKUpper
