module
public import UActualTaggedScalarRead
public import UActualNearMean
public import UNativeNearStationarity
public import SKUpper.Route.TaggedSingleNativeClosed
public import SKUpper.Route.TaggedMixedChildEvaluation
public import SKUpper.Route.TaggedTrialInputs
public import SKUpper.W.K_III_6_tagged_masked_sections_V3_7ce1b60fd66f.Main
public import SKUpper.W.K_route_tagged_first_active_unique_cut_V1_d964bc93cfd5.Main
public import SKUpper.W.K_route_tagged_two_occupied_native_factor_V1_c9d4c7b22226.Main
public import SKUpper.W.K_III_6_6_9b5ee8edbd3c.Main

@[expose] public section

open Set MeasureTheory SKUpper

namespace SKSharp
noncomputable section

theorem nativeActualTaggedScalar {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (htag : tag ≠ .ordinary) (hD : SectionFive D K tag) : ActualTaggedScalarOn D := by
  have hClock := Marked.trialVarianceTransportV4
  have hRows := Marked.rowKernel (markedPositiveEdge_of_retainedPotentials
    Marked.retainedDyadicPotentialLocalUniform Marked.rowPotentialJointContinuity)
  have hOld := Marked.oldObservationLawV3
  have hHardMiddle := Route.taggedTrialInputs_native
  have hDegrees := Marked.fieldClusterDegree Marked.clusterInternalCount Marked.clusterExitCount
  have hCancel := taggedCumulantSumsOutsidePartnerCancellation_of_deps addressMass hDegrees
  have hMass := W.K_III_6_tagged_mass_82bb0271d9d3.main addressMass Marked.sourceRealizationV2
    hCancel hHardMiddle.1 hHardMiddle.2
  have hSingle := W.K_III_6_tagged_singleton_moments_V3_b15f1a1586be.main hOld hRows hClock
  have hMixed := Route.taggedMixedMomentsV3_of_cut_scores hHardMiddle.1 hHardMiddle.2
    W.K_route_tagged_first_active_unique_cut_V1_d964bc93cfd5.main
    W.K_route_tagged_two_occupied_native_factor_V1_c9d4c7b22226.main
  have hSections := W.K_III_6_tagged_masked_sections_V3_7ce1b60fd66f.main hRows hOld
    Marked.matchLabelledAncestorLevelsV3
  have hDisc := TaggedDisconnectedV3.taggedDisconnectedV3_of_local_moments hMass hOld hSingle hMixed hSections
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact hClock D K .hard hD
    | middle => exact hClock D K .middle hD
  intro p hp A
  have hp' : p ∈ freeSupport D ∩ physicalInterior := ⟨hp.2,hp.1⟩
  exact ((hDisc D K tag htag hD p hp').1 A).trans
    ((Route.singleForkGrouping_native D K tag htag hD p hp' A).trans
      ((actualTaggedChildTrace_eq Route.taggedChildScalarFlow hD.2.1 clock mass p).trans
        (actualTaggedCurvatureIntegral_eq clock mass hp.1).symm))

theorem closedNativeNearStationarity {β : ℝ} (hβ : 1 < β) (K : Constants β) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (hDB : D.β = β), N₀ ≤ D.N →
        SectionFive D (hDB.symm ▸ K) .middle →
        ∃ P : Level → ℝ, Measurable P ∧
          (∀ w : Level, ENNReal.ofReal |P w| + eVariationOn P univ ≤
            ENNReal.ofReal (C*logSize D.N^k*paddedDefect D)) ∧
          ∀ (i : ℕ) (J : Set Level) (b : ℝ), MeasurableSet J → 0 ≤ b →
            J ⊆ hardNear D i K.far ∩ physicalInterior →
            (∀ᵐ q ∂(freeMeasure D).restrict J, |rightCurvature D (varianceMap D q)| ≤ b) →
            let η := (freeMeasure D).restrict J
            let d := fun q => scalarDisplacement D (varianceMap D q)-P (varianceMap D q)
            let v := bandValue D.s i
            let M := clockMass D.N D.β D.ρ
            let Δ := comparisonWidth D .middle 1 1
            Integrable d η ∧
              (∫ q, |d q| ∂η) ≤ C*logSize D.N^k*
                ((1+Δ/v)/M + b*integratedVariance D η +
                  D.ρ*(∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η)) :=
  nativeNearStationarity_price hβ K
    (fun _ _ h => nativeActualTaggedScalar (by intro h'; cases h') h)

theorem closedNativeNearStationarityOn {β : ℝ} (hβ : 1 < β) (K : Constants β)
    (tag : TrialClass) (hTag : tag ≠ .ordinary) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (hDB : D.β = β), N₀ ≤ D.N →
        SectionFive D (hDB.symm ▸ K) tag →
        ∃ P : Level → ℝ, Measurable P ∧
          (∀ w : Level, ENNReal.ofReal |P w| + eVariationOn P univ ≤
            ENNReal.ofReal (C*logSize D.N^k*paddedDefect D)) ∧
          ∀ (i : ℕ) (J : Set Level) (b : ℝ), MeasurableSet J → 0 ≤ b →
            J ⊆ hardNear D i K.far ∩ physicalInterior →
            (∀ᵐ q ∂(freeMeasure D).restrict J, |rightCurvature D (varianceMap D q)| ≤ b) →
            let η := (freeMeasure D).restrict J
            let d := fun q => scalarDisplacement D (varianceMap D q)-P (varianceMap D q)
            let v := bandValue D.s i
            let M := clockMass D.N D.β D.ρ
            let Δ := comparisonWidth D tag 1 1
            Integrable d η ∧
              (∫ q, |d q| ∂η) ≤ C*logSize D.N^k*
                ((1+Δ/v)/M + b*integratedVariance D η +
                  D.ρ*(∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η)) :=
  nativeNearStationarity_priceOn hβ K tag hTag (fun _ _ h => nativeActualTaggedScalar hTag h)

end
end SKSharp
