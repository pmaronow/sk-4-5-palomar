module
public import ShortThermalMatrixReadout

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat

namespace SKSharp.Thermal
noncomputable section

theorem star_sharedLeaf_weightedPath (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (U : Fin 5 → Option Level) (hU : ∀ k, ∀ u ∈ U k, q ≤ u) (a b : Fin 5) (hab : a ≠ b)
    (H : Sample D → ℝ) (hH : Measurable H) :
    (∫ z, H (standardSKMarkedCompression z) *
        (∫ σ, forkOverlapTest a b (expectedSelfOverlap D q) σ ∂starKernel D ht q U (trialState D ht q z))
        ∂trialNativeLaw D ht) =
      ∫ z, H z * starPhysicalResponse D q U a b z ∂physicalLaw D := by
  have hm : AEStronglyMeasurable (fun z => H z * starPhysicalResponse D q U a b z)
      ((trialNativeLaw D ht).map standardSKMarkedCompression) := by
    rw [trialNativeLaw_compression D ht]
    exact hH.aestronglyMeasurable.mul (starPhysicalResponse_aestronglyMeasurable D hN ht q U hU a b)
  calc
    _ = ∫ z, H (standardSKMarkedCompression z) * starPhysicalResponse D q U a b (standardSKMarkedCompression z)
        ∂trialNativeLaw D ht := by
      apply integral_congr_ae
      filter_upwards [forkNative_overlapResponse_ae D hN ht q U hU a b hab] with z hz
      exact congrArg (H (standardSKMarkedCompression z) * ·) hz
    _ = _ := by
      rw [← integral_map measurable_standardSKMarkedCompression.aemeasurable hm, trialNativeLaw_compression D ht]

theorem star_sharedLeaf_weightedState (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (U : Fin 5 → Option Level) (hU : ∀ k, ∀ u ∈ U k, q ≤ u) (a b : Fin 5) (hab : a ≠ b)
    (H : VectorState D.N → ℝ) (hH : Measurable H) :
    (∫ z, H (completedState D.β (oldTime D) z) *
        (∫ σ, forkOverlapTest a b (expectedSelfOverlap D q) σ ∂starKernel D ht q U z)
        ∂(anisotropicObservationTransition (trialCompleted D ht) D.profile.val 0 q ∘ₘ
          anisotropicObservationInitialLaw (trialCompleted D ht) D.profile.val D.s)) =
      ∫ z, H (vectorTrialObservation D q z.1) * starPhysicalResponse D q U a b z ∂physicalLaw D := by
  let G := fun z : Sample D => H (vectorTrialObservation D q z.1)
  have hG : Measurable G := hH.comp ((vectorTrialObservation_measurable D q).comp measurable_fst)
  have hF : Measurable (forkOverlapTest (n := D.N) a b (expectedSelfOverlap D q)) := measurable_of_finite _
  have hM : Measurable (fun z => H (completedState D.β (oldTime D) z) *
      (∫ σ, forkOverlapTest a b (expectedSelfOverlap D q) σ ∂starKernel D ht q U z)) :=
    (hH.comp (completedState_measurable D.β (oldTime D))).mul
      (hF.stronglyMeasurable.integral_kernel (κ := starKernel D ht q U)).measurable
  rw [← anisotropicNativeObservation_law, ← trialState_map D ht q,
    integral_map (trialState_measurable D ht q).aemeasurable hM.aestronglyMeasurable]
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans
    (star_sharedLeaf_weightedPath D hN ht q U hU a b hab G hG)
  rw [trialCompletedState_path]
  rfl

end
end SKSharp.Thermal
