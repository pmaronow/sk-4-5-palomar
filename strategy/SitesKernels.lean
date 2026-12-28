module
public import SitesFlow

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

def step (n : ℕ) (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q p : Level) : Kernel (VectorState n) (VectorState n) :=
  independentNoiseKernel (vectorWienerMeasure n) (vectorObserveAdvance μ β t ht q p)

lemma step_map (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) {q p : Level} (h : q ≤ p) :
    (step n μ β t ht q p).map (state π) =
      (step n μ β t ht q p).comap (state π) (state_meas π) := by
  ext z A hA
  rw [Kernel.map_apply _ (state_meas π),Kernel.comap_apply,step,
    independentNoiseKernel_apply _ _ (vectorObserveAdvance_measurable μ β t ht q p),
    independentNoiseKernel_apply _ _ (vectorObserveAdvance_measurable μ β t ht q p)]
  let F (s : VectorState n) (W : VectorWienerPath n) := vectorObserveAdvance μ β t ht q p (s,W)
  have hm (s : VectorState n) : Measurable (F s) :=
    (vectorObserveAdvance_measurable _ _ _ _ _ _).comp (measurable_const.prodMk measurable_id)
  change (((vectorWienerMeasure n).map (F z)).map (state π)) A =
    ((vectorWienerMeasure n).map (F (state π z))) A
  rw [Measure.map_map (state_meas π) (hm z)]
  have he : state π ∘ F z = F (state π z) ∘ shifts π :=
    funext fun W => (advance π μ β t ht h z W).symm
  rw [he,← Measure.map_map (hm _) (shifts π).measurable,(shifts_preserving π).map_eq]

def lastSpin (n : ℕ) (β t : ℝ) : Kernel (VectorState n) (Configuration n) :=
  terminalSpinKernel (fun z => vectorTerminalExponent n β t z.1 z.2)
    (measurable_vectorTerminalExponent_state n β t)

lemma spin_meas : Measurable (siteSpinPermutation π) := measurable_of_finite _

lemma lastSpin_map (β t : ℝ) :
    (lastSpin n β t).map (siteSpinPermutation π) =
      (lastSpin n β t).comap (state π) (state_meas π) := by
  ext z A hA
  rw [Kernel.map_apply _ (spin_meas π),Kernel.comap_apply, Measure.map_apply (spin_meas π) hA]
  change terminalLaw (vectorTerminalExponent n β t z.1 z.2) (siteSpinPermutation π ⁻¹' A) =
    terminalLaw (vectorTerminalExponent n β t (siteDisorderPermutation π z.1)
      (siteFieldPermutation π z.2)) A
  rw [terminalLaw,terminalLaw,PMF.toMeasure_apply _ ((spin_meas π) hA),PMF.toMeasure_apply _ hA,
    tsum_fintype,tsum_fintype,← Equiv.sum_comp (siteSpinPermutation π)
      (A.indicator (terminalPMF _))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : siteSpinPermutation π σ ∈ A
  · rw [Set.indicator_of_mem (show σ ∈ siteSpinPermutation π ⁻¹' A from h),Set.indicator_of_mem h]
    simp only [terminalPMF,PMF.ofFintype_apply,terminalWeight,vectorTerminalExponent_site_permutation]
    rw [vectorTerminalExponent_site_permutation_reindex,terminalPartition_reindex]
  · rw [Set.indicator_of_notMem (show σ ∉ siteSpinPermutation π ⁻¹' A from h),Set.indicator_of_notMem h]

lemma terminal_map (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) (q : Level) :
    (cavityVectorEndpointSpinKernel μ β t ht q).map (siteSpinPermutation π) =
      (cavityVectorEndpointSpinKernel μ β t ht q).comap (state π) (state_meas π) := by
  change ((lastSpin n β t) ∘ₖ step n μ β t ht q 1).map _ = _
  rw [Kernel.map_comp,lastSpin_map,comap_comp_from_map _ _ _ _ (step_map π μ β t ht q.property.2)]
  rfl

end
end SKSharp.Heat.Sites
