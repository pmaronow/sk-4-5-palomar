module
public import ShortMixedAnchorStable
public import ShortMixedAnchorLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Paper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape CompactTree
variable {X : Type} {n : ℕ}

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (F : X → Configuration n → ℝ)
variable (ω : AnisotropicDisorderBrownianSample n × Configuration n) (x : X)

theorem conditionalTensor_clip_cont (T : CompactShape X) :
    Continuous (fun q : ClockLevel × clocks T =>
      conditionalTensor D μ F q.1 (CompactShape.realize T (CompactShape.clip q.1 T q.2)) (anisotropicNativeObservation D μ q.1 ω.1)) := by
  let _ := outcomeSingleton (S := Configuration n) T
  let _ := clockSecondCountable T
  have he (q : ClockLevel × clocks T) :
      conditionalTensor D μ F q.1 (CompactShape.realize T (CompactShape.clip q.1 T q.2)) (anisotropicNativeObservation D μ q.1 ω.1) =
        ∑ z : Outcome (Configuration n) T, atomMass (kernel D μ q.1 T (CompactShape.clip q.1 T q.2)) z
          (anisotropicNativeObservation D μ q.1 ω.1)*tensor F T z := by
    rw [conditionalTensor_eq]
    let _ := kernel_markov D μ q.1 T (CompactShape.clip q.1 T q.2)
    exact integral_fintype Integrable.of_finite
  simp_rw [he]
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_finsetSum
  intro z _
  have hK := kernel_mass_tendsto D (ν := μ) tendsto_const_nhds ω.1.1
    (continuous_fst.continuousAt (x := q)).tendsto T
    ((clockTendsto_iff T _ _).mpr ((continuous_clip T).continuousAt (x := q)).tendsto)
    (fun a => clip_ordered a.1 T a.2) (clip_ordered q.1 T q.2)
    (((continuous_nativeState_time D μ ω.1).comp continuous_fst).continuousAt (x := q)).tendsto z
  exact hK.mul tendsto_const_nhds

theorem conditionalForestTensor_clip_cont (P : CompactForestShape X) :
    Continuous (fun q : ClockLevel × forestClocks P =>
      conditionalForestTensor D μ F q.1 (realizeForest P (clipForest q.1 P q.2)) (anisotropicNativeObservation D μ q.1 ω.1)) := by
  let _ := forestOutcomeSingleton (S := Configuration n) P
  let _ := forestClockSecondCountable P
  have he (q : ClockLevel × forestClocks P) :
      conditionalForestTensor D μ F q.1 (realizeForest P (clipForest q.1 P q.2)) (anisotropicNativeObservation D μ q.1 ω.1) =
        ∑ z : ForestOutcome (Configuration n) P, atomMass (forestKernel D μ q.1 P (clipForest q.1 P q.2)) z
          (anisotropicNativeObservation D μ q.1 ω.1)*forestTensor F P z := by
    rw [conditionalForestTensor_eq]
    let _ := forestKernel_markov D μ q.1 P (clipForest q.1 P q.2)
    exact integral_fintype Integrable.of_finite
  simp_rw [he]
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_finsetSum
  intro z _
  have hK := forestKernel_mass_tendsto D (ν := μ) tendsto_const_nhds ω.1.1
    (continuous_fst.continuousAt (x := q)).tendsto P
    ((forestClockTendsto_iff P _ _).mpr ((continuous_clipForest P).continuousAt (x := q)).tendsto)
    (fun a => clipForest_ordered a.1 P a.2) (clipForest_ordered q.1 P q.2)
    (((continuous_nativeState_time D μ ω.1).comp continuous_fst).continuousAt (x := q)).tendsto z
  exact hK.mul tendsto_const_nhds

mutual
  theorem anchorTensorAt_clip_cont (T : CompactShape X) :
      Continuous (fun q : ClockLevel × clocks T =>
        anchorTensorAt D μ F ω x (CompactShape.realize T (CompactShape.clip q.1 T q.2))) := by
    cases T with
    | leaf _ => exact continuous_const
    | fork P =>
      have hc : Continuous (fun q : ClockLevel × clocks (.fork P) => (max q.1 q.2.1,q.2.2)) :=
        (continuous_fst.max (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
      exact (anchorForestAt_clip_cont P).comp hc
  termination_by structural T

  theorem anchorForestAt_clip_cont (P : CompactForestShape X) :
      Continuous (fun q : ClockLevel × forestClocks P =>
        anchorForestAt D μ F ω x q.1 (realizeForest P (clipForest q.1 P q.2))) := by
    cases P with
    | nil => exact continuous_const
    | cons T P =>
      have hL : Continuous (fun q : ClockLevel × forestClocks (.cons T P) => (q.1,q.2.1)) :=
        continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have hR : Continuous (fun q : ClockLevel × forestClocks (.cons T P) => (q.1,q.2.2)) :=
        continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      simp only [clipForest,realizeForest,anchorForestAt,labels_realize]
      by_cases hx : x∈shapeLabels T
      · simp only [ite_eq_left hx]
        exact ((anchorTensorAt_clip_cont T).comp hL).mul ((conditionalForestTensor_clip_cont D μ F ω P).comp hR)
      · simp only [ite_eq_right hx]
        exact ((conditionalTensor_clip_cont D μ F ω T).comp hL).mul ((anchorForestAt_clip_cont P).comp hR)
  termination_by structural P
end

end
end SKSharp.Heat
