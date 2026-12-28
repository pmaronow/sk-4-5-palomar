module
public import HeatTwoArms
public import EnergyActiveRawKernel
public import EnergyTrimNamed
public import SpineTensor

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal InnerProductSpace

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {I X : Type} {k : ℕ} (D : Trial)

open FourPapersCommon

theorem kernel_trim_rearrange {n : ℕ} (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (T U V : CompactTree X) (hT : T.forward a)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hU : T.trimKeep (fun x => x ∈ M) = some U)
    (hMT : ∀ x ∈ M, T.labels.count x = 1)
    (hMU : U.labels = M.val) (hV : Rearranged U V)
    (z : AnisotropicObservationState n) :
    (∫ σ, F (readNames M (shapeOf T).1 σ) ∂kernel D μ a (shapeOf T).1 (shapeOf T).2 z) =
      ∫ σ, F (readNames M (shapeOf V).1 σ) ∂kernel D μ a (shapeOf V).1 (shapeOf V).2 z := by
  have hM (W : CompactTree X) (he : W.labels=M.val) (x : X) (hx : x∈M) :
      (shapeLabels (shapeOf W).1).count x = 1 := by
    rw [← labels_realize _ (shapeOf W).2,realize_shapeOf,he]
    exact count_eq_one_of_mem M.nodup hx
  have hU' := hM U hMU
  have hV' := hM V (hV.labels.symm.trans hMU)
  rw [kernel_named_trim D μ a T U hT M F hU (by
    rw [← labels_realize _ (shapeOf T).2,realize_shapeOf]
    exact hMT) hU']
  let P := shapeOf U
  let R := shapeOf V
  let _ := kernel_markov D μ a P.1 P.2
  let _ := kernel_markov D μ a R.1 R.2
  change (∫ σ, F (readNames M P.1 σ) ∂kernel D μ a P.1 P.2 z) =
    ∫ σ, F (readNames M R.1 σ) ∂kernel D μ a R.1 R.2 z
  rw [← joint_integral M F P.1 _ hU', ← joint_integral M F R.1 _ hV']
  refine Finset.sum_congr rfl fun v _ => congrArg (fun b : ℝ => F v*b) ?_
  let G := indicatorObs (fun _ _ => 1) M v
  change (∫ σ, tensor G P.1 σ ∂kernel D μ a P.1 P.2 z) =
    ∫ σ, tensor G R.1 σ ∂kernel D μ a R.1 R.2 z
  rw [← conditionalTensor_eq, ← conditionalTensor_eq,show CompactShape.realize P.1 P.2=U from realize_shapeOf U,
    show CompactShape.realize R.1 R.2=V from realize_shapeOf V]
  exact hV.tensor D μ G a z

theorem compactArm_trim (ht : 0 < D.ρ) (p : Level) (T U V : CompactTree X)
    (hT : T.forward p) (hV : V.forward p) (M : Finset X)
    (F : Assignment (Configuration D.N) M → ℝ)
    (hU : T.trimKeep (fun x => x ∈ M) = some U)
    (hMT : ∀ x ∈ M, T.labels.count x = 1)
    (hMU : U.labels = M.val) (hr : Rearranged U V) :
    compactArm D p T (fun σ => F (readNames M (shapeOf T).1 σ)) =ᵐ[physicalLaw D]
      compactArm D p V (fun σ => F (readNames M (shapeOf V).1 σ)) := by
  apply Energy.raw_eq_of_completed D ht _ _ (armProjection_measurable D _ _ _ _)
    (armProjection_measurable D _ _ _ _).aestronglyMeasurable
  refine .of_forall fun ω => ?_
  have he := kernel_trim_rearrange (trialCompleted D ht) D.profile.val p T U V hT M F hU hMT hMU hr
    (anisotropicNativeObservation (trialCompleted D ht) D.profile.val p ω.1)
  rw [trialTreeKernel_completed D ht p _ _ hT,trialTreeKernel_completed D ht p _ _ hV,
    Kernel.comap_apply,Kernel.comap_apply,trialCompletedState_path] at he
  exact he

end
end SKSharp.Heat.Cubic
