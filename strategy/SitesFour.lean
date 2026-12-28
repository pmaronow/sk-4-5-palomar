module
public import SitesResponse
public import HeatChartSquare
public import ShortThermalSameLevelPhysical

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

set_option backward.isDefEq.respectTransparency false in
theorem star_test (ht : 0 < D.ρ) (p : Level) (a : Fin 4 → X) (ha : Function.Injective a)
    (R : FourSpins D → ℝ) :
    (star a p).namedEval (trialCompleted D ht) D.profile.val D.s
      (fun w => R (groupFour (w ∘ a))) =
      ∫ z, conditionalFour D p R z ∂physicalLaw D := by
  let S := trialCompleted D ht
  let M := D.profile.val
  let v := forestShapeOf (four a)
  let K := forestKernel S M p v.1 v.2
  let T := anisotropicObservationTransition S M 0 p
  let P := anisotropicObservationInitialLaw S M D.s
  let f := activeFour D a R
  let _ := forestOutcomeSingleton (S := Configuration D.N) v.1
  let _ : IsMarkovKernel K := forestKernel_markov S M p v.1 v.2
  have hf : Measurable f := measurable_of_finite f
  have he : (star a p).namedEval S M D.s (fun w => R (groupFour (w ∘ a))) =
      ∫ z, f z ∂(K ∘ₖ T) ∘ₘ P := by
    change (∫ z, R (groupFour (readForkChild (four a) z ∘ a)) ∂(K ∘ₖ T) ∘ₘ P) = _
    apply integral_congr_ae
    filter_upwards with z
    exact congrArg (R ∘ groupFour) (funext (readForkChild_four a ha z))
  refine he.trans ?_
  rw [← Measure.comp_assoc,Measure.comp_eq_comp_const_apply,Kernel.integral_comp Integrable.of_finite,
    Kernel.const_apply,← anisotropicNativeObservation_law,← trialState_map D ht p]
  have hm : Measurable (fun z => ∫ σ, f σ ∂K z) := hf.stronglyMeasurable.integral_kernel.measurable
  have hC : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D ht) (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
  rw [integral_map (trialState_measurable D ht p).aemeasurable hm.aestronglyMeasurable,
    ← hC.map_eq,integral_map hC.measurable.aemeasurable (conditionalFour_measurable D p R).aestronglyMeasurable]
  exact integral_congr_ae (activeFour_path_ae D ht p a R)

end
end SKSharp.Heat.Sites
