module
public import WeakClock
public import ShortThermalPrefixStar
public import ShortThermalClippedSymmetry

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

theorem prefixPhysicalNamedResponse_one (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (T : CompactForest FourNames) :
    prefixPhysicalNamedResponse D ht p q (fun _ => 1) (.fork p T) =
      physicalNamedResponse D ht q (.fork p T) := by
  let t := (forestShapeOf T).1
  let r := (forestShapeOf T).2
  have he : CompactShape.realize (.fork t) (p,r) = .fork p T := congrArg (CompactTree.fork p) (realize_forestShapeOf T)
  let M := trialCompleted D ht
  let μ := D.profile.val
  let K := forestKernel M μ p t r
  let f : ForestOutcome (Configuration D.N) t → ℝ :=
    fun σ => thermalSpinTest (expectedSelfOverlap D q) (readName (.fork t) σ)
  let _ := forestOutcomeSingleton (S := Configuration D.N) t
  have hf : Measurable f := measurable_of_finite _
  have hfK : Measurable (fun z => ∫ σ, f σ ∂K z) := (hf.stronglyMeasurable.integral_kernel).measurable
  rw [physicalNamedResponse,← he, CompactTree.namedEval_realize]
  change prefixForestPhysicalResponse D ht p q (fun _ => 1) (realizeForest t r) = _
  rw [prefixForestPhysicalResponse_realize]
  change (∫ ω, (1:ℝ) * (∫ σ, f σ ∂K (trialState D ht p ω)) ∂trialNativeLaw D ht) =
    ∫ σ, f σ ∂spinLaw M μ D.s (.fork t) (p,r)
  simp only [one_mul]
  change _ = ∫ σ, f σ ∂(K ∘ₖ anisotropicObservationTransition M μ 0 p) ∘ₘ anisotropicObservationInitialLaw M μ D.s
  let _ : IsMarkovKernel K := forestKernel_markov M μ p t r
  rw [← Measure.comp_assoc]
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp Integrable.of_finite, Kernel.const_apply,
    ← anisotropicNativeObservation_law, ← trialState_map D ht p,
    integral_map (trialState_measurable D ht p).aemeasurable hfK.aestronglyMeasurable]

theorem prefixSixNameThermalCharge_one (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ) (p : Level)
    (T : CompactForest FourNames) :
    prefixSixNameThermalCharge D h ht p (fun _ => 1) (.fork p T) = sixNameThermalCharge D h ht (.fork p T) := by
  unfold prefixSixNameThermalCharge sixNameThermalCharge
  simp only [prefixPhysicalNamedResponse_one D ht p _ T]

end
end SKSharp.Thermal
