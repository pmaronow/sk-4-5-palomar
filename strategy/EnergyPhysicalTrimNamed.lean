module
public import EnergyTrimNamed
public import EnergySpineVector
public import PathSpine

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Thermal
open scoped Classical

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X : Type}

def trialNamedForestRead (D : Trial) (a : Level) (P : CompactForest X)
    (M : Finset X) (F : Assignment (Configuration D.N) M → ℝ) (ω : Sample D) : ℝ :=
  ∫ σ, F (readNames M (.fork (forestShapeOf P).1) σ)
    ∂trialPathForest D a (forestShapeOf P).1 (forestShapeOf P).2 ω

theorem trialNamedForestRead_measurable (D : Trial) (a : Level) (P : CompactForest X)
    (M : Finset X) (F : Assignment (Configuration D.N) M → ℝ) : Measurable (trialNamedForestRead D a P M F) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  unfold trialNamedForestRead
  exact (measurable_of_finite (fun σ => F (readNames M (.fork (forestShapeOf P).1) σ))).stronglyMeasurable.integral_kernel.measurable

theorem trialNamedForest_trim (D : Trial) (hρ : 0 < D.ρ) (a : Level) (P R : CompactForest X)
    (hP : P.forward a) (M : Finset X) (F : Assignment (Configuration D.N) M → ℝ)
    (hR : P.trimKeep (fun x => x ∈ M) = R)
    (hMP : ∀ x ∈ M, (forestShapeLabels (forestShapeOf P).1).count x = 1)
    (hMR : ∀ x ∈ M, (forestShapeLabels (forestShapeOf R).1).count x = 1) :
    trialNamedForestRead D a P M F =ᵐ[Path.law D] trialNamedForestRead D a R M F := by
  have ho := CompactForest.trimKeep_forward (fun x => x ∈ M) a P hP
  rw [hR] at ho
  have h := forestKernel_named_trim (trialCompleted D hρ) D.profile.val a P R hP M F hR hMP hMR
  have hE : ∀ ω : AnisotropicDisorderBrownianSample D.N × Configuration D.N,
      trialNamedForestRead D a P M F (standardSKMarkedCompression ω) =
        trialNamedForestRead D a R M F (standardSKMarkedCompression ω) := by
    intro ω
    have he := h (anisotropicNativeObservation (trialCompleted D hρ) D.profile.val a ω.1)
    rw [trialPathForest_completed D hρ a _ _ hP, trialPathForest_completed D hρ a _ _ ho] at he
    exact he
  have hE' := (ae_map_iff (μ := trialNativeLaw D hρ)
    (measurable_standardSKMarkedCompression (n := D.N)).aemeasurable
    (measurableSet_eq_fun (trialNamedForestRead_measurable D a P M F) (trialNamedForestRead_measurable D a R M F))).2
      (.of_forall hE)
  rw [trialNativeLaw_compression D hρ] at hE'
  exact hE'

end
end SKSharp.Heat.CompactShape
