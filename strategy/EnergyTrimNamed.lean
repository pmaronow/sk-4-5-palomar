module
public import EnergyTrimTensor
public import ShortThermalNamedProduct

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X : Type} {n : ℕ}

theorem forestKernel_named_trim (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (P R : CompactForest X) (hP : P.forward a)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hR : P.trimKeep (fun x => x ∈ M) = R)
    (hMP : ∀ x ∈ M, (forestShapeLabels (forestShapeOf P).1).count x = 1)
    (hMR : ∀ x ∈ M, (forestShapeLabels (forestShapeOf R).1).count x = 1)
    (z : AnisotropicObservationState n) :
    (∫ σ, F (readNames M (.fork (forestShapeOf P).1) σ) ∂forestKernel D μ a (forestShapeOf P).1 (forestShapeOf P).2 z) =
      ∫ σ, F (readNames M (.fork (forestShapeOf R).1) σ) ∂forestKernel D μ a (forestShapeOf R).1 (forestShapeOf R).2 z := by
  let P₀ := (forestShapeOf P).1
  let P₁ := (forestShapeOf P).2
  let R₀ := (forestShapeOf R).1
  let R₁ := (forestShapeOf R).2
  let _ := forestKernel_markov D μ a P₀ P₁
  let _ := forestKernel_markov D μ a R₀ R₁
  change (∫ σ, F (readNames M (.fork P₀) σ) ∂forestKernel D μ a P₀ P₁ z) =
    ∫ σ, F (readNames M (.fork R₀) σ) ∂forestKernel D μ a R₀ R₁ z
  have hP' : ∀ x ∈ M, (shapeLabels (.fork P₀)).count x = 1 := hMP
  have hR' : ∀ x ∈ M, (shapeLabels (.fork R₀)).count x = 1 := hMR
  rw [← joint_integral M F (.fork P₀) _ hP', ← joint_integral M F (.fork R₀) _ hR']
  refine Finset.sum_congr rfl fun v _ => congrArg (fun b : ℝ => F v*b) ?_
  let G := indicatorObs (fun _ _ => 1) M v
  change (∫ σ, forestTensor G P₀ σ ∂forestKernel D μ a P₀ P₁ z) =
    ∫ σ, forestTensor G R₀ σ ∂forestKernel D μ a R₀ R₁ z
  rw [← conditionalForestTensor_eq, ← conditionalForestTensor_eq]
  have hPu : realizeForest P₀ P₁ = P := realize_forestShapeOf P
  have hRu : realizeForest R₀ R₁ = R := realize_forestShapeOf R
  rw [hPu,hRu]
  have ht := conditionalForestTensor_trim D μ (fun x => x ∈ M) G
    (fun x hx σ => by simp only [G,indicatorObs,dite_eq_right hx]) a P hP z
  rwa [hR] at ht

theorem kernel_named_trim (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (T U : CompactTree X) (hT : T.forward a)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hU : T.trimKeep (fun x => x ∈ M) = some U)
    (hMT : ∀ x ∈ M, (shapeLabels (shapeOf T).1).count x = 1)
    (hMU : ∀ x ∈ M, (shapeLabels (shapeOf U).1).count x = 1)
    (z : AnisotropicObservationState n) :
    (∫ σ, F (readNames M (shapeOf T).1 σ) ∂kernel D μ a (shapeOf T).1 (shapeOf T).2 z) =
      ∫ σ, F (readNames M (shapeOf U).1 σ) ∂kernel D μ a (shapeOf U).1 (shapeOf U).2 z := by
  let P := shapeOf T
  let R := shapeOf U
  let _ := kernel_markov D μ a P.1 P.2
  let _ := kernel_markov D μ a R.1 R.2
  change (∫ σ, F (readNames M P.1 σ) ∂kernel D μ a P.1 P.2 z) =
    ∫ σ, F (readNames M R.1 σ) ∂kernel D μ a R.1 R.2 z
  rw [← joint_integral M F P.1 _ hMT, ← joint_integral M F R.1 _ hMU]
  refine Finset.sum_congr rfl fun v _ => congrArg (fun b : ℝ => F v*b) ?_
  let G := indicatorObs (fun _ _ => 1) M v
  change (∫ σ, tensor G P.1 σ ∂kernel D μ a P.1 P.2 z) =
    ∫ σ, tensor G R.1 σ ∂kernel D μ a R.1 R.2 z
  rw [← conditionalTensor_eq, ← conditionalTensor_eq]
  have hPu : realize P.1 P.2 = T := realize_shapeOf T
  have hRu : realize R.1 R.2 = U := realize_shapeOf U
  rw [hPu,hRu]
  have ht := conditionalTensor_trim D μ (fun x => x ∈ M) G
    (fun x hx σ => by simp only [G,indicatorObs,dite_eq_right hx]) a T hT z
  rw [hU] at ht
  exact ht

end
end SKSharp.Heat.CompactShape
