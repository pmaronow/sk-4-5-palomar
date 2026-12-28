module
public import ShortThermalTensor

@[expose] public section

open Multiset MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X S : Type}

mutual
  theorem tensor_eq_named_product (F : X → S → ℝ) (v : X → S) (t : CompactShape X)
      (z : Outcome S t) (hv : ∀ x s, occurs x s t z → v x=s) :
      tensor F t z = ((shapeLabels t).map (fun x => F x (v x))).prod := by
    cases t with
    | leaf A =>
      change (A.map (fun x => F x z)).prod = (A.map (fun x => F x (v x))).prod
      congr 1
      exact Multiset.map_congr rfl fun x hx => congrArg (F x) (hv x z ⟨hx,rfl⟩).symm
    | fork ts => exact forestTensor_eq_named_product F v ts z hv
  theorem forestTensor_eq_named_product (F : X → S → ℝ) (v : X → S) (ts : CompactForestShape X)
      (z : ForestOutcome S ts) (hv : ∀ x s, occursForest x s ts z → v x=s) :
      forestTensor F ts z = ((forestShapeLabels ts).map (fun x => F x (v x))).prod := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      rw [forestTensor, forestShapeLabels, Multiset.map_add, Multiset.prod_add,
        tensor_eq_named_product F v t z.1 (fun x s hs => hv x s (.inl hs)),
        forestTensor_eq_named_product F v ts z.2 (fun x s hs => hv x s (.inr hs))]
end

theorem tensor_eq_readNames [Inhabited S] (F : X → S → ℝ) (t : CompactShape X) (z : Outcome S t)
    (hc : ∀ x, (shapeLabels t).count x ≤ 1) :
    tensor F t z = ((shapeLabels t).map (fun x => F x (readName t z x))).prod :=
  tensor_eq_named_product F (readName t z) t z fun x _ hs => readName_of_occurs t z x (hc x) hs

variable {n : ℕ}

theorem joint_spinLaw_eq_of_conditionalTensor (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ℝ) (t u : CompactShape X) (q : clocks t) (r : clocks u)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (ht : ∀ x ∈ M, (shapeLabels t).count x=1)
    (hu : ∀ x ∈ M, (shapeLabels u).count x=1)
    (h : ∀ G : X → Configuration n → ℝ, ∀ z,
      conditionalTensor D μ G 0 (realize t q) z = conditionalTensor D μ G 0 (realize u r) z) :
    (∫ σ, F (readNames M t σ) ∂spinLaw D μ a t q) = ∫ σ, F (readNames M u σ) ∂spinLaw D μ a u r := by
  let _ : IsProbabilityMeasure (spinLaw D μ a t q) := spinLaw_probability _ _ _ _ _
  let _ : IsProbabilityMeasure (spinLaw D μ a u r) := spinLaw_probability _ _ _ _ _
  rw [← joint_integral M F _ _ ht, ← joint_integral M F _ _ hu]
  refine Finset.sum_congr rfl fun σ _ => congrArg (F σ * ·) ?_
  rw [conditionalTensor_root,conditionalTensor_root]
  exact integral_congr_ae (.of_forall (h _))

end
end SKSharp.Heat.CompactShape
