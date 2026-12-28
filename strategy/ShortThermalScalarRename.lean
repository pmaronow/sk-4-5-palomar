module
public import ShortThermalScalarGeometry
public import ShortThermalDecoratedLaw

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open SKSharp.Heat.CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X Y S : Type} [MeasurableSpace S]

mutual
  theorem shapeLabels_rename (e : X → Y) (t : CompactShape X) :
      shapeLabels (rename e t) = (shapeLabels t).map e := by
    cases t with
    | leaf A => rfl
    | fork ts => exact forestShapeLabels_rename e ts
  theorem forestShapeLabels_rename (e : X → Y) (t : CompactForestShape X) :
      forestShapeLabels (renameForest e t) = (forestShapeLabels t).map e := by
    cases t with
    | nil => rfl
    | cons t ts =>
      simp only [renameForest,forestShapeLabels,Multiset.map_add,shapeLabels_rename,forestShapeLabels_rename]
end

mutual
  theorem tensor_decorate (e : X → Multiset Y) (F : Y → S → ℝ) (t : CompactShape X)
      (z : Outcome S t) :
      tensor F (decorateShape e t) ((decorateOutcome (S := S) e t) z) =
        tensor (fun x σ => ((e x).map (fun y => F y σ)).prod) t z := by
    cases t with
    | leaf A =>
      change ((A.bind e).map (fun y => F y z)).prod =
        (A.map (fun x => ((e x).map (fun y => F y z)).prod)).prod
      rw [Multiset.map_bind,Multiset.prod_bind]
    | fork ts => exact forestTensor_decorate e F ts z
  theorem forestTensor_decorate (e : X → Multiset Y) (F : Y → S → ℝ) (t : CompactForestShape X)
      (z : ForestOutcome S t) :
      forestTensor F (decorateForestShape e t) ((decorateForestOutcome (S := S) e t) z) =
        forestTensor (fun x σ => ((e x).map (fun y => F y σ)).prod) t z := by
    cases t with
    | nil => rfl
    | cons t ts =>
      change tensor F (decorateShape e t) ((decorateOutcome (S := S) e t) z.1) *
          forestTensor F (decorateForestShape e ts) ((decorateForestOutcome (S := S) e ts) z.2) = _
      rw [tensor_decorate,forestTensor_decorate]
      rfl
end

end
end SKSharp.Heat.CompactShape

namespace SKSharp.Thermal
noncomputable section

variable {X Y : Type}

theorem scalarNamedMoment_rename (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (e : X ≃ Y) (t : CompactShape X) (q : clocks t) (keep : Y → Bool)
    (hc : ∀ x, (shapeLabels t).count x ≤ 1) :
    scalarNamedMoment β hβ μ s (realize (rename e t) (renameClocks e t q)) keep =
      scalarNamedMoment β hβ μ s (realize t q) (keep ∘ e) := by
  rw [scalarNamedMoment,scalarNamedMoment,CompactTree.namedEval_rename _ _ _ e _ _ _ hc]
  congr 1
  funext z
  simp only [scalarNamedProduct,labels_realize,shapeLabels_rename,Multiset.map_map,
    Function.comp_apply,Equiv.symm_apply_apply,selectedScalarFeature]

theorem scalarNamedMoment_decorate_tensor (β : ℝ) (hβ : 0 < β)
    (μ : Paper.ParisiMeasure) (s : ℝ) (e : X → Multiset Y) (t : CompactShape X)
    (q : clocks t) (keep : Y → Bool) (hd : (shapeLabels (decorateShape e t)).Nodup) :
    scalarNamedMoment β hβ μ s (realize (decorateShape e t) (decorateClocks e t q)) keep =
      ∫ σ, tensor (fun x v => ((e x).map (fun y => selectedScalarFeature keep y v)).prod) t σ
        ∂spinLaw (scalarRestartSpinModel β hβ) μ s t q := by
  rw [scalarNamedMoment_eq_tensor _ _ _ _ _ _ hd, ← spinLaw_decorateShape]
  let _ := outcomeSingleton (S := Configuration 1) (decorateShape e t)
  have hF : Measurable (tensor (selectedScalarFeature keep) (decorateShape e t)) := measurable_of_finite _
  rw [integral_map (decorateOutcome (S := Configuration 1) e t).measurable.aemeasurable hF.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun z => tensor_decorate e (selectedScalarFeature keep) t z)

end
end SKSharp.Thermal
