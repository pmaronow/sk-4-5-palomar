module
public import ShortThermalActiveSymmetry
public import ShortThermalScalarLaterArm

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X Y : Type}

mutual
  theorem CompactTree.restore_rename (φ : ClockLevel → ClockLevel) (a : ClockLevel)
      (e : X → Y) (T : CompactTree X) :
      Rearranged.restore φ a (T.rename e) = (Rearranged.restore φ a T).rename e := by
    cases T with
    | leaf A => rfl
    | fork q ts => simp only [CompactTree.rename,Rearranged.restore,CompactForest.restoreForest_rename]
  theorem CompactForest.restoreForest_rename (φ : ClockLevel → ClockLevel) (a : ClockLevel)
      (e : X → Y) (ts : CompactForest X) :
      Rearranged.restoreForest φ a (ts.rename e) = (Rearranged.restoreForest φ a ts).rename e := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.rename,Rearranged.restoreForest,CompactTree.restore_rename,CompactForest.restoreForest_rename]
end

mutual
  theorem CompactTree.restore_labels (φ : ClockLevel → ClockLevel) (a : ClockLevel) (T : CompactTree X) :
      (Rearranged.restore φ a T).labels = T.labels := by
    cases T with
    | leaf A => rfl
    | fork q ts => exact CompactForest.restoreForest_labels φ (max a q) ts
  theorem CompactForest.restoreForest_labels (φ : ClockLevel → ClockLevel) (a : ClockLevel)
      (ts : CompactForest X) :
      CompactTree.forestLabels (Rearranged.restoreForest φ a ts) = CompactTree.forestLabels ts := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [Rearranged.restoreForest,CompactTree.forestLabels,
        CompactTree.restore_labels,CompactForest.restoreForest_labels]
end

theorem CompactTree.namedEval_rename_on_range {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree X) (e : X → Y) (he : Function.Injective e)
    (hn : T.labels.Nodup) (f : (X → Configuration n) → ℝ) :
    (T.rename e).namedEval D μ s (fun σ => f (σ ∘ e)) = T.namedEval D μ s f := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  have hT : realize t q = T := realize_shapeOf T
  have hc (x : X) : (shapeLabels t).count x ≤ 1 := by
    rw [← labels_realize t q,hT]
    exact Multiset.nodup_iff_count_le_one.mp hn x
  rw [← show realize (CompactShape.rename e t) (renameClocks e t q) = T.rename e from (realize_rename _ _ _).trans (congrArg (CompactTree.rename e) hT),
    CompactTree.namedEval_realize,← hT,CompactTree.namedEval_realize,← spinLaw_rename]
  let _ := outcomeSingleton (S := Configuration n) (CompactShape.rename e t)
  have hf : Measurable (fun σ : Outcome (Configuration n) (CompactShape.rename e t) =>
      f (readName (CompactShape.rename e t) σ ∘ e)) := measurable_of_finite _
  rw [integral_map (renameOutcome (S := Configuration n) e t).measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun σ => congrArg f (funext fun x =>
    readName_rename e he x t σ (hc x)))

end
end SKSharp.Heat

namespace SKSharp.Thermal
noncomputable section

variable {X Y : Type}

theorem scalarNamedMoment_renameTree (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (T : CompactTree X) (e : X → Y) (he : Function.Injective e) (hn : T.labels.Nodup) (keep : Y → Bool) :
    scalarNamedMoment β hβ μ s (T.rename e) keep = scalarNamedMoment β hβ μ s T (keep ∘ e) := by
  unfold scalarNamedMoment
  have h (z : Y → Configuration 1) :
      scalarNamedProduct (T.rename e) keep z = scalarNamedProduct T (keep ∘ e) (z ∘ e) := by
    simp only [scalarNamedProduct,CompactTree.rename_labels,Multiset.map_map,
      Function.comp_apply,selectedScalarFeature]
  rw [funext h]
  exact CompactTree.namedEval_rename_on_range _ _ _ T e he hn _

theorem scalarThermalCovariance_renameTree [DecidableEq X] [DecidableEq Y]
    (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (T : CompactTree X) (e : X → Y) (he : Function.Injective e) (hn : T.labels.Nodup) (a b x y : X) :
    scalarThermalCovariance β hβ μ s (T.rename e) (e a) (e b) (e x) (e y) =
      scalarThermalCovariance β hβ μ s T a b x y := by
  unfold scalarThermalCovariance
  simp only [scalarNamedMoment_renameTree β hβ μ s T e he hn]
  have heq (r w : X) : e r = e w ↔ r=w := he.eq_iff
  have hA : (fun k => decide (k=e a ∨ k=e b ∨ k=e x ∨ k=e y)) ∘ e =
      (fun k => decide (k=a ∨ k=b ∨ k=x ∨ k=y)) := by
    funext k
    exact decide_eq_decide.mpr (by simp only [heq])
  have hB : (fun k => decide (k=e a ∨ k=e b)) ∘ e =
      (fun k => decide (k=a ∨ k=b)) := by
    funext k
    exact decide_eq_decide.mpr (by simp only [heq])
  have hC : (fun k => decide (k=e x ∨ k=e y)) ∘ e =
      (fun k => decide (k=x ∨ k=y)) := by
    funext k
    exact decide_eq_decide.mpr (by simp only [heq])
  rw [hA,hB,hC]

end
end SKSharp.Thermal
