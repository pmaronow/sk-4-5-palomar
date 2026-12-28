module
public import ShortThermalNamedLaw
public import KScalarSelectedTree

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

variable {X : Type}

def scalarNamedProduct (T : CompactTree X) (keep : X → Bool) (w : X → Configuration 1) : ℝ :=
  (T.labels.map fun x => selectedScalarFeature keep x (w x)).prod

def scalarNamedMoment (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (T : CompactTree X) (keep : X → Bool) : ℝ :=
  T.namedEval (scalarRestartSpinModel β hβ) μ s (scalarNamedProduct T keep)

theorem scalarNamedMoment_ordered (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (t : CompactShape X) (q : clocks t) (hq : clockOrdered 0 t q) (hn : (shapeLabels t).Nodup)
    (keep : X → Bool) :
    scalarNamedMoment β hβ μ s (realize t q) keep =
      scalarRootValue β μ (selectTreeMarks keep (realize t q)) := by
  rw [scalarNamedMoment,CompactTree.namedEval_realize,
    ← nativeScalarSpinLaw_selectedProduct β hβ μ s keep t q hq]
  apply integral_congr_ae
  filter_upwards with σ
  rw [CompactShape.tensor_eq_readNames _ _ _ (fun x => Multiset.nodup_iff_count_le_one.mp hn x),
    scalarNamedProduct,labels_realize]

theorem scalarNamedMoment_rearranged (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    {T U : CompactTree X} (h : Rearranged T U) (hn : T.labels.Nodup) (keep : X → Bool) :
    scalarNamedMoment β hβ μ s T keep = scalarNamedMoment β hβ μ s U keep := by
  unfold scalarNamedMoment
  have he : scalarNamedProduct T keep = scalarNamedProduct U keep := by
    funext z
    simp only [scalarNamedProduct,h.labels]
  rw [← he]
  exact h.namedEval_eq _ _ _ hn _

theorem scalarNamedMoment_eq_tensor (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (t : CompactShape X) (q : clocks t) (hn : (shapeLabels t).Nodup) (keep : X → Bool) :
    scalarNamedMoment β hβ μ s (realize t q) keep =
      ∫ σ, tensor (selectedScalarFeature keep) t σ ∂spinLaw (scalarRestartSpinModel β hβ) μ s t q := by
  rw [scalarNamedMoment,CompactTree.namedEval_realize]
  apply integral_congr_ae
  filter_upwards with σ
  rw [CompactShape.tensor_eq_readNames _ _ _ (fun x => Multiset.nodup_iff_count_le_one.mp hn x),
    scalarNamedProduct,labels_realize]

def scalarThermalCovariance [DecidableEq X] (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (T : CompactTree X) (A B x y : X) : ℝ :=
  scalarNamedMoment β hβ μ s T (fun a => decide (a=A ∨ a=B ∨ a=x ∨ a=y)) -
    scalarNamedMoment β hβ μ s T (fun a => decide (a=A ∨ a=B)) *
      scalarNamedMoment β hβ μ s T (fun a => decide (a=x ∨ a=y))

end
end SKSharp.Thermal
