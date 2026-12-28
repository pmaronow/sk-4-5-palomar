module
public import UQScalarOddBound

@[expose] public section

open MeasureTheory Set Multiset Paper SKUpper
open SKSharp.Heat SKSharp.Scalar CompactShape CompactTree
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X : Type}

mutual
  theorem scalarTreeValue_atMostOne (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
      (a : ClockLevel) (T : CompactTree X) (h : T.labels.card ≤ 1) (x : ℝ) :
      scalarTreeValue β μ a T x = if T.labels.card = 0 then 1 else scalarMagnetization β μ a x := by
    cases T with
    | leaf A =>
      simp only [scalarTreeValue,CompactTree.labels] at h ⊢
      split_ifs with hz ha
      · rfl
      · omega
      · omega
      · rfl
    | fork q cs =>
      let c := max a q
      have hf (y : ℝ) := scalarForestValue_atMostOne β hβ μ c cs h y
      change compactTransition β μ a q (scalarForestValue β μ c cs) x =
        if (forestLabels cs).card = 0 then 1 else scalarMagnetization β μ a x
      rw [funext hf]
      split_ifs
      · exact compactTransition_const β μ a q 1 x
      · have e : compactTransition β μ a q (scalarMagnetization β μ c) x =
            compactTransition β μ a c (scalarMagnetization β μ c) x := by
          exact (compactTransition_of_le β μ (le_max_left a q : a ≤ c) (scalarMagnetization β μ c) x).symm
        exact e.trans (compactTransition_magnetization β hβ μ a c (le_max_left _ _) x)
  termination_by structural T

  theorem scalarForestValue_atMostOne (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
      (a : ClockLevel) (P : CompactForest X) (h : (forestLabels P).card ≤ 1) (x : ℝ) :
      scalarForestValue β μ a P x = if (forestLabels P).card = 0 then 1 else scalarMagnetization β μ a x := by
    cases P with
    | nil => simp [scalarForestValue,forestLabels]
    | cons T ts =>
      have h' : T.labels.card + (forestLabels ts).card ≤ 1 := by
        simpa only [forestLabels,Multiset.card_add] using h
      simp only [scalarForestValue,scalarTreeValue_atMostOne β hβ μ a T (by omega : T.labels.card ≤ 1),
        scalarForestValue_atMostOne β hβ μ a ts (by omega : (forestLabels ts).card ≤ 1),
        forestLabels,Multiset.card_add]
      by_cases hT : T.labels.card = 0
      · simp [hT]
      · have hs : (forestLabels ts).card = 0 := by omega
        have ht : T.labels.card + (forestLabels ts).card ≠ 0 := by omega
        rw [ite_eq_right hT,ite_eq_left hs,ite_eq_right ht,mul_one]
  termination_by structural P
end

mutual
  theorem selectTreeMarks_labels (keep : X → Bool) (T : CompactTree X) :
      (selectTreeMarks keep T).labels = T.labels.filter (fun x => keep x = true) := by
    cases T with
    | leaf => rfl
    | fork q ts => exact selectForestMarks_labels keep ts
  termination_by structural T

  theorem selectForestMarks_labels (keep : X → Bool) (T : CompactForest X) :
      forestLabels (selectForestMarks keep T) = (forestLabels T).filter (fun x => keep x = true) := by
    cases T with
    | nil => simp [selectForestMarks,forestLabels]
    | cons T ts =>
      rw [selectForestMarks,forestLabels,selectTreeMarks_labels,selectForestMarks_labels,forestLabels,Multiset.filter_add]
  termination_by structural T
end

theorem maskedScalarTree_single (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (T : CompactTree X) (keep : X → Bool) (h : (T.labels.filter (fun x => keep x = true)).card = 1)
    (x : ℝ) :
    maskedScalarTree β μ a keep T x = scalarMagnetization β μ a x := by
  have h' : (selectTreeMarks keep T).labels.card = 1 := by rw [selectTreeMarks_labels,h]
  rw [maskedScalarTree,scalarTreeValue_atMostOne β hβ μ a _ h'.le,h']
  rfl

end
end SKSharp.UpperFlank
