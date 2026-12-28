module
public import KScalarShapeControl
public import KLaterGeometry
public import KEarlierReassembly
public import HeatCompactMarks

@[expose] public section

open MeasureTheory Set Filter Multiset SKSharp.Heat CompactShape
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem laterSplitTest_measurable {f : CompactTree X → ℝ} (hf : CompactPayoffMeasurable f)
    (q : ClockLevel) (x y : X) (W : ClockLevel → ℝ) (hW : Measurable W) :
    CompactPayoffMeasurable (laterSplitTest q x y W f) := by
  intro T
  let _ : BorelSpace (clocks T) := clockBorel T
  have hL : Measurable (fun p : Unit×clocks T => (realize T p.2).sharedLevel x y) :=
    ((continuous_sharedLevel x y T).measurable).comp measurable_snd
  have hE : MeasurableSet {p : Unit×clocks T | ¬(realize T p.2).shareLeaf x y ∧ q < (realize T p.2).sharedLevel x y} := by
    simp_rw [shareLeaf_realize]
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const (measurable_subtype_coe.comp hL))
  exact ((hW.comp hL).mul (hf T)).ite hE measurable_const

theorem laterSplitTest_bound (q : ClockLevel) (x y : X) (W : ClockLevel → ℝ)
    (f : CompactTree X → ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hW : ∀ p, ‖W p‖ ≤ B) (hf : ∀ T, ‖f T‖ ≤ C) (T : CompactTree X) :
    ‖laterSplitTest q x y W f T‖ ≤ B*C := by
  unfold laterSplitTest
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul (hW _) (hf _) (norm_nonneg _) hB
  · rw [norm_zero]
    exact mul_nonneg hB hC

end
end SKSharp.Scalar
