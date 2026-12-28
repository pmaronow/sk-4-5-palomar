module
public import KCompactClockTransport
public import KRetainedTieSupport

@[expose] public section

open MeasureTheory Set Paper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

mutual
  theorem CompactTree.retime_sharedLevel (φ : ClockLevel → ClockLevel) (h1 : φ 1 = 1)
      (x y : X) (T : CompactTree X) :
      (T.retimeClocks φ).sharedLevel x y = φ (T.sharedLevel x y) := by
    cases T with
    | leaf A => exact h1.symm
    | fork q cs => exact CompactForest.retime_sharedLevel φ h1 x y q cs
  termination_by structural T

  theorem CompactForest.retime_sharedLevel (φ : ClockLevel → ClockLevel) (h1 : φ 1 = 1)
      (x y : X) (q : ClockLevel) (cs : CompactForest X) :
      CompactTree.sharedLevelForest x y (φ q) (cs.retimeClocks φ) =
        φ (CompactTree.sharedLevelForest x y q cs) := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactForest.retimeClocks,CompactTree.sharedLevelForest,CompactTree.retime_labels]
      split_ifs
      · exact CompactTree.retime_sharedLevel φ h1 x y T
      · exact CompactForest.retime_sharedLevel φ h1 x y q ts
  termination_by structural cs
end

mutual
  theorem CompactTree.retime_shareLeaf (φ : ClockLevel → ClockLevel) (x y : X) (T : CompactTree X) :
      (T.retimeClocks φ).shareLeaf x y ↔ T.shareLeaf x y := by
    cases T with
    | leaf A => rfl
    | fork q cs => exact CompactForest.retime_shareLeaf φ x y cs
  termination_by structural T

  theorem CompactForest.retime_shareLeaf (φ : ClockLevel → ClockLevel) (x y : X) (cs : CompactForest X) :
      CompactTree.shareLeafForest x y (cs.retimeClocks φ) ↔ CompactTree.shareLeafForest x y cs := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      exact or_congr (CompactTree.retime_shareLeaf φ x y T) (CompactForest.retime_shareLeaf φ x y ts)
  termination_by structural cs
end

theorem PushesSignedWeights.retained_gate {φ : ClockLevel → ClockLevel} {w W : CompactWeights}
    (h : PushesSignedWeights φ w W) (a q : ClockLevel) (xs : List X) (x y : X)
    (T : CompactTree X) (f : CompactTree X → ℝ) :
    T.run w a xs (SKSharp.Scalar.retainedSplitTest q x y (fun U => f (U.retimeClocks φ))) =
      (T.retimeClocks φ).run W (φ a) xs (SKSharp.Scalar.retainedSplitTest (φ q) x y f) := by
  rw [←h.run]
  have he (U : CompactTree X) :
      SKSharp.Scalar.retainedSplitTest q x y (fun V => f (V.retimeClocks φ)) U =
      SKSharp.Scalar.retainedSplitTest (φ q) x y f (U.retimeClocks φ) := by
    simp only [SKSharp.Scalar.retainedSplitTest,CompactTree.retime_shareLeaf φ x y U,
      CompactTree.retime_sharedLevel φ h.top x y U,h.monotone.injective.eq_iff]
  rw [funext he]

theorem parisiFreeMeasure_map_clock (φ : ClockLevel → ClockLevel) (hφ : Measurable φ) (h0 : φ 0 = 0)
    (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) (hImage : μ.map φ ∈ scalarFloor s) :
    parisiFreeMeasure (μ.map φ) s = (parisiFreeMeasure μ s).map φ := by
  have he : ((μ.map φ : Paper.ParisiMeasure) : Measure Paper.Overlap) =
      ENNReal.ofReal s • Measure.dirac zeroOverlap+(parisiFreeMeasure μ s).map φ := by
    rw [ProbabilityMeasure.toMeasure_map,←root_add_parisiFreeMeasure μ s hs hμ,Measure.map_add _ _ hφ,
      Measure.map_smul _ hφ.aemeasurable,Measure.map_dirac' hφ,
      show φ zeroOverlap = zeroOverlap from h0]
  let _ : IsFiniteMeasure (ENNReal.ofReal s • Measure.dirac zeroOverlap : Measure Paper.Overlap) := by
    refine ⟨?_⟩
    simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one,ENNReal.ofReal_lt_top]
  rw [parisiFreeMeasure_eq_sub (μ.map φ) s hs hImage,he,add_comm,Measure.add_sub_cancel]

theorem PushesSignedWeights.ofNativeScalar (φ : ClockLevel → ClockLevel) (hφ : Continuous φ)
    (hm : StrictMono φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (hImage : μ.map φ ∈ scalarFloor s) :
    PushesSignedWeights φ (SKSharp.Scalar.nativeScalarWeights μ s) (SKSharp.Scalar.nativeScalarWeights (μ.map φ) s) where
  embedding := (hφ.isClosedEmbedding hm.injective).measurableEmbedding
  monotone := hm
  top := h1
  free := parisiFreeMeasure_map_clock φ hφ.measurable h0 μ s hs hμ hImage
  left := fun q => by
    change ((μ.map φ : Paper.ParisiMeasure) : Measure Paper.Overlap).real (Iio (φ q)) = _
    rw [ProbabilityMeasure.toMeasure_map,map_measureReal_apply hφ.measurable measurableSet_Iio,
      show φ ⁻¹' Iio (φ q) = Iio q from Set.ext fun r => hm.lt_iff_lt]
    rfl
  right := fun q => by
    change ((μ.map φ : Paper.ParisiMeasure) : Measure Paper.Overlap).real (Iic (φ q)) = _
    rw [ProbabilityMeasure.toMeasure_map,map_measureReal_apply hφ.measurable measurableSet_Iic,
      show φ ⁻¹' Iic (φ q) = Iic q from Set.ext fun r => hm.le_iff_le]
    rfl

end
end SKSharp.Heat
