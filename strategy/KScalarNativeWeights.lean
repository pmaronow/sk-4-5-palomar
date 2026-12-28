module
public import KScalarShapeControl
public import KCompactIntegrate
public import KEarlierGeometry

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat CompactShape

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem nativeScalarWeights_left_measurable (μ : Paper.ParisiMeasure) (s : ℝ) :
    Measurable (nativeScalarWeights μ s).left := by
  apply Monotone.measurable
  intro a b hab
  exact measureReal_mono (Iio_subset_Iio hab) (measure_ne_top _ _)

theorem nativeScalarWeights_right_measurable (μ : Paper.ParisiMeasure) (s : ℝ) :
    Measurable (nativeScalarWeights μ s).right :=
  (parisiCDF_measurable μ).comp measurable_subtype_coe

theorem nativeScalarWeights_bounded (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1) :
    (nativeScalarWeights μ s).Bounded 1 1 where
  b_nonneg := zero_le_one
  m_nonneg := zero_le_one
  left p := by
    change ‖(μ:Measure Paper.Overlap).real (Iio p)‖ ≤ 1
    rw [Real.norm_of_nonneg measureReal_nonneg,←probReal_univ (μ := (μ:Measure Paper.Overlap))]
    exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
  right p := by
    change ‖parisiCDF μ p‖ ≤ 1
    rw [Real.norm_of_nonneg (parisiCDF_nonneg μ p)]
    exact parisiCDF_le_one μ p
  free := by
    change ((parisiFreeMeasure μ s) univ).toReal ≤ 1
    rw [parisiFreeMeasure_univ,ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)]
    exact sub_le_self _ hs.1

theorem nativeScalarWeights_right_eq_ofFree (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) (q : Paper.Overlap) :
    (nativeScalarWeights μ s).right q = (CompactWeights.ofFree s (parisiFreeMeasure μ s)).right q := by
  change (μ:Measure Paper.Overlap).real (Iic q) = s+(parisiFreeMeasure μ s).real (Iic q)
  have h0 : zeroOverlap ∈ Iic q := q.property.1
  have h := congrArg (fun m : Measure Paper.Overlap => m (Iic q)) (root_add_parisiFreeMeasure μ s hs hμ)
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem h0,mul_one] at h
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),ENNReal.toReal_ofReal hs.1] at hh
  exact hh.symm

theorem nativeScalarWeights_left_eq_ofFree (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) (q : Paper.Overlap) (hq : 0 < (q:ℝ)) :
    (nativeScalarWeights μ s).left q = (CompactWeights.ofFree s (parisiFreeMeasure μ s)).left q := by
  change (μ:Measure Paper.Overlap).real (Iio q) = s+(parisiFreeMeasure μ s).real (Iio q)
  have h0 : zeroOverlap ∈ Iio q := hq
  have h := congrArg (fun m : Measure Paper.Overlap => m (Iio q)) (root_add_parisiFreeMeasure μ s hs hμ)
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem h0,mul_one] at h
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),ENNReal.toReal_ofReal hs.1] at hh
  exact hh.symm

theorem nativeFree_noAtom_of_noAtom (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) (q : Paper.Overlap) (hq : (μ:Measure Paper.Overlap) {q} = 0) :
    parisiFreeMeasure μ s {q} = 0 := by
  have hh : parisiFreeMeasure μ s ≤ (μ:Measure Paper.Overlap) := by
    rw [parisiFreeMeasure_eq_sub μ s hs hμ]
    exact Measure.sub_le
  exact le_antisymm ((hh {q}).trans_eq hq) zero_le

theorem scalarPair_oneMark_const (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) (z q : Paper.Overlap) (hzq : z < q) (o p x : X) :
    CompactTree.choose (nativeScalarWeights μ s) x z (scalarPairTree o p q) (fun _ => 1) = parisiCDF μ z := by
  let w := nativeScalarWeights μ s
  have hL : w.left q = (μ:Measure Paper.Overlap).real (Iio q) := rfl
  have hR : w.right q = parisiCDF μ q := rfl
  have hm : (∫ r in Ioo z q, (1:ℝ) ∂w.free) =
      (μ:Measure Paper.Overlap).real (Iio q)-parisiCDF μ z := by
    change (∫ r, (1:ℝ) ∂(parisiFreeMeasure μ s).restrict (Ioo z q)) = _
    rw [nativeFree_restrict_eq μ s hs hμ measurableSet_Ioo (fun h => (not_lt_of_ge z.property.1) h.1),
      integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
    have he : Ioo z q = Iio q \ Iic z := by
      ext u
      simp
    have hsub : Iic z ⊆ Iio q := fun u hu => (show u ≤ z from hu).trans_lt hzq
    rw [he,measureReal_sdiff (μ := (μ:Measure Paper.Overlap)) hsub measurableSet_Iic (measure_ne_top _ _)]
    rfl
  rw [choose_binary_split]
  simp only [binaryLateChoice,scalarTwig_oneMark_const μ s hs hμ]
  change parisiCDF μ q+parisiCDF μ q+(w.left q-2*w.right q)*1-
    (∫ r in Ioo z q, (1:ℝ) ∂w.free) = _
  rw [hm,hL,hR]
  ring

end
end SKSharp.Scalar
