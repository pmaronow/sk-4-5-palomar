module
public import KLaterRootTwig

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

private theorem freeMass_Ioc_one (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) (q : Paper.Overlap) :
    (parisiFreeMeasure μ s).real (Ioc q 1) = 1-parisiCDF μ q := by
  have he : Ioc q (1:Paper.Overlap) = Ioi q := Set.ext fun u =>
    ⟨And.left,fun hu => ⟨hu,u.property.2⟩⟩
  have hh := nativeFree_restrict_eq μ s hs hμ measurableSet_Ioi
    (show zeroOverlap ∉ Ioi q from not_lt_of_ge q.property.1)
  rw [he,←measureReal_restrict_apply_univ,hh,measureReal_restrict_apply_univ,
    ←compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ]
  rfl

private theorem freeMass_Ioo (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) (q z : Paper.Overlap) (hqz : q < z) :
    (parisiFreeMeasure μ s).real (Ioo q z) = (nativeScalarWeights μ s).left z-parisiCDF μ q := by
  rw [←measureReal_restrict_apply_univ,nativeFree_restrict_eq μ s hs hμ measurableSet_Ioo
    (fun h => (not_lt_of_ge q.property.1) h.1),measureReal_restrict_apply_univ]
  have he : Ioo q z = Iio z \ Iic q := by
    ext u
    simp
  have hsub : Iic q ⊆ Iio z := fun u hu => (show u ≤ q from hu).trans_lt hqz
  rw [he,measureReal_sdiff (μ := (μ:Measure Paper.Overlap)) hsub measurableSet_Iic (measure_ne_top _ _)]
  rfl

private theorem laterTwigDensity_const (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) (q z : Paper.Overlap) (hqz : q < z) (o x y : X) :
    laterTwigDensity (nativeScalarWeights μ s) q z o x y (fun _ => 1) = -parisiCDF μ q := by
  simp only [laterTwigDensity,setIntegral_const,smul_eq_mul,mul_one]
  change -2+2*(parisiFreeMeasure μ s).real (Ioc z 1)-
    ((nativeScalarWeights μ s).left z-2*(nativeScalarWeights μ s).right z)+
    (parisiFreeMeasure μ s).real (Ioo q z) = _
  rw [freeMass_Ioc_one μ s hs hμ z,freeMass_Ioo μ s hs hμ q z hqz]
  change -2+2*(1-parisiCDF μ z)-((nativeScalarWeights μ s).left z-2*parisiCDF μ z)+
    ((nativeScalarWeights μ s).left z-parisiCDF μ q) = _
  ring

theorem laterRootTwig_const (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) (q : Paper.Overlap) (left : Bool)
    (o other x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hyo : y ≠ o) (hxother : x ≠ other) (hyother : y ≠ other)
    (W : Paper.Overlap → ℝ) (hW : Measurable W) {B : ℝ} (hB : 0 ≤ B) (hWb : ∀ z, ‖W z‖ ≤ B) :
    CompactTree.run (nativeScalarWeights μ s) q [x,y] (.twig o)
      (fun T => laterSplitTest q x y W (fun _ => 1) (wrapScalarTwig left q other T)) =
      ∫ z in Ioc q 1, W z*(-parisiCDF μ q) ∂parisiFreeMeasure μ s := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  have hc (T : CompactTree X) (hT : T.labels = y ::ₘ x ::ₘ o ::ₘ 0) :
      laterSplitTest q x y W (fun _ => 1) (wrapScalarTwig left q other T) =
        laterSplitTest q x y W (fun _ => 1) T := by
    have hTx : x ∈ T.labels := by rw [hT]; simp
    have hTy : y ∈ T.labels := by rw [hT]; simp
    unfold laterSplitTest
    rw [laterSplit_wrap_level left q other x y hxother hyother T hTx hTy,
      laterSplit_wrap_leaf left q other x y hxother T]
  rw [CompactTree.runTwoTwig_congr_on_labels w q o x y _ _ hc]
  rw [(run_later_twig_reassembled w (nativeScalarWeights_bounded μ s hs)
    (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s) q o x y hxy hxo hyo
      W hW hB hWb (fun _ => 1) (fun _ => measurable_const) zero_le_one
      (fun _ => by simp) (fun _ _ => rfl) (fun _ _ _ _ => rfl)).1]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  dsimp only [w]
  rw [laterTwigDensity_const μ s hs hμ q z hz.1 o x y]

theorem laterBinary_const (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) (q : Paper.Overlap) (hq : (μ:Measure Paper.Overlap) {q} = 0)
    (o p x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p) (hyo : y ≠ o) (hyp : y ≠ p)
    (W : Paper.Overlap → ℝ) (hW : Measurable W) {B : ℝ} (hB : 0 ≤ B) (hWb : ∀ z, ‖W z‖ ≤ B) :
    CompactTree.run (nativeScalarWeights μ s) 0 [x,y] (scalarPairTree o p q)
      (laterSplitTest q x y W (fun _ => 1)) =
      ∫ z in Ioc q 1, W z*(-parisiCDF μ q+(parisiFreeMeasure μ s).real (Ioo 0 q)) ∂parisiFreeMeasure μ s := by
  let w := nativeScalarWeights μ s
  let η := parisiFreeMeasure μ s
  rw [run_later_binary_raw w 0 q o p x y hxy hxo hxp hyo hyp W (fun _ => 1)]
  change CompactTree.run w q [x,y] (.twig o)
      (fun U => laterSplitTest q x y W (fun _ => 1) (wrapScalarTwig true q p U))+
    CompactTree.run w q [x,y] (.twig p)
      (fun U => laterSplitTest q x y W (fun _ => 1) (wrapScalarTwig false q o U))-
    (w.left q-2*w.right q)*(∫ z in Ioc q 1, W z*1 ∂η)+
    (∫ _ in Ioo 0 q, ∫ z in Ioc q 1, W z*1 ∂η ∂η) = _
  rw [laterRootTwig_const μ s hs hμ q true o p x y hxy hxo hyo hxp hyp W hW hB hWb,
    laterRootTwig_const μ s hs hμ q false p o x y hxy hxp hyp hxo hyo W hW hB hWb,
    nativeScalarWeights_left_eq_right μ s q hq]
  simp only [mul_one,setIntegral_const,smul_eq_mul]
  change _+_-(parisiCDF μ q-2*parisiCDF μ q)*_+_ = _
  simp_rw [mul_comm (W _),integral_const_mul]
  ring

end
end SKSharp.Scalar
