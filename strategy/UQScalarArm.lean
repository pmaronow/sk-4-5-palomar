module
public import KScalarMaskCross
public import ShortThermalScalarBracket

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat SKSharp.Scalar
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

private theorem exteriorTwig_firstLeaf_value {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure)
    (q : ClockLevel) (keep : X → Bool) {old x : X}
    (hOld : keep old = false) (hx : keep x = true) :
    maskedScalarTree β μ q keep (.leaf (x ::ₘ old ::ₘ 0)) = scalarMagnetization β μ q := by
  have h : selectTreeMarks keep (.leaf (x ::ₘ old ::ₘ 0)) = .twig x := by
    simp only [selectTreeMarks,Multiset.filter_cons,hx,ite_true,hOld,Bool.false_eq_true,ite_false,
      Multiset.filter_zero,CompactTree.twig]
    simp
  funext v
  rw [maskedScalarTree,h,scalarTreeValue_twig]

private theorem exteriorTwig_firstBirth_value {X : Type} (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {q z : ClockLevel} (hqz : q ≤ z) (keep : X → Bool) {old x : X}
    (hOld : keep old = false) (hx : keep x = true) :
    maskedScalarTree β μ q keep (CompactTree.branchAt z x (.twig old)) =
      scalarMagnetization β μ q := by
  ext v
  change compactTransition β μ q z
    (maskedScalarForest β μ (max q z) keep (.cons (.twig old) (.cons (.twig x) .nil))) v = _
  have h := compactTransition_magnetization β hβ μ q z hqz v
  change compactTransition β μ q z (scalarMagnetization β μ z) v = _ at h
  convert h using 2
  ext y
  rw [max_eq_right hqz]
  change scalarTreeValue β μ z (selectTreeMarks keep (.twig old)) y *
    (scalarTreeValue β μ z (selectTreeMarks keep (.twig x)) y*1) = _
  rw [selectTwig_of_ignored keep old hOld,selectTwig_of_kept keep x hx,scalarTreeValue_twig]
  simp [scalarTreeValue]

private theorem exteriorTwig_secondChoice_of_value {X : Type}
    (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel) (keep : X → Bool)
    (T : CompactTree X) (hT : CompactTree.orderedForest q (.cons T .nil)) {y : X} (hy : keep y = true)
    (hValue : maskedScalarTree β μ q keep T = scalarMagnetization β μ q) (v : ℝ) :
    T.choose (nativeScalarWeights μ s) y q (fun U => maskedScalarTree β μ q keep U v) =
      parisiHessian β μ (q,v)+parisiCDF μ q*scalarMagnetization β μ q v^2 := by
  rw [maskedTree_kept_oneMark_all β hβ μ s hs hμ q keep T hT y hy v]
  have hDerivative := (scalarTreePayoffJet β hβ μ q (selectTreeMarks keep T)).hasFirst v
  change HasDerivAt (maskedScalarTree β μ q keep T) _ v at hDerivative
  rw [hValue] at hDerivative
  have he := hDerivative.unique ((magnetizationPayoffJet β μ q).hasFirst v)
  change (scalarTreePayoffJet β hβ μ q (selectTreeMarks keep T)).first v =
    parisiHessian β μ (q,v) at he
  rw [hValue,he,pow_two,mul_assoc]

set_option maxHeartbeats 1150000 in

theorem exteriorTwig_two_choices {X : Type} (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel) (keep : X → Bool)
    (old x y : X) (hOld : keep old = false) (hx : keep x = true) (hy : keep y = true) (v : ℝ) :
    let a := parisiCDF μ q
    let m := scalarMagnetization β μ q v
    CompactTree.run (nativeScalarWeights μ s) q [x,y] (.twig old)
      (fun U => maskedScalarTree β μ q keep U v) =
        a*parisiHessian β μ (q,v)+a^2*m^2 := by
  intro a m
  let w := nativeScalarWeights μ s
  let f (U : CompactTree X) := maskedScalarTree β μ q keep U v
  let H := parisiHessian β μ (q,v)+a*m^2
  have hLeaf : CompactTree.choose w y q (.leaf (x ::ₘ old ::ₘ 0)) f = H := by
    apply exteriorTwig_secondChoice_of_value β hβ μ s hs hμ q keep _ _ hy _
    · simp [CompactTree.orderedForest,CompactTree.orderedForks]
    · exact exteriorTwig_firstLeaf_value β μ q keep hOld hx
  have hBirth (z : ClockLevel) (hz : z ∈ Ioc q 1) :
      CompactTree.choose w y q (CompactTree.branchAt z x (.twig old)) f = H := by
    apply exteriorTwig_secondChoice_of_value β hβ μ s hs hμ q keep _ _ hy _
    · refine ⟨?_,?_,trivial⟩
      · intro t cs h
        cases h
        exact hz.1
      · simp [CompactTree.branchAt,CompactTree.twig,CompactTree.orderedForks,CompactTree.orderedForest]
    · exact exteriorTwig_firstBirth_value β hβ μ hz.1.le keep hOld hx
  change (CompactTree.twig old).choose w x q (fun U => U.choose w y q f) = _
  rw [CompactTree.twig,CompactTree.choose,hLeaf]
  change H-(∫ z in Ioc q 1, (CompactTree.branchAt z x (.twig old)).choose w y q f ∂w.free) = _
  rw [setIntegral_congr_fun measurableSet_Ioc hBirth]
  have hm := scalarTwig_oneMark_const μ s hs hμ q old x
  change (CompactTree.twig old).choose w x q (fun _ => (1:ℝ)) = a at hm
  rw [CompactTree.twig,CompactTree.choose,integral_const,smul_eq_mul,mul_one] at hm
  rw [integral_const,smul_eq_mul]
  calc
    _ = (1-(w.free.restrict (Ioc q 1)).real univ)*H := by ring
    _ = a*H := by rw [hm]
    _ = _ := by unfold H; ring

theorem exteriorTwig_two_choices_between {X : Type}
    (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel) (keep : X → Bool)
    (old x y : X) (hOld : keep old = false) (hx : keep x = true) (hy : keep y = true) (v : ℝ) :
    CompactTree.run (nativeScalarWeights μ s) q [x,y] (.twig old)
      (fun U => maskedScalarTree β μ q keep U v) ∈ Icc 0 (parisiCDF μ q) := by
  rw [exteriorTwig_two_choices β hβ μ s hs hμ q keep old x y hOld hx hy v]
  let a := parisiCDF μ q
  let V (z : ClockLevel) := SKSharp.Thermal.scalarFutureVariance β μ q z v
  let ν := (μ : Measure ClockLevel).restrict (Ioi q)
  have ha : 0 ≤ a := Paper.parisiCDF_nonneg μ q
  have hV : ∀ᵐ z ∂ν, V z ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioi).mono fun z hz => SKSharp.Thermal.scalarFutureVariance_between β μ hz.le v
  have hMeas : Measurable V := by
    unfold V SKSharp.Thermal.scalarFutureVariance
    exact ((continuous_conditionalMoment β μ _).comp
      (show Continuous (fun z : ClockLevel => (q,z,v)) by fun_prop)).measurable
  have hI : Integrable V ν := by
    apply Integrable.of_bound hMeas.aestronglyMeasurable 1
    filter_upwards [hV] with z hz
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2
  have hlower : 0 ≤ ∫ z, V z ∂ν := integral_nonneg_of_ae (hV.mono fun _ hz => hz.1)
  have hUpper : (∫ z, V z ∂ν) ≤ 1 := by
    refine (integral_mono_ae hI (integrable_const 1) (hV.mono fun _ hz => hz.2)).trans ?_
    rw [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq (probReal_univ)
  have H := SKSharp.Thermal.scalar_hessian_future_identity β hβ μ q v
  change parisiHessian β μ (q,v) =
    1-a*scalarMagnetization β μ q v^2-(∫ z,V z ∂ν) at H
  change a*parisiHessian β μ (q,v)+a^2*scalarMagnetization β μ q v^2 ∈ Icc 0 a
  rw [H,show a*(1-a*scalarMagnetization β μ q v^2-(∫ z,V z ∂ν))+
    a^2*scalarMagnetization β μ q v^2 = a*(1-(∫ z,V z ∂ν)) by ring]
  exact ⟨mul_nonneg ha (sub_nonneg.2 hUpper),mul_le_of_le_one_right ha (sub_le_self _ hlower)⟩

end
end SKSharp.UpperFlank
