module
public import KScalarAtomCDF

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

private theorem scalarMag_slice_atom (β : ℝ) (μ : Paper.ParisiMeasure) (q : Paper.Overlap) :
    Continuous (scalarMagnetization β μ q) :=
  (continuous_scalarMagnetization β μ).comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 950000 in

theorem scalarPair_oneMark_atom (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a c : Paper.Overlap) (hac : a < c)
    (hCDF : ∀ t ∈ Ioo (a:ℝ) (c:ℝ), ContinuousAt (parisiCDF μ) t)
    (o p z : X) (x : ℝ) :
    CompactTree.choose (nativeScalarWeights μ s) z a (scalarPairTree o p c) (fun T => scalarTreeValue β μ a T x) =
      conditionalDerivative β μ gradientSquare a c x+
        parisiCDF μ a*scalarMagnetization β μ a x*conditionalMoment β μ gradientSquare a c x := by
  let w := nativeScalarWeights μ s
  let M := scalarMagnetization β μ c
  let H (y : ℝ) := parisiHessian β μ (c,y)
  let F (y : ℝ) := (H y+parisiCDF μ c*M y^2)*M y
  let f (T : CompactTree X) := scalarTreeValue β μ a T x
  let base := scalarPairTree o p c
  have hchoice (l : X) : CompactTree.choose w z c (.twig l) (fun T =>
      compactTransition β μ a c (fun y => scalarTreeValue β μ c T y*M y) x) =
        compactTransition β μ a c F x := scalarTwig_choice_transition β hβ μ s hs hμ a c x l z
  have h₁ (T : CompactTree X) : f (.fork c (.cons T (.cons (.twig p) .nil))) =
      compactTransition β μ a c (fun y => scalarTreeValue β μ c T y*M y) x := by
    simp only [f,scalarTreeValue,max_eq_right hac.le,scalarForestValue,scalarTreeValue_twig,mul_one,M]
  have h₂ (T : CompactTree X) : f (.fork c (.cons (.twig o) (.cons T .nil))) =
      compactTransition β μ a c (fun y => scalarTreeValue β μ c T y*M y) x := by
    simp only [f,scalarTreeValue,max_eq_right hac.le,scalarForestValue,scalarTreeValue_twig,mul_one,M]
    congr 1
    funext y
    exact mul_comm _ _
  have h₃ : f (.fork c (.cons (.twig z) (.cons (.twig o) (.cons (.twig p) .nil)))) =
      compactTransition β μ a c (fun y => M y^3) x := by
    simp only [f,scalarTreeValue,max_eq_right hac.le,scalarForestValue,scalarTreeValue_twig,mul_one,M]
    congr 1
    funext y
    ring
  have h₄ (r : Paper.Overlap) (hr : r ∈ Ioo a c) :
      f (CompactTree.branchAt r z base) = pairMarkMoment β μ a c r x := by
    change compactTransition β μ a r (scalarForestValue β μ (max a r) (.cons base (.cons (.twig z) .nil))) x = _
    simp only [pairMarkMoment,max_eq_right hr.1.le,scalarForestValue,scalarTreeValue_twig,mul_one,base,
      scalarTreeValue_pair β μ r c hr.2.le]
    congr 1
    funext y
    exact mul_comm _ _
  have h0 : zeroOverlap ∉ Ioo a c := fun h => (not_lt_of_ge a.property.1) h.1
  let ν := (μ : Measure Paper.Overlap)
  let P (r : Paper.Overlap) := pairMarkMoment β μ a c r x
  let Q := compactTransition β μ a c (fun y => M y^3) x
  have hB (r : Paper.Overlap) (y : ℝ) :
      ‖scalarMagnetization β μ r y*conditionalMoment β μ gradientSquare r c y‖ ≤
        uniformPolynomialMomentBound β gradientSquare := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (scalarMagnetization_bound β μ r y)).trans
      (conditionalMoment_bound β μ gradientSquare r c y)
  have hPm : Measurable P := by
    have hPay : Continuous (Function.uncurry (fun r y =>
        scalarMagnetization β μ r y*conditionalMoment β μ gradientSquare r c y)) := by
      change Continuous (fun v : Paper.Overlap×ℝ =>
        scalarMagnetization β μ v.1 v.2*conditionalMoment β μ gradientSquare v.1 c v.2)
      have hArg : Continuous (fun v : Paper.Overlap×ℝ => (v.1,c,v.2)) :=
        continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
      have hc : Continuous (fun v : Paper.Overlap×ℝ => conditionalMoment β μ gradientSquare v.1 c v.2) := by
        simpa only [Function.comp_def] using (continuous_conditionalMoment β μ gradientSquare).comp hArg
      exact (continuous_scalarMagnetization β μ).mul hc
    exact (continuous_compactTransition_family β (fun _ => μ) continuous_const
      (fun _ => a) id continuous_const continuous_id (fun _ => x) continuous_const
      (fun r y => scalarMagnetization β μ r y*conditionalMoment β μ gradientSquare r c y) hPay hB).measurable
  have hPi : Integrable P ν := (integrable_const (uniformPolynomialMomentBound β gradientSquare)).mono'
    hPm.aestronglyMeasurable (.of_forall fun r => compactTransition_bound β μ a r (hB r) x)
  have hP : P c = Q := by
    unfold P Q pairMarkMoment
    simp only [conditionalMoment_gradientSquare_self β hβ μ]
    congr 1
    funext y
    unfold M
    ring
  have he : (∫ r in Ioo a c, f (CompactTree.branchAt r z base) ∂w.free) =
      (∫ r in Ioc a c, P r ∂ν)-ν.real {c}*Q := by
    rw [setIntegral_congr_fun measurableSet_Ioo h₄]
    change (∫ r, P r ∂(parisiFreeMeasure μ s).restrict (Ioo a c)) = _
    rw [nativeFree_restrict_eq μ s hs hμ measurableSet_Ioo h0,scalar_setIntegral_Ioc_split_end ν a c hac P hPi,hP]
    ring
  have hleft : w.left c = parisiCDF μ c-ν.real {c} := by
    linear_combination nativeScalarWeights_left_add_atom μ s c
  have hright : w.right c = parisiCDF μ c := rfl
  have h := scalarPairNode_balance β hβ μ a c hac.le x hCDF
  have hp (y : ℝ) : (2:ℝ)*F y = 2*M y*H y+(2*parisiCDF μ c)*M y^3 := by
    unfold F; ring
  have hHM : Continuous (fun y => 2*M y*H y) := by
    have hh : Continuous H := (continuous_parisiHessian_all β μ).comp (continuous_const.prodMk continuous_id)
    exact ((scalarMag_slice_atom β μ c).const_mul (2:ℝ)).mul hh
  have hHMb (y : ℝ) : ‖2*M y*H y‖ ≤ 2 := by
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact ((mul_le_of_le_one_right (mul_nonneg (by norm_num) (norm_nonneg _))
      (norm_parisiHessian_le_one_all β μ _)).trans
      ((mul_le_mul_of_nonneg_left (scalarMagnetization_bound β μ c y) (by norm_num)).trans_eq (mul_one _)))
  have hM3 : Continuous (fun y => M y^3) := (scalarMag_slice_atom β μ c).pow 3
  have hM3b (y : ℝ) : ‖M y^3‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (scalarMagnetization_bound β μ c y)
  have hA3b (y : ℝ) : ‖(2*parisiCDF μ c)*M y^3‖ ≤ 2*parisiCDF μ c := by
    have hn : 0 ≤ 2*parisiCDF μ c := mul_nonneg (by norm_num) (parisiCDF_nonneg μ c)
    rw [norm_mul,Real.norm_of_nonneg hn]
    exact mul_le_of_le_one_right hn (hM3b y)
  have hA3 : Continuous (fun y => (2*parisiCDF μ c)*M y^3) := hM3.const_mul _
  have het : 2*compactTransition β μ a c F x =
      compactTransition β μ a c (fun y => 2*M y*H y) x+
      2*parisiCDF μ c*compactTransition β μ a c (fun y => M y^3) x := by
    rw [←compactTransition_mulConst,funext hp,compactTransition_add β μ a c hHM.measurable
      hA3.measurable hHMb hA3b,compactTransition_mulConst]
  change CompactTree.choose w z a base f = _
  unfold base scalarPairTree
  simp only [CompactTree.choose,CompactTree.chooseChildren,CompactForest.length,Nat.cast_succ,Nat.cast_zero,
    zero_add,add_zero,h₁,h₂,h₃,hchoice,hleft,hright]
  change compactTransition β μ a c F x+compactTransition β μ a c F x+
    (parisiCDF μ c-ν.real {c}-(1+1)*parisiCDF μ c)*compactTransition β μ a c (fun y => M y^3) x-
      (∫ r in Ioo a c, f (CompactTree.branchAt r z base) ∂w.free) = _
  rw [he]
  change _ = compactTransition β μ a c (fun y => 2*M y*H y) x+
      parisiCDF μ c*Q-(∫ b in Ioc a c, P b ∂ν) at h
  change 2*compactTransition β μ a c F x = _+2*parisiCDF μ c*Q at het
  change compactTransition β μ a c F x+compactTransition β μ a c F x+
    (parisiCDF μ c-ν.real {c}-(1+1)*parisiCDF μ c)*Q-
      ((∫ b in Ioc a c,P b ∂ν)-ν.real {c}*Q) = _
  linear_combination het-h

end
end SKSharp.Scalar
