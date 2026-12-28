module
public import KScalarTreeMark
public import KScalarNodeBalance

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

private theorem scalarMag_slice (β : ℝ) (μ : Paper.ParisiMeasure) (q : Paper.Overlap) :
    Continuous (scalarMagnetization β μ q) := by
  have h : Continuous (fun y : ℝ => (q,y)) := by fun_prop
  exact (continuous_scalarMagnetization β μ).comp h

private theorem conditionalMoment_slice (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a b : Paper.Overlap) : Continuous (conditionalMoment β μ P a b) := by
  have h : Continuous (fun y : ℝ => (a,b,y)) := by fun_prop
  simpa only [Function.comp_def] using (continuous_conditionalMoment β μ P).comp h

set_option maxHeartbeats 900000 in

theorem scalarTwig_choice_transition (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a c : Paper.Overlap) (x : ℝ)
    (o z : X) :
    CompactTree.choose (nativeScalarWeights μ s) z c (.twig o) (fun T =>
      compactTransition β μ a c (fun y => scalarTreeValue β μ c T y*scalarMagnetization β μ c y) x) =
    compactTransition β μ a c (fun y =>
      (parisiHessian β μ (c,y)+parisiCDF μ c*scalarMagnetization β μ c y^2)*scalarMagnetization β μ c y) x := by
  let η := parisiFreeMeasure μ s
  let ν := η.restrict (Ioc c 1)
  let M := scalarMagnetization β μ c
  let L (t : Paper.Overlap) (y : ℝ) := conditionalMoment β μ gradientSquare c t y
  let F (t : Paper.Overlap) (y : ℝ) := L t y*M y
  let B := uniformPolynomialMomentBound β gradientSquare
  have hL : Continuous (Function.uncurry L) := by
    have h : Continuous (fun p : Paper.Overlap×ℝ => (c,p.1,p.2)) := by fun_prop
    simpa only [L,Function.uncurry_def,Function.comp_def] using (continuous_conditionalMoment β μ gradientSquare).comp h
  have hF : Continuous (Function.uncurry F) := by
    have he : Function.uncurry F = (Function.uncurry L)*(fun p => M p.2) := rfl
    rw [he]
    exact hL.mul ((scalarMag_slice β μ c).comp continuous_snd)
  have hFB (t : Paper.Overlap) (y : ℝ) : ‖F t y‖ ≤ B := by
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (scalarMagnetization_bound β μ c y)).trans
      (conditionalMoment_bound β μ gradientSquare c t y)
  have hν : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (η.restrict (Ioc c 1)))
  have hB (y : ℝ) : ‖∫ t, F t y ∂ν‖ ≤ B*ν.real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun t => hFB t y)
  have hFm : Measurable (fun y => ∫ t, F t y ∂ν) := by
    have h : Measurable (fun p : ℝ×Paper.Overlap => F p.2 p.1) := by
      simpa only [Function.comp_def,Function.uncurry_def,Prod.swap] using
        hF.measurable.comp (measurable_swap : Measurable (Prod.swap : ℝ×Paper.Overlap → Paper.Overlap×ℝ))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hI : (∫ t in Ioc c 1, compactTransition β μ a c (fun y =>
        scalarTreeValue β μ c (CompactTree.branchAt t z (.leaf (o ::ₘ 0))) y*M y) x ∂η) =
      compactTransition β μ a c (fun y => ∫ t, F t y ∂ν) x := by
    rw [compactTransition_integral ν β μ a c F hF.measurable hFB]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hg (y : ℝ) : scalarTreeValue β μ c (CompactTree.branchAt t z (.leaf (o ::ₘ 0))) y*M y = F t y := by
      rw [show CompactTree.branchAt t z (.leaf (o ::ₘ 0)) = scalarPairTree o z t from rfl,
        scalarTreeValue_pair β μ c t ht.1.le]
    dsimp only
    rw [funext hg]
  have hPoint (y : ℝ) : M y-(∫ t, F t y ∂ν) =
      (parisiHessian β μ (c,y)+parisiCDF μ c*M y^2)*M y := by
    have h' : (∫ t, F t y ∂ν) = M y*(∫ t, L t y ∂ν) := by
      simp only [F,integral_mul_const,mul_comm]
    rw [h']
    have hT := scalarTwig_oneMark β hβ μ s hs hμ c o z y
    simp only [CompactTree.twig,CompactTree.choose,scalarTreeValue_twoMarks] at hT
    change 1-(∫ t in Ioc c 1, scalarTreeValue β μ c
      (CompactTree.branchAt t z (.leaf (o ::ₘ 0))) y ∂η) = parisiHessian β μ (c,y)+parisiCDF μ c*M y^2 at hT
    have he : (∫ t in Ioc c 1, scalarTreeValue β μ c (CompactTree.branchAt t z (.leaf (o ::ₘ 0))) y ∂η) =
       ∫ t, L t y ∂ν := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact scalarTreeValue_pair β μ c t ht.1.le o z y
    rw [he] at hT
    linear_combination M y*hT
  simp only [CompactTree.twig,CompactTree.choose,scalarTreeValue_twoMarks,one_mul]
  change compactTransition β μ a c M x -
    (∫ t in Ioc c 1, compactTransition β μ a c (fun y =>
      scalarTreeValue β μ c (CompactTree.branchAt t z (.leaf (o ::ₘ 0))) y*M y) x ∂η) = _
  rw [hI,←compactTransition_sub β μ a c (scalarMag_slice β μ c).measurable hFm
    (scalarMagnetization_bound β μ c) hB,funext hPoint]

theorem scalarPair_oneMark (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a c : Paper.Overlap) (hac : a ≤ c)
    (hCDF : ∀ t ∈ Ioo (a:ℝ) (c:ℝ), ContinuousAt (parisiCDF μ) t)
    (hc : (μ:Measure Paper.Overlap) {c} = 0) (o p z : X) (x : ℝ) :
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
    simp only [f,scalarTreeValue,max_eq_right hac,scalarForestValue,scalarTreeValue_twig,mul_one,M]
  have h₂ (T : CompactTree X) : f (.fork c (.cons (.twig o) (.cons T .nil))) =
      compactTransition β μ a c (fun y => scalarTreeValue β μ c T y*M y) x := by
    simp only [f,scalarTreeValue,max_eq_right hac,scalarForestValue,scalarTreeValue_twig,mul_one,M]
    congr 1
    funext y
    exact mul_comm _ _
  have h₃ : f (.fork c (.cons (.twig z) (.cons (.twig o) (.cons (.twig p) .nil)))) =
      compactTransition β μ a c (fun y => M y^3) x := by
    simp only [f,scalarTreeValue,max_eq_right hac,scalarForestValue,scalarTreeValue_twig,mul_one,M]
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
  have he : (∫ r in Ioo a c, f (CompactTree.branchAt r z base) ∂w.free) =
      ∫ r in Ioc a c, pairMarkMoment β μ a c r x ∂(μ:Measure Paper.Overlap) := by
    rw [setIntegral_congr_fun measurableSet_Ioo h₄]
    change (∫ r, pairMarkMoment β μ a c r x ∂(parisiFreeMeasure μ s).restrict (Ioo a c)) = _
    rw [nativeFree_restrict_eq μ s hs hμ measurableSet_Ioo h0]
    have hh : Ioo a c =ᵐ[(μ:Measure Paper.Overlap)] Ioc a c := by
      have hne : ∀ᵐ r : Paper.Overlap ∂(μ:Measure Paper.Overlap), r ≠ c := by
        rw [ae_iff]
        simpa only [not_not,Set.ofPred_eq_eq_singleton] using hc
      filter_upwards [hne] with r hrc
      apply propext
      change (a < r ∧ r < c) ↔ (a < r ∧ r ≤ c)
      exact and_congr_right fun _ => ⟨le_of_lt,fun h => lt_of_le_of_ne h hrc⟩
    rw [Measure.restrict_congr_set hh]
  have hleft : w.left c = parisiCDF μ c := nativeScalarWeights_left_eq_right μ s c hc
  have hright : w.right c = parisiCDF μ c := rfl
  have h := scalarPairNode_balance β hβ μ a c hac x hCDF
  have hp (y : ℝ) : (2:ℝ)*F y = 2*M y*H y+(2*parisiCDF μ c)*M y^3 := by
    unfold F; ring
  have hHM : Continuous (fun y => 2*M y*H y) := by
    have hh : Continuous H := (continuous_parisiHessian_all β μ).comp (continuous_const.prodMk continuous_id)
    exact ((scalarMag_slice β μ c).const_mul (2:ℝ)).mul hh
  have hHMb (y : ℝ) : ‖2*M y*H y‖ ≤ 2 := by
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact ((mul_le_of_le_one_right (mul_nonneg (by norm_num) (norm_nonneg _))
      (norm_parisiHessian_le_one_all β μ _)).trans
      ((mul_le_mul_of_nonneg_left (scalarMagnetization_bound β μ c y) (by norm_num)).trans_eq (mul_one _)))
  have hM3 : Continuous (fun y => M y^3) := (scalarMag_slice β μ c).pow 3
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
    (parisiCDF μ c-(1+1)*parisiCDF μ c)*compactTransition β μ a c (fun y => M y^3) x-
      (∫ r in Ioo a c, f (CompactTree.branchAt r z base) ∂w.free) = _
  rw [he]
  change _ = compactTransition β μ a c (fun y => 2*M y*H y) x+
      parisiCDF μ c*compactTransition β μ a c (fun y => M y^3) x-
        (∫ b in Ioc a c, pairMarkMoment β μ a c b x ∂(μ:Measure Paper.Overlap)) at h
  linear_combination het-h

end
end SKSharp.Scalar
