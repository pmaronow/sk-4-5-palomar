module
public import KKernelTime
public import FRSB.MomentRegularity

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup MvPolynomial
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem hasDerivAt_kernelSample_end (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (ω : Paper.BrownianSample) {l y : ℝ} (hl : 0 ≤ l) (hy : y ∈ Ioo l 1) :
    HasDerivAt (fun t => kernelSample β μ gradientSquare l t ω)
      (β^2*kernelSample β μ hessianSquare l y ω) y := by
  have hc : Continuous (fun t => β^2*kernelSample β μ hessianSquare l t ω) := by
    have h := (continuous_kernelSample β hβ μ hessianSquare ω).comp
      (show Continuous (fun t : ℝ => (l,t)) by fun_prop)
    exact h.const_mul _
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable l y)
    hc.measurable.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (kernelSample β μ gradientSquare l l ω)
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
  have he := kernelSample_end_increment β hβ μ ω hl le_rfl ht.1.le ht.2.le
  change kernelSample β μ gradientSquare l t ω = _
  linarith only [he]

private theorem productExpectation_square_deriv (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) {l y : ℝ} (hl : 0 ≤ l) (hy : y ∈ Ioo l 1) :
    HasDerivAt (fun t => kernelSampleProduct β μ gradientSquare gradientSquare l t t)
      (2*β^2*kernelSampleProduct β μ gradientSquare hessianSquare l y y) y := by
  let U (t : ℝ) (ω : Paper.BrownianSample) := kernelSample β μ gradientSquare l t ω
  let Z (t : ℝ) (ω : Paper.BrownianSample) := kernelSample β μ hessianSquare l t ω
  let B := kernelBound β gradientSquare
  obtain ⟨K,hK⟩ := kernelSample_end_lip β hβ gradientSquare
  let L := 2*K*B
  have hL : 0 ≤ L := by unfold L; exact mul_nonneg (by positivity) (kernelBound_nonneg β _)
  let V (t : ℝ) (ω : Paper.BrownianSample) := U t ω ^ 2
  let V₁ (ω : Paper.BrownianSample) := 2*β^2*(U y ω*Z y ω)
  have hm (t : ℝ) : Measurable (V t) := (measurable_kernelSample β hβ μ _ l t).pow_const 2
  have hb (t : ℝ) (ω : Paper.BrownianSample) : ‖U t ω‖ ≤ B := kernelSample_bound β μ _ l t ω
  have hi : Integrable (V y) canonicalBrownianMeasure :=
    (integrable_const (B^2)).mono' (hm y).aestronglyMeasurable (.of_forall fun ω => by
      rw [show V y ω = U y ω ^ 2 from rfl,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb y ω) _)
  have hv₁ : Measurable V₁ := measurable_const.mul ((measurable_kernelSample β hβ μ _ l y).mul
    (measurable_kernelSample β hβ μ _ l y))
  have hlip (ω : Paper.BrownianSample) : LipschitzOnWith (Real.nnabs L) (fun t => V t ω) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t _ u _
    rw [dist_eq_norm,Real.coe_nnabs,abs_of_nonneg hL]
    change ‖U t ω ^ 2 - U u ω ^ 2‖ ≤ L*dist t u
    rw [sq_sub_sq,norm_mul,mul_comm]
    have hh := (hK μ l ω).dist_le_mul t u
    rw [dist_eq_norm] at hh
    calc
      _ ≤ (K:ℝ)*dist t u*(B+B) :=
        mul_le_mul hh ((norm_add_le _ _).trans (add_le_add (hb t ω) (hb u ω)))
          (norm_nonneg _) (by positivity)
      _ = L*dist t u := by unfold L; ring
  have hd (ω : Paper.BrownianSample) : HasDerivAt (fun t => V t ω) (V₁ ω) y := by
    convert! (hasDerivAt_kernelSample_end β hβ μ ω hl hy).pow 2 using 1
    unfold V₁ U Z
    norm_num
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := canonicalBrownianMeasure) (F := V) (F' := V₁) (bound := fun _ => L)
    (s := univ) (univ_mem : univ ∈ nhds y) (.of_forall fun t => (hm t).aestronglyMeasurable)
    hi hv₁.aestronglyMeasurable (.of_forall hlip) (integrable_const _) (.of_forall hd)).2
  simp only [V₁,integral_const_mul] at h
  simpa only [V,U,Z,kernelSampleProduct,productExpectation,pow_two] using h

private theorem diagonal_area_deriv (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (hCDF : ContinuousAt (parisiCDF μ) y) :
    HasDerivAt (fun t => ∫ l in (0:ℝ)..t, parisiCDF μ l*
      kernelSampleProduct β μ gradientSquare gradientSquare l t t)
      ((2*β^2)*(∫ l in (0:ℝ)..y, parisiCDF μ l*
        kernelSampleProduct β μ gradientSquare hessianSquare l y y) +
        parisiCDF μ y*kernelSampleProduct β μ gradientSquare gradientSquare y y y) y := by
  let F (t l : ℝ) := parisiCDF μ l*kernelSampleProduct β μ gradientSquare gradientSquare l t t
  let F₁ (l : ℝ) := 2*β^2*(parisiCDF μ l*kernelSampleProduct β μ gradientSquare hessianSquare l y y)
  let ν := volume.restrict (Ioc (0:ℝ) y)
  let B := kernelBound β gradientSquare
  have hA (l : ℝ) : ‖parisiCDF μ l‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (parisiCDF_nonneg μ l)]
    exact parisiCDF_le_one μ l
  have hm (t : ℝ) : Measurable (F t) := by
    have hc : Continuous (fun l => kernelSampleProduct β μ gradientSquare gradientSquare l t t) := by
      convert! (continuous_kernelSampleProduct β hβ μ _ _).comp
        (show Continuous (fun l : ℝ => (l,t,t)) by fun_prop) using 1
    exact (parisiCDF_measurable μ).mul hc.measurable
  have hm₁ : Measurable F₁ := by
    have hc : Continuous (fun l => kernelSampleProduct β μ gradientSquare hessianSquare l y y) := by
      convert! (continuous_kernelSampleProduct β hβ μ _ _).comp
        (show Continuous (fun l : ℝ => (l,y,y)) by fun_prop) using 1
    exact measurable_const.mul ((parisiCDF_measurable μ).mul hc.measurable)
  have hb (t l : ℝ) : ‖F t l‖ ≤ B*B := by
    rw [show F t l = _ from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA l)).trans (kernelSampleProduct_bound β μ _ _ _ _ _)
  have hi (t a b : ℝ) : IntervalIntegrable (F t) volume a b :=
    (intervalIntegrable_const (c := B*B)).mono_fun' (hm t).aestronglyMeasurable (.of_forall (hb t))
  have hc : ContinuousAt (Function.uncurry F) (y,y) := by
    have harg : Continuous (fun z : ℝ×ℝ => (z.2,z.1,z.1)) := by fun_prop
    have h₂ : Continuous (fun z : ℝ×ℝ => kernelSampleProduct β μ gradientSquare gradientSquare z.2 z.1 z.1) := by
      convert! (continuous_kernelSampleProduct β hβ μ _ _).comp harg using 1
    exact (hCDF.comp (continuous_snd.continuousAt : ContinuousAt Prod.snd (y,y))).mul h₂.continuousAt
  obtain ⟨K,hK⟩ := kernelSample_end_lip β hβ gradientSquare
  let L := 2*K*B
  have hL : 0 ≤ L := by unfold L; exact mul_nonneg (by positivity) (kernelBound_nonneg β _)
  have hfl (l : ℝ) : LipschitzOnWith (Real.nnabs L) (fun t => F t l) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t _ u _
    rw [dist_eq_norm,Real.coe_nnabs,abs_of_nonneg hL]
    simp only [F,←mul_sub,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hA l)).trans ?_
    let U (t : ℝ) := kernelSample β μ gradientSquare l t
    have hint (v : ℝ) : Integrable (fun ω => U v ω*U v ω) canonicalBrownianMeasure :=
      (integrable_const (B*B)).mono' ((measurable_kernelSample β hβ μ _ l v).mul
        (measurable_kernelSample β hβ μ _ l v)).aestronglyMeasurable (.of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_mul (kernelSample_bound β μ _ _ _ _) (kernelSample_bound β μ _ _ _ _)
          (norm_nonneg _) (kernelBound_nonneg β _))
    unfold kernelSampleProduct productExpectation
    change ‖(∫ ω, U t ω*U t ω ∂canonicalBrownianMeasure)-
        (∫ ω, U u ω*U u ω ∂canonicalBrownianMeasure)‖ ≤ _
    rw [←integral_sub (hint t) (hint u)]
    have hpot (ω : Paper.BrownianSample) : ‖U t ω*U t ω-U u ω*U u ω‖ ≤ L*dist t u := by
      have hh := (hK μ l ω).dist_le_mul t u
      rw [dist_eq_norm] at hh
      rw [←sq,←sq,sq_sub_sq,norm_mul,mul_comm]
      have ht : ‖U t ω‖ ≤ B := kernelSample_bound β μ gradientSquare l t ω
      have hu : ‖U u ω‖ ≤ B := kernelSample_bound β μ gradientSquare l u ω
      calc
        _ ≤ (K:ℝ)*dist t u*(B+B) :=
          mul_le_mul hh ((norm_add_le _ _).trans (add_le_add ht hu)) (norm_nonneg _) (by positivity)
        _ = L*dist t u := by unfold L; ring
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := canonicalBrownianMeasure)
      (.of_forall hpot)
  have hmem : ∀ᵐ l ∂ν, l ∈ Ioo (0:ℝ) y := by
    have hne : ∀ᵐ l ∂ν, l ≠ y := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := ν) y)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hne] with l hl hn
    exact ⟨hl.1,lt_of_le_of_ne hl.2 hn⟩
  have hder : ∀ᵐ l ∂ν, HasDerivAt (fun t => F t l) (F₁ l) y := by
    filter_upwards [hmem] with l hl
    have hh := (productExpectation_square_deriv β hβ μ hl.1.le ⟨hl.2,hy.2⟩).const_mul (parisiCDF μ l)
    convert! hh using 1
    unfold F₁
    ring
  have hD := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := ν) (F := F) (F' := F₁)
    (bound := fun _ => L) (s := univ) (univ_mem : univ ∈ nhds y)
    (.of_forall fun t => (hm t).aestronglyMeasurable) ((hi y 0 y).1)
    hm₁.aestronglyMeasurable (.of_forall hfl) (integrable_const _) hder).2
  have hem (t : ℝ) : (∫ l in (0:ℝ)..y, F t l) = ∫ l, F t l ∂ν := intervalIntegral.integral_of_le hy.1.le
  have hd' : HasDerivAt (fun t => ∫ l in (0:ℝ)..y, F t l) (∫ l, F₁ l ∂ν) y := by
    simpa only [hem] using hD
  have hd := hasDerivAt_moving_primitive F y hc hi hd'
  simp only [F₁,integral_const_mul] at hd
  simpa only [F,ν,intervalIntegral.integral_of_le hy.1.le] using hd

private theorem diagonal_grad_readout (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    kernelSampleMagnetization β μ gradientSquare y y = 2*moment β μ (X 0 ^ 2*X 1) y := by
  unfold kernelSampleMagnetization productExpectation moment
  rw [←integral_const_mul]
  congr 1
  funext ω
  rw [kernelSample_diagonal β hβ μ 0 hy,
    show (kernelLevel y : ℝ) = y from congrArg Subtype.val (projIcc_of_mem zero_le_one hy)]
  simp only [momentPolynomialValue,map_mul,map_pow,eval_X,Nat.reduceAdd]
  ring

private theorem diagonal_hess_readout (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    kernelSampleMagnetization β μ hessianSquare y y = 2*moment β μ (X 0*X 1*X 2) y := by
  unfold kernelSampleMagnetization productExpectation moment
  rw [←integral_const_mul]
  congr 1
  funext ω
  rw [kernelSample_diagonal β hβ μ 1 hy,
    show (kernelLevel y : ℝ) = y from congrArg Subtype.val (projIcc_of_mem zero_le_one hy)]
  simp only [momentPolynomialValue,map_mul,eval_X,Nat.reduceAdd]
  ring

private theorem diagonal_pair_readout (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    kernelSampleProduct β μ gradientSquare gradientSquare y y y =
      4*moment β μ (X 0 ^ 2*X 1 ^ 2) y := by
  unfold kernelSampleProduct productExpectation moment
  rw [←integral_const_mul]
  congr 1
  funext ω
  rw [kernelSample_diagonal β hβ μ 0 hy]
  simp only [momentPolynomialValue,map_mul,map_pow,eval_X,Nat.reduceAdd]
  ring

private theorem diagonal_mix_source (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    moment β μ (momentDrift0 (X 0 ^ 2*X 1)) y =
        moment β μ (X 1 ^ 3) y+2*moment β μ (X 0*X 1*X 2) y ∧
      moment β μ (momentDrift1 (X 0 ^ 2*X 1)) y =
        -moment β μ (X 0 ^ 2*X 1 ^ 2) y := by
  have hint (P : MomentPolynomial) : Integrable (momentPolynomialValue β μ P y) canonicalBrownianMeasure :=
    integrable_momentPolynomialValue β hβ μ P hy
  constructor
  · unfold moment
    rw [←integral_const_mul,←integral_add (hint (X 1 ^ 3)) ((hint (X 0*X 1*X 2)).const_mul _)]
    congr 1
    funext ω
    simp only [momentPolynomialValue,eval_momentDrift0_M_sq_C,map_pow,map_mul,eval_X]
    ring
  · unfold moment
    rw [←integral_neg]
    congr 1
    funext ω
    simp only [momentPolynomialValue,eval_momentDrift1_M_sq_C,map_pow,map_mul,eval_X]

theorem covarianceKernel_diagonal_deriv (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (hCDF : ContinuousAt (parisiCDF μ) y) :
    HasDerivAt (fun t => covarianceKernel β μ (t,t))
      (2*covarianceKernelEndSlope β μ (y,y)+2*β^4*moment β μ (X 1 ^ 3) y) y := by
  have hY := Ioo_subset_Icc_self hy
  have hmix := (hasDerivAt_moment_of_continuousAt_CDF β hβ μ (X 0 ^ 2*X 1) hy hCDF).const_mul (2*β^2)
  have harea := (diagonal_area_deriv β hβ μ hy hCDF).const_mul (β^4/2)
  have h := hmix.add harea
  have he :
      (fun t => covarianceKernel β μ (t,t)) =ᶠ[𝓝 y]
      (fun t => 2*β^2*moment β μ (X 0 ^ 2*X 1) t + β^4/2 * (∫ l in (0:ℝ)..t, parisiCDF μ l*
        kernelSampleProduct β μ gradientSquare gradientSquare l t t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    rw [covarianceKernel_ordered β μ le_rfl,orderedCovarianceKernel,
      diagonal_grad_readout β hβ μ (Ioo_subset_Icc_self ht),
      show (kernelLevel t : ℝ) = t from congrArg Subtype.val
        (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht))]
    ring
  apply (h.congr_of_eventuallyEq he).congr_deriv
  obtain ⟨h0,h1⟩ := diagonal_mix_source β hβ μ hY
  rw [h0,h1,covarianceKernelEndSlope,diagonal_pair_readout β hβ μ hY,diagonal_hess_readout β hβ μ hY,
    show (kernelLevel y : ℝ) = y from congrArg Subtype.val (projIcc_of_mem zero_le_one hY)]
  ring

theorem covarianceKernel_diagonal_jump (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (hCDF : ContinuousAt (parisiCDF μ) y) :
    let B := covarianceKernelEndSlope β μ (y,y)
    HasDerivWithinAt (fun t => covarianceKernel β μ (t,y))
        (B+2*β^4*moment β μ (X 1 ^ 3) y) (Icc 0 y) y ∧
      HasDerivWithinAt (fun t => covarianceKernel β μ (t,y)) B (Icc y 1) y := by
  obtain ⟨hleft,hright⟩ := diagonal_one_sided (continuous_covarianceKernelEndSlope β hβ μ)
    (fun a b ha hb hab => covarianceKernel_end_increment β hβ μ ha.1 le_rfl hab hb.2)
    (covarianceKernel_symm β μ) (Ioo_subset_Icc_self hy)
    (covarianceKernel_diagonal_deriv β hβ μ hy hCDF).hasDerivWithinAt
  exact ⟨hleft.congr_deriv (by ring),hright⟩

end
end SKSharp.Scalar
