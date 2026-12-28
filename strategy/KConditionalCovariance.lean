module
public import KShortCovariance
public import KConditionalSemigroup
public import KKernelWeak

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

def conditionalSquareProduct (β : ℝ) (μ : Paper.ParisiMeasure) (c d : Paper.Overlap) (l : ℝ) : ℝ :=
  ∫ ω,
    conditionalMoment β μ gradientSquare (kernelLevel l) (max (kernelLevel l) c)
        (optimalStateReal β μ ω (kernelLevel l)) *
      conditionalMoment β μ gradientSquare (kernelLevel l) (max (kernelLevel l) d)
        (optimalStateReal β μ ω (kernelLevel l)) ∂canonicalBrownianMeasure

theorem optimalState_eq_physicalSplit (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : Paper.Overlap) (ω : Paper.BrownianSample) :
    optimalStateReal β μ ω a = parisiPhysicalSplitState β 0 μ a ω := by
  rw [parisiPhysicalSplitState,parisiNoiseStatePath_canonical β 0 hβ μ ω,
    ←optimalStateReal_eq_selected β hβ μ]

private theorem ordered_product_eval (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a c d : Paper.Overlap) (hac : a ≤ c) (had : a ≤ d) :
    conditionalSquareProduct β μ c d a = ∫ ω,
      conditionalMoment β μ gradientSquare a c (parisiPhysicalSplitState β 0 μ a ω)*
        conditionalMoment β μ gradientSquare a d (parisiPhysicalSplitState β 0 μ a ω) ∂canonicalBrownianMeasure := by
  simp only [conditionalSquareProduct,kernelLevel,projIcc_of_mem zero_le_one a.property,
    max_eq_right hac,max_eq_right had,optimalState_eq_physicalSplit β hβ μ a]

private theorem continuous_conditionalMoment_slice (β : ℝ) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b : Paper.Overlap) : Continuous (conditionalMoment β μ P a b) := by
  have h : Continuous (fun x : ℝ => (a,b,x)) := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  convert! (continuous_conditionalMoment β μ P).comp h using 1

theorem conditionalSquareProduct_sub_eq_transitionCovariance (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a b c d : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (hbd : b ≤ d) :
    let F := conditionalMoment β μ gradientSquare b c
    let G := conditionalMoment β μ gradientSquare b d
    conditionalSquareProduct β μ c d b-conditionalSquareProduct β μ c d a =
      ((b:ℝ)-a)*(∫ ω, transitionCovarianceAverage β μ F (conditionalDerivative β μ gradientSquare b c)
        (conditionalSecondDerivative β μ gradientSquare b c) G (conditionalDerivative β μ gradientSquare b d)
        (conditionalSecondDerivative β μ gradientSquare b d) a b
          (parisiPhysicalSplitState β 0 μ a ω) ∂canonicalBrownianMeasure) := by
  let P := gradientSquare
  let F := conditionalMoment β μ P b c
  let G := conditionalMoment β μ P b d
  let V := parisiPhysicalSplitState β 0 μ a
  let K₀ := uniformPolynomialMomentBound β P
  let K₁ := uniformPolynomialMomentBound β (polynomialSpatialDerivative P)*Real.exp (β^2)
  let K₂ := uniformPolynomialMomentBound β (polynomialSpatialDerivative (polynomialSpatialDerivative P))*(Real.exp (β^2))^2 +
      uniformPolynomialMomentBound β (polynomialSpatialDerivative P)*
        (β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2)
  have hK₀ := uniformPolynomialMomentBound_nonneg β P
  have hF : ContDiff ℝ 2 F := contDiff_conditionalMoment β hβ μ P b c hbc
  have hG : ContDiff ℝ 2 G := contDiff_conditionalMoment β hβ μ P b d hbd
  have hF' : deriv F = conditionalDerivative β μ P b c := deriv_conditionalMoment β hβ μ P b c hbc
  have hG' : deriv G = conditionalDerivative β μ P b d := deriv_conditionalMoment β hβ μ P b d hbd
  have hF'' : iteratedDeriv 2 F = conditionalSecondDerivative β μ P b c :=
    iteratedDeriv_two_conditionalMoment β hβ μ P b c hbc
  have hG'' : iteratedDeriv 2 G = conditionalSecondDerivative β μ P b d :=
    iteratedDeriv_two_conditionalMoment β hβ μ P b d hbd
  have hV : Measurable V := (measurable_parisiPhysicalSplitState_past β 0 hβ μ a).mono
    (canonicalBrownianFiltration.le _) le_rfl
  have hb₀ (y : ℝ) : ‖(F*G) y‖ ≤ K₀*K₀ := by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (conditionalMoment_bound β μ P b c y) (conditionalMoment_bound β μ P b d y)
      (norm_nonneg _) hK₀
  have hmarkov := scalarTransition_weighted_expectation β 0 hβ μ a b hab (F*G)
    (hF.continuous.mul hG.continuous).measurable (K₀*K₀) hb₀ (fun _ => 1) measurable_const 1 (by simp)
  simp only [one_mul] at hmarkov
  have he₁ : (fun z => conditionalMoment β μ P a c z) = scalarTransitionExpectation β μ a b hab F :=
    funext (conditionalMoment_semigroup β hβ μ P a b c hab hbc)
  have he₂ : (fun z => conditionalMoment β μ P a d z) = scalarTransitionExpectation β μ a b hab G :=
    funext (conditionalMoment_semigroup β hβ μ P a b d hab hbd)
  have he₁' (z : ℝ) : conditionalMoment β μ gradientSquare a c z = scalarTransitionExpectation β μ a b hab F z :=
    congrFun he₁ z
  have he₂' (z : ℝ) : conditionalMoment β μ gradientSquare a d z = scalarTransitionExpectation β μ a b hab G z :=
    congrFun he₂ z
  have hi₁ : Integrable (fun ω => scalarTransitionExpectation β μ a b hab (F*G) (V ω)) canonicalBrownianMeasure :=
    (integrable_const (K₀*K₀)).mono'
      (((measurable_scalarTransitionExpectation β hβ μ a b hab _ (hF.continuous.mul hG.continuous).measurable).comp
        hV).aestronglyMeasurable)
      (.of_forall fun ω => norm_scalarTransitionExpectation_le β μ a b hab _ _ hb₀ (V ω))
  have hi₂ : Integrable (fun ω => scalarTransitionExpectation β μ a b hab F (V ω)*
      scalarTransitionExpectation β μ a b hab G (V ω)) canonicalBrownianMeasure := by
    have h₁ := (measurable_scalarTransitionExpectation β hβ μ a b hab _ hF.continuous.measurable).comp hV
    have h₂ := (measurable_scalarTransitionExpectation β hβ μ a b hab _ hG.continuous.measurable).comp hV
    refine (integrable_const (K₀*K₀)).mono' (h₁.mul h₂).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_scalarTransitionExpectation_le β μ a b hab F K₀ (conditionalMoment_bound β μ P b c) (V ω))
      (norm_scalarTransitionExpectation_le β μ a b hab G K₀ (conditionalMoment_bound β μ P b d) (V ω))
      (norm_nonneg _) hK₀
  rw [ordered_product_eval β hβ μ b c d hbc hbd,
    ordered_product_eval β hβ μ a c d (hab.trans hbc) (hab.trans hbd)]
  change (∫ ω, (F*G) (parisiPhysicalSplitState β 0 μ b ω) ∂canonicalBrownianMeasure)-_ = _
  rw [hmarkov]
  simp only [he₁',he₂']
  rw [←integral_sub hi₁ hi₂,←integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  have h := transition_covariance_eq_average β hβ μ a b hab F G hF hG
    (conditionalMoment_bound β μ P b c) (by rw [hF']; exact conditionalDerivative_bound β μ P b c)
    (by rw [hF'']; exact conditionalSecondDerivative_bounded β μ P b c hbc)
    (conditionalMoment_bound β μ P b d) (by rw [hG']; exact conditionalDerivative_bound β μ P b d)
    (by rw [hG'']; exact conditionalSecondDerivative_bounded β μ P b d hbd) (V ω)
  simpa only [hF',hG',hF'',hG''] using h

private def sqTest (β : ℝ) (μ : Paper.ParisiMeasure) (c b : Paper.Overlap) :=
  conditionalMoment β μ gradientSquare b (max b c)

private def sqTest₁ (β : ℝ) (μ : Paper.ParisiMeasure) (c b : Paper.Overlap) :=
  conditionalDerivative β μ gradientSquare b (max b c)

private def sqTest₂ (β : ℝ) (μ : Paper.ParisiMeasure) (c b : Paper.Overlap) :=
  conditionalSecondDerivative β μ gradientSquare b (max b c)

private def squareCovarianceAverage (β : ℝ) (μ : Paper.ParisiMeasure)
    (c d a b : Paper.Overlap) (x : ℝ) :=
  transitionCovarianceAverage β μ (sqTest β μ c b) (sqTest₁ β μ c b) (sqTest₂ β μ c b)
    (sqTest β μ d b) (sqTest₁ β μ d b) (sqTest₂ β μ d b) a b x

private def SqC₀ (β : ℝ) := uniformPolynomialMomentBound β gradientSquare
private def SqC₁ (β : ℝ) := uniformPolynomialMomentBound β (polynomialSpatialDerivative gradientSquare)*Real.exp (β^2)
private def SqC₂ (β : ℝ) := uniformPolynomialMomentBound β
    (polynomialSpatialDerivative (polynomialSpatialDerivative gradientSquare))*(Real.exp (β^2))^2 +
      uniformPolynomialMomentBound β (polynomialSpatialDerivative gradientSquare)*
        (β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2)

private theorem sqTest_bound (β : ℝ) (μ : Paper.ParisiMeasure) (c b : Paper.Overlap) (x : ℝ) :
    ‖sqTest β μ c b x‖ ≤ SqC₀ β := conditionalMoment_bound β μ _ _ _ _

private theorem sqTest₁_bound (β : ℝ) (μ : Paper.ParisiMeasure) (c b : Paper.Overlap) (x : ℝ) :
    ‖sqTest₁ β μ c b x‖ ≤ SqC₁ β := conditionalDerivative_bound β μ _ _ _ _

private theorem sqTest₂_bound (β : ℝ) (μ : Paper.ParisiMeasure) (c b : Paper.Overlap) (x : ℝ) :
    ‖sqTest₂ β μ c b x‖ ≤ SqC₂ β := conditionalSecondDerivative_bounded β μ _ b (max b c) (le_max_left _ _) x

private theorem continuous_sqTest (β : ℝ) (μ : Paper.ParisiMeasure) (c : Paper.Overlap) :
    Continuous (fun p : Paper.Overlap×ℝ => sqTest β μ c p.1 p.2) := by
  have h : Continuous (fun p : Paper.Overlap×ℝ => (p.1,max p.1 c,p.2)) := by fun_prop
  convert! (continuous_conditionalMoment β μ gradientSquare).comp h using 1

private theorem continuous_sqTest₁ (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (c : Paper.Overlap) :
    Continuous (fun p : Paper.Overlap×ℝ => sqTest₁ β μ c p.1 p.2) := by
  have h : Continuous (fun p : Paper.Overlap×ℝ => (p.1,max p.1 c,p.2)) := by fun_prop
  convert! (continuous_conditionalDerivative β hβ μ gradientSquare).comp h using 1

private theorem continuous_sqTest₂ (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (c : Paper.Overlap) :
    Continuous (fun p : Paper.Overlap×ℝ => sqTest₂ β μ c p.1 p.2) := by
  have h : Continuous (fun p : Paper.Overlap×ℝ => (p.1,c,p.2)) := by fun_prop
  convert! (continuous_conditionalSecondDerivative_ordered β hβ μ gradientSquare).comp h using 1

private theorem sqCovarianceAvg_bound (β : ℝ) (μ : Paper.ParisiMeasure) :
    ∃ C : ℝ, ∀ (c d a b : Paper.Overlap) (x : ℝ), ‖squareCovarianceAverage β μ c d a b x‖ ≤ C := by
  let P := β^2/2*SqC₂ β+β^2*SqC₁ β
  refine ⟨β^2/2*(SqC₂ β*SqC₀ β+2*SqC₁ β*SqC₁ β+SqC₀ β*SqC₂ β)+
    β^2*(SqC₁ β*SqC₀ β+SqC₀ β*SqC₁ β)+SqC₀ β*P+SqC₀ β*P+P*P,?_⟩
  intro c d a b x
  exact transitionCovarianceAverage_bound β μ _ _ _ _ _ _ a b x
    (sqTest_bound β μ c b) (sqTest₁_bound β μ c b) (sqTest₂_bound β μ c b)
    (sqTest_bound β μ d b) (sqTest₁_bound β μ d b) (sqTest₂_bound β μ d b)

private theorem sqCovarianceAvg_meas (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (c d a b : Paper.Overlap) : Measurable (squareCovarianceAverage β μ c d a b) := by
  have hc : Continuous (fun x : ℝ => (b,x)) := continuous_const.prodMk continuous_id
  refine (continuous_transitionCovarianceAverage_field β μ a b _ _ _ _ _ _
    ((continuous_sqTest β μ c).comp hc) ((continuous_sqTest₁ β hβ μ c).comp hc)
    ((continuous_sqTest₂ β hβ μ c).comp hc) ((continuous_sqTest β μ d).comp hc)
    ((continuous_sqTest₁ β hβ μ d).comp hc) ((continuous_sqTest₂ β hβ μ d).comp hc)
    (sqTest_bound β μ c b) (sqTest₁_bound β μ c b) (sqTest₂_bound β μ c b)
    (sqTest_bound β μ d b) (sqTest₁_bound β μ d b) (sqTest₂_bound β μ d b)).measurable

private theorem sqCovarianceAvg_limit (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (c d : Paper.Overlap) (a b : ℝ → Paper.Overlap) (x : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hx : Continuous x)
    {y : ℝ} (htie : a y = b y) (hCDF : ContinuousAt (parisiCDF μ) (a y:ℝ)) :
    ContinuousAt (fun t => squareCovarianceAverage β μ c d (a t) (b t) (x t)) y ∧
      squareCovarianceAverage β μ c d (a y) (b y) (x y) =
        β^2*sqTest₁ β μ c (b y) (x y)*sqTest₁ β μ d (b y) (x y) := by
  have h : Continuous (fun z : ℝ×ℝ => (b z.1,z.2)) := (hb.comp continuous_fst).prodMk continuous_snd
  have h₀ (q : Paper.Overlap) : Continuous (Function.uncurry (fun t => sqTest β μ q (b t))) := by
    simpa only [Function.uncurry_def,Function.comp_def] using (continuous_sqTest β μ q).comp h
  have h₁ (q : Paper.Overlap) : Continuous (Function.uncurry (fun t => sqTest₁ β μ q (b t))) := by
    simpa only [Function.uncurry_def,Function.comp_def] using (continuous_sqTest₁ β hβ μ q).comp h
  have h₂ (q : Paper.Overlap) : Continuous (Function.uncurry (fun t => sqTest₂ β μ q (b t))) := by
    simpa only [Function.uncurry_def,Function.comp_def] using (continuous_sqTest₂ β hβ μ q).comp h
  exact continuousAt_transitionCovarianceAverage_of_tie β μ
    (fun t => sqTest β μ c (b t)) (fun t => sqTest₁ β μ c (b t)) (fun t => sqTest₂ β μ c (b t))
    (fun t => sqTest β μ d (b t)) (fun t => sqTest₁ β μ d (b t)) (fun t => sqTest₂ β μ d (b t))
    (h₀ c) (h₁ c) (h₂ c) (h₀ d) (h₁ d) (h₂ d)
    (fun t => sqTest_bound β μ c (b t)) (fun t => sqTest₁_bound β μ c (b t)) (fun t => sqTest₂_bound β μ c (b t))
    (fun t => sqTest_bound β μ d (b t)) (fun t => sqTest₁_bound β μ d (b t)) (fun t => sqTest₂_bound β μ d (b t))
    a b x ha hb hx htie hCDF

theorem conditionalSquareProduct_deriv (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (c d : Paper.Overlap) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) (min (c:ℝ) d))
    (hCDF : ContinuousAt (parisiCDF μ) y) :
    HasDerivAt (conditionalSquareProduct β μ c d)
      (β^2*kernelSampleProduct β μ gradientSquare gradientSquare y c d) y := by
  let a (t : ℝ) := min (kernelLevel t) (kernelLevel y)
  let b (t : ℝ) := max (kernelLevel t) (kernelLevel y)
  let X (t : ℝ) (ω : Paper.BrownianSample) := optimalStateReal β μ ω (a t)
  let B (t : ℝ) := ∫ ω, squareCovarianceAverage β μ c d (a t) (b t) (X t ω) ∂canonicalBrownianMeasure
  have ha : Continuous a := continuous_projIcc.min continuous_const
  have hB : Continuous b := continuous_projIcc.max continuous_const
  have hX (ω : Paper.BrownianSample) : Continuous (fun t => X t ω) :=
    (continuous_optimalStateReal β μ ω).comp (continuous_subtype_val.comp ha)
  have hCDF' : ContinuousAt (parisiCDF μ) (a y:ℝ) := by
    have h : (y:ℝ) ∈ Icc (0:ℝ) 1 := ⟨hy.1.le,(hy.2.le.trans (min_le_left _ _)).trans c.property.2⟩
    simpa only [a,min_self,kernelLevel,projIcc_of_mem zero_le_one h] using hCDF
  have htie : a y = b y := by simp only [a,b,min_self,max_self]
  obtain ⟨C,hC⟩ := sqCovarianceAvg_bound β μ
  have hb : ContinuousAt B y := by
    unfold B
    apply continuousAt_of_dominated (bound := fun _ => C)
    · exact .of_forall fun t => ((sqCovarianceAvg_meas β hβ μ c d (a t) (b t)).comp
        (measurable_optimalStateReal_time β hβ μ (a t).property)).aestronglyMeasurable
    · exact .of_forall fun t => .of_forall fun ω => hC c d (a t) (b t) (X t ω)
    · exact integrable_const _
    · exact .of_forall fun ω => (sqCovarianceAvg_limit β hβ μ c d a b (fun t => X t ω)
        ha hB (hX ω) htie hCDF').1
  have he : B y = β^2*kernelSampleProduct β μ gradientSquare gradientSquare y c d := by
    unfold B kernelSampleProduct productExpectation
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    dsimp only
    rw [(sqCovarianceAvg_limit β hβ μ c d a b (fun t => X t ω) ha hB (hX ω) htie hCDF').2]
    simp only [a,b,X,min_self,max_self,sqTest₁,kernelSample,
      show kernelLevel (c:ℝ) = c from projIcc_of_mem zero_le_one c.property,
      show kernelLevel (d:ℝ) = d from projIcc_of_mem zero_le_one d.property]
    ring
  rw [←he,hasDerivAt_iff_tendsto_slope]
  apply ((hb.tendsto).mono_left nhdsWithin_le_nhds).congr'
  have hy' : y ∈ Icc (0:ℝ) 1 :=
    ⟨hy.1.le,(hy.2.le.trans (min_le_left _ _)).trans c.property.2⟩
  have hπy : kernelLevel y = ⟨y,hy'⟩ := projIcc_of_mem zero_le_one hy'
  have hnear : Ioo (0:ℝ) (min (c:ℝ) d) ∈ 𝓝[≠] y :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hy)
  filter_upwards [hnear,
    self_mem_nhdsWithin (s := ({y}ᶜ : Set ℝ))] with t ht hne
  have ht' : t ∈ Icc (0:ℝ) 1 :=
    ⟨ht.1.le,(ht.2.le.trans (min_le_left _ _)).trans c.property.2⟩
  have hπt : kernelLevel t = ⟨t,ht'⟩ := projIcc_of_mem zero_le_one ht'
  have hBt : B t = ∫ ω, squareCovarianceAverage β μ c d (a t) (b t)
      (parisiPhysicalSplitState β 0 μ (a t) ω) ∂canonicalBrownianMeasure := by
    unfold B X
    simp only [optimalState_eq_physicalSplit β hβ μ]
  have hty : t ≠ y := hne
  have hlt : a t ≤ b t := (min_le_left _ _).trans (le_max_left _ _)
  have hbc : b t ≤ c := by
    change ((b t:Paper.Overlap):ℝ) ≤ c
    simp only [b,hπt,hπy]
    exact max_le (ht.2.le.trans (min_le_left _ _)) (hy.2.le.trans (min_le_left _ _))
  have hbd : b t ≤ d := by
    change ((b t:Paper.Overlap):ℝ) ≤ d
    simp only [b,hπt,hπy]
    exact max_le (ht.2.le.trans (min_le_right _ _)) (hy.2.le.trans (min_le_right _ _))
  have hinc := conditionalSquareProduct_sub_eq_transitionCovariance β hβ μ (a t) (b t) c d hlt hbc hbd
  simp only [squareCovarianceAverage,sqTest,sqTest₁,sqTest₂,max_eq_right hbc,max_eq_right hbd] at hBt
  dsimp only at hinc
  rw [←hBt] at hinc
  rw [slope_def_field]
  symm
  apply (div_eq_iff (sub_ne_zero.mpr hty)).2
  rcases le_total y t with hyt | hty'
  · have ha' : (a t:ℝ) = y := by simp only [a,hπy,hπt,min_eq_right (show (⟨y,hy'⟩:Paper.Overlap) ≤ ⟨t,ht'⟩ from hyt)]
    have hb' : (b t:ℝ) = t := by simp only [b,hπy,hπt,max_eq_left (show (⟨y,hy'⟩:Paper.Overlap) ≤ ⟨t,ht'⟩ from hyt)]
    rw [ha',hb'] at hinc
    linarith only [hinc]
  · have ha' : (a t:ℝ) = t := by simp only [a,hπy,hπt,min_eq_left (show (⟨t,ht'⟩:Paper.Overlap) ≤ ⟨y,hy'⟩ from hty')]
    have hb' : (b t:ℝ) = y := by simp only [b,hπy,hπt,max_eq_right (show (⟨t,ht'⟩:Paper.Overlap) ≤ ⟨y,hy'⟩ from hty')]
    rw [ha',hb'] at hinc
    linarith only [hinc]

end
end SKSharp.Scalar
