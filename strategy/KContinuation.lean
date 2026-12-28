module
public import KCompactScalar
public import FRSB.FiniteJetStochastic

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon MvPolynomial
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

theorem compactTransition_integrable (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    {F : ℝ → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ y, ‖F y‖ ≤ B) (x : ℝ) :
    Integrable (fun W => F (parisiPhysicalRestartEndpoint β μ a (max a b) (le_max_left _ _) (x,W)))
      canonicalWienerMeasure := by
  have harg : Continuous (fun W : C(Paper.Overlap,ℝ) => ((μ,a,max a b,x),W) :
      _ → ScalarFutureParameters×C(Paper.Overlap,ℝ)) := continuous_const.prodMk continuous_id
  refine (integrable_const B).mono' ?_ (.of_forall fun _ => hB _)
  simpa only [Function.comp_def, scalarFutureEndpointExtended_eq β μ a (max a b) (le_max_left _ _)]
    using (hF.comp ((continuous_scalarFutureEndpointExtended β).comp harg).measurable).aestronglyMeasurable

theorem measurable_compactTransition (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (compactTransition β μ a b F) :=
  measurable_scalarTransitionExpectation β hβ μ a (max a b) (le_max_left _ _) F hF

theorem continuous_compactTransition (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    {F : ℝ → ℝ} (hF : Continuous F) {B : ℝ} (hB : ∀ y, ‖F y‖ ≤ B) :
    Continuous (compactTransition β μ a b F) := by
  simpa only [id_eq] using continuous_compactTransition_family β (fun _ : ℝ => μ)
    continuous_const (fun _ => a) (fun _ => b) continuous_const continuous_const id continuous_id
    (fun _ => F) (hF.comp continuous_snd) (fun _ => hB)

theorem compactTransition_bound (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    {F : ℝ → ℝ} {B : ℝ} (hB : ∀ y, ‖F y‖ ≤ B) (x : ℝ) :
    ‖compactTransition β μ a b F x‖ ≤ B :=
  norm_scalarTransitionExpectation_le β μ a (max a b) (le_max_left _ _) F B hB x

@[simp] theorem compactTransition_const (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    (k x : ℝ) :
    compactTransition β μ a b (fun _ => k) x = k := by
  simp [compactTransition,scalarTransitionExpectation,integral_const,probReal_univ]

theorem compactTransition_self (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (a : Paper.Overlap)
    {F : ℝ → ℝ} (hF : Measurable F) (x : ℝ) :
    compactTransition β μ a a F x = F x := by
  rw [compactTransition_of_le β μ (show a ≤ a from le_rfl)]
  exact scalarTransitionExpectation_self β hβ μ a F hF x

theorem compactTransition_sub (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G)
    {A B : ℝ} (hA : ∀ y, ‖F y‖ ≤ A) (hB : ∀ y, ‖G y‖ ≤ B) (x : ℝ) :
    compactTransition β μ a b (fun y => F y-G y) x =
      compactTransition β μ a b F x-compactTransition β μ a b G x := by
  unfold compactTransition scalarTransitionExpectation
  exact integral_sub (compactTransition_integrable β μ a b hF hA x)
    (compactTransition_integrable β μ a b hG hB x)

theorem compactTransition_add (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G)
    {A B : ℝ} (hA : ∀ y, ‖F y‖ ≤ A) (hB : ∀ y, ‖G y‖ ≤ B) (x : ℝ) :
    compactTransition β μ a b (fun y => F y+G y) x =
      compactTransition β μ a b F x+compactTransition β μ a b G x := by
  unfold compactTransition scalarTransitionExpectation
  exact integral_add (compactTransition_integrable β μ a b hF hA x)
    (compactTransition_integrable β μ a b hG hB x)

theorem compactTransition_mulConst (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    (F : ℝ → ℝ) (k x : ℝ) :
    compactTransition β μ a b (fun y => k*F y) x = k*compactTransition β μ a b F x := by
  unfold compactTransition scalarTransitionExpectation
  rw [integral_const_mul]

theorem compactTransition_semigroup (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hB : ∀ y, ‖F y‖ ≤ B) (x : ℝ) :
    compactTransition β μ a c F x =
      compactTransition β μ a b (compactTransition β μ b c F) x := by
  simp only [funext (compactTransition_of_le β μ hbc F),compactTransition_of_le β μ (hab.trans hbc),
    compactTransition_of_le β μ hab]
  exact scalarTransition_semigroup β hβ μ a b c hab hbc F hF B hB x

theorem compactTransition_integral {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν]
    (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    (F : Z → ℝ → ℝ) (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hB : ∀ z y, ‖F z y‖ ≤ B) (x : ℝ) :
    compactTransition β μ a b (fun y => ∫ z, F z y ∂ν) x =
      ∫ z, compactTransition β μ a b (F z) x ∂ν := by
  let Y (W : C(Paper.Overlap,ℝ)) := parisiPhysicalRestartEndpoint β μ a (max a b) (le_max_left _ _) (x,W)
  have hY : Continuous Y := by
    have harg : Continuous (fun W : C(Paper.Overlap,ℝ) => ((μ,a,max a b,x),W) :
        _ → ScalarFutureParameters×C(Paper.Overlap,ℝ)) := continuous_const.prodMk continuous_id
    simpa only [Y,Function.comp_def,scalarFutureEndpointExtended_eq β μ a (max a b) (le_max_left _ _)]
      using (continuous_scalarFutureEndpointExtended β).comp harg
  have hm : Measurable (Function.uncurry (fun W z => F z (Y W))) :=
    hF.comp (measurable_snd.prodMk (hY.measurable.comp measurable_fst))
  have hi : Integrable (Function.uncurry (fun W z => F z (Y W))) (canonicalWienerMeasure.prod ν) :=
    (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall fun p => hB p.2 _)
  exact integral_integral_swap hi

theorem continuous_scalarMagnetization (β : ℝ) (μ : Paper.ParisiMeasure) :
    Continuous (fun q : Paper.Overlap×ℝ => scalarMagnetization β μ q.1 q.2) :=
  (continuous_parisiGradient β μ).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem scalarMagnetization_bound (β : ℝ) (μ : Paper.ParisiMeasure) (q : Paper.Overlap) (x : ℝ) :
    ‖scalarMagnetization β μ q x‖ ≤ 1 := norm_parisiGradient_le_one β μ _

theorem scalarMagnetization_eq_conditionalMoment_self (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : Paper.Overlap) (x : ℝ) :
    scalarMagnetization β μ a x = conditionalMoment β μ (MvPolynomial.X 0) a a x := by
  rw [conditionalMoment_self β hβ μ]
  simp [polynomialJetField,scalarMagnetization,parisiSpatialJet_one]

theorem compactTransition_magnetization (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (x : ℝ) :
    compactTransition β μ a b (scalarMagnetization β μ b) x = scalarMagnetization β μ a x := by
  let P : MomentPolynomial := MvPolynomial.X 0
  have h₀ : momentDrift0 P = 0 := momentDrift0_X 0
  have h₁ : momentDrift1 P = 0 := by
    simp [P,momentDrift1_X,nonlinearJetPolynomial]
  have hz (q r : Paper.Overlap) (y : ℝ) : conditionalMoment β μ 0 q r y = 0 := by
    simp [conditionalMoment,polynomialJetField]
  have h := conditionalMoment_end_increment β hβ μ P a a b le_rfl hab x
  simp only [h₀,h₁,hz,mul_zero,add_zero,intervalIntegral.integral_zero,sub_eq_zero] at h
  rw [compactTransition_of_le β μ hab,scalarMagnetization_eq_conditionalMoment_self β hβ μ a x]
  change _ = conditionalMoment β μ P a a x
  rw [←h,conditionalMoment_eq_transition β μ P a b hab]
  congr 1
  ext y
  simp [P,polynomialJetField,scalarMagnetization,parisiSpatialJet_one]

theorem hasDerivAt_of_min_max_increment {f B : ℝ → ℝ} {y : ℝ}
    (hB : ContinuousAt B y)
    (h : ∀ᶠ t in 𝓝[≠] y, f (max t y)-f (min t y) = (max t y-min t y)*B t) :
    HasDerivAt f (B y) y := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply (hB.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [h,self_mem_nhdsWithin (s := ({y}ᶜ : Set ℝ))] with t ht hn
  rw [slope_def_field]
  symm
  apply (div_eq_iff (sub_ne_zero.mpr (show t ≠ y from hn))).2
  rcases le_total t y with hty|hyt
  · rw [max_eq_right hty,min_eq_left hty] at ht
    linarith only [ht]
  · rw [max_eq_left hyt,min_eq_right hyt,mul_comm (t-y)] at ht
    exact ht

theorem hasDerivAt_of_min_max_increment_approx {f B : ℝ → ℝ} {y K : ℝ}
    (hB : ContinuousAt B y)
    (h : ∀ᶠ t in 𝓝[≠] y, |f (max t y)-f (min t y)-(max t y-min t y)*B t| ≤
      K*(max t y-min t y)*Real.sqrt (max t y-min t y)) : HasDerivAt f (B y) y := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hN : Tendsto (fun t => slope f y t-B t) (𝓝[≠] y) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hC : Continuous (fun t : ℝ => K*Real.sqrt |t-y|) := by fun_prop
    have hCt : Tendsto (fun t : ℝ => K*Real.sqrt |t-y|) (𝓝[≠] y) (𝓝 0) := by
      simpa only [sub_self,abs_zero,Real.sqrt_zero,mul_zero] using
        hC.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] y ≤ 𝓝 y)
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hCt
    filter_upwards [h,self_mem_nhdsWithin (s := ({y}ᶜ : Set ℝ))] with t ht hn
    have hne : t-y ≠ 0 := sub_ne_zero.mpr (show t ≠ y from hn)
    rw [slope_def_field,Real.norm_eq_abs,div_sub' hne,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr hne)).2
    rcases le_total t y with hty|hyt
    · rw [max_eq_right hty,min_eq_left hty] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr hty)]
      rw [show f t-f y-(t-y)*B t = -(f y-f t-(y-t)*B t) by ring,abs_neg]
      simpa only [neg_sub] using ht.trans_eq (by ring)
    · rw [max_eq_left hyt,min_eq_right hyt] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr hyt)]
      exact ht.trans_eq (by ring)
  have hh := hN.add (hB.tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [sub_add_cancel,zero_add] using hh

end
end SKSharp.Scalar
