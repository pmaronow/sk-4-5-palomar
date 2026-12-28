module
public import KFixedPayoff

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def elapsedPoint (a b : Paper.Overlap) (s : ℝ) : ℝ := (a:ℝ)+s*((b:ℝ)-a)

def transitionAverageIntegrand (β : ℝ) (μ : Paper.ParisiMeasure) (F₁ F₂ : ℝ → ℝ)
    (a b : Paper.Overlap) (x s : ℝ) (W : C(Paper.Overlap,ℝ)) : ℝ :=
  let t := elapsedPoint a b s
  let Y := scalarFutureEndpointExtended β μ a (projIcc 0 1 zero_le_one t) x W
  β^2/2*F₂ Y + β^2*parisiCDF μ t*parisiGradient β μ (t,Y)*F₁ Y

def transitionAverageSource (β : ℝ) (μ : Paper.ParisiMeasure) (F₁ F₂ : ℝ → ℝ)
    (a b : Paper.Overlap) (x : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, ∫ W, transitionAverageIntegrand β μ F₁ F₂ a b x s W ∂canonicalWienerMeasure

private theorem elapsedPoint_mem (a b : Paper.Overlap) (hab : a ≤ b) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    elapsedPoint a b s ∈ Icc (a:ℝ) (b:ℝ) := by
  have hd : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (show (a:ℝ) ≤ b from hab)
  change (a:ℝ) ≤ a+s*((b:ℝ)-a) ∧ (a:ℝ)+s*((b:ℝ)-a) ≤ b
  exact ⟨le_add_of_nonneg_right (mul_nonneg hs.1 hd),by
    linarith only [mul_le_of_le_one_left hd hs.2]⟩

private theorem canonicalWiener_zero_ae : ∀ᵐ W ∂canonicalWienerMeasure, W 0 = 0 := by
  let S := {W : C(Paper.Overlap,ℝ) | W 0 = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (continuous_eval_const (0:Paper.Overlap)).measurable measurable_const
  exact (ae_map_iff measurable_canonicalBrownianPath.aemeasurable hS).2
    (.of_forall fun ω => canonicalBrownianPath_zero ω)

private theorem transitionAverageIntegrand_meas (β : ℝ) (μ : Paper.ParisiMeasure)
    {F₁ F₂ : ℝ → ℝ} (h₁ : Measurable F₁) (h₂ : Measurable F₂)
    (a b : Paper.Overlap) (x : ℝ) :
    Measurable (fun z : ℝ×C(Paper.Overlap,ℝ) => transitionAverageIntegrand β μ F₁ F₂ a b x z.1 z.2) := by
  have ht : Continuous (fun z : ℝ×C(Paper.Overlap,ℝ) => elapsedPoint a b z.1) := by
    unfold elapsedPoint
    fun_prop
  have harg : Continuous (fun z : ℝ×C(Paper.Overlap,ℝ) =>
      ((μ,a,projIcc 0 1 zero_le_one (elapsedPoint a b z.1),x),z.2) : _ → ScalarFutureParameters × C(Paper.Overlap,ℝ)) :=
    (continuous_const.prodMk (continuous_const.prodMk ((continuous_projIcc.comp ht).prodMk continuous_const))).prodMk continuous_snd
  have hY : Continuous (fun z : ℝ×C(Paper.Overlap,ℝ) =>
      scalarFutureEndpointExtended β μ a (projIcc 0 1 zero_le_one (elapsedPoint a b z.1)) x z.2) := by
    convert! (continuous_scalarFutureEndpointExtended β).comp harg using 1
  exact (measurable_const.mul (h₂.comp hY.measurable)).add
    (((measurable_const.mul ((parisiCDF_measurable μ).comp ht.measurable)).mul
      ((continuous_parisiGradient β μ).measurable.comp (ht.prodMk hY).measurable)).mul (h₁.comp hY.measurable))

private theorem transitionAverageIntegrand_bound (β : ℝ) (μ : Paper.ParisiMeasure)
    {F₁ F₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (hb₁ : ∀ y, ‖F₁ y‖ ≤ B₁) (hb₂ : ∀ y, ‖F₂ y‖ ≤ B₂)
    (a b : Paper.Overlap) (x s : ℝ) (W : C(Paper.Overlap,ℝ)) :
    ‖transitionAverageIntegrand β μ F₁ F₂ a b x s W‖ ≤ β^2/2*B₂+β^2*B₁ := by
  let t := elapsedPoint a b s
  let Y := scalarFutureEndpointExtended β μ a (projIcc 0 1 zero_le_one t) x W
  change ‖β^2/2*F₂ Y + β^2*parisiCDF μ t*parisiGradient β μ (t,Y)*F₁ Y‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (show 0 ≤ β^2/2 by positivity),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (parisiCDF_nonneg _ _))]
  refine add_le_add (mul_le_mul_of_nonneg_left (hb₂ _) (by positivity)) (mul_le_mul ?_ (hb₁ _) (norm_nonneg _) (sq_nonneg _))
  exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (parisiCDF_nonneg _ _))
    (norm_parisiGradient_le_one _ _ _)).trans
    ((mul_le_mul_of_nonneg_left (parisiCDF_le_one _ _) (sq_nonneg _)).trans_eq (mul_one _))

theorem transitionAverageSource_bound (β : ℝ) (μ : Paper.ParisiMeasure)
    {F₁ F₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (hb₁ : ∀ y, ‖F₁ y‖ ≤ B₁) (hb₂ : ∀ y, ‖F₂ y‖ ≤ B₂)
    (a b : Paper.Overlap) (x : ℝ) :
    ‖transitionAverageSource β μ F₁ F₂ a b x‖ ≤ β^2/2*B₂+β^2*B₁ := by
  unfold transitionAverageSource
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := β^2/2*B₂+β^2*B₁) ?_).trans_eq (by norm_num)
  intro s _
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure)
      (.of_forall (transitionAverageIntegrand_bound β μ hb₁ hb₂ a b x s))

theorem continuous_transitionAverageSource_field (β : ℝ) (μ : Paper.ParisiMeasure)
    {F₁ F₂ : ℝ → ℝ} (h₁ : Continuous F₁) (h₂ : Continuous F₂)
    {B₁ B₂ : ℝ} (hb₁ : ∀ y, ‖F₁ y‖ ≤ B₁) (hb₂ : ∀ y, ‖F₂ y‖ ≤ B₂)
    (a b : Paper.Overlap) :
    Continuous (transitionAverageSource β μ F₁ F₂ a b) := by
  let C := β^2/2*B₂+β^2*B₁
  let Z (x s : ℝ) (W : C(Paper.Overlap,ℝ)) := transitionAverageIntegrand β μ F₁ F₂ a b x s W
  have hmeas (x : ℝ) : Measurable (Function.uncurry (Z x)) :=
    transitionAverageIntegrand_meas β μ h₁.measurable h₂.measurable a b x
  have hbound (x s : ℝ) (W : C(Paper.Overlap,ℝ)) : ‖Z x s W‖ ≤ C :=
    transitionAverageIntegrand_bound β μ hb₁ hb₂ a b x s W
  have hc (s : ℝ) (W : C(Paper.Overlap,ℝ)) : Continuous (fun x => Z x s W) := by
    let t := elapsedPoint a b s
    let Y (x : ℝ) := scalarFutureEndpointExtended β μ a (projIcc 0 1 zero_le_one t) x W
    have harg : Continuous (fun x : ℝ => ((μ,a,projIcc 0 1 zero_le_one t,x),W) :
        _ → ScalarFutureParameters × C(Paper.Overlap,ℝ)) := by fun_prop
    have hY : Continuous Y := by
      convert! (continuous_scalarFutureEndpointExtended β).comp harg using 1
    have hg : Continuous (fun x => parisiGradient β μ (t,Y x)) :=
      (continuous_parisiGradient β μ).comp (continuous_const.prodMk hY)
    exact ((h₂.comp hY).const_mul (β^2/2)).add
      ((hg.const_mul (β^2*parisiCDF μ t)).mul (h₁.comp hY))
  unfold transitionAverageSource
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => C)
  · intro x
    exact (hmeas x).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · exact fun x => .of_forall fun s _ => by
      simpa only [probReal_univ,mul_one] using
        norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (.of_forall fun W => hbound x s W)
  · exact intervalIntegrable_const
  · exact .of_forall fun s _ => continuous_of_dominated (μ := canonicalWienerMeasure) (bound := fun _ => C)
      (fun x => ((hmeas x).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (fun x => .of_forall fun W => hbound x s W) (integrable_const _) (.of_forall (hc s))

theorem scalarTransition_sub_eq_averageSource (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    {B₀ B₁ B₂ : ℝ} (hb₀ : ∀ x, ‖F x‖ ≤ B₀) (hb₁ : ∀ x, ‖deriv F x‖ ≤ B₁)
    (hb₂ : ∀ x, ‖iteratedDeriv 2 F x‖ ≤ B₂) (x : ℝ) :
    scalarTransitionExpectation β μ a b hab F x-F x =
      ((b:ℝ)-a)*transitionAverageSource β μ (deriv F) (iteratedDeriv 2 F) a b x := by
  let u := (b:ℝ)-a
  let X := canonicalParisiRestartState β x μ a a.property.1
  let G (r : ℝ) := ∫ ω, fixedPayoffSource β μ F ((a:ℝ)+r) (X r.toNNReal ω) ∂canonicalBrownianMeasure
  have h := scalarTransition_fixedPayoff_increment β hβ μ a a b le_rfl hab F hF hb₀ hb₁ hb₂ x
  rw [scalarTransitionExpectation_self β hβ μ a F hF.continuous.measurable x,sub_self] at h
  change scalarTransitionExpectation β μ a b hab F x-F x = ∫ r in (0:ℝ)..u, G r at h
  have hj := intervalIntegral.smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1) G u
  rw [zero_mul,one_mul,smul_eq_mul] at hj
  rw [h,←hj]
  congr 1
  unfold transitionAverageSource
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have ht := elapsedPoint_mem a b hab hs
  let t : Paper.Overlap := ⟨elapsedPoint a b s,⟨a.property.1.trans ht.1,ht.2.trans b.property.2⟩⟩
  have hat : a ≤ t := ht.1
  have htπ : projIcc 0 1 zero_le_one (elapsedPoint a b s) = t := projIcc_of_mem zero_le_one t.property
  let U (W : C(Paper.Overlap,ℝ)) := transitionAverageIntegrand β μ (deriv F) (iteratedDeriv 2 F) a b x s W
  have harg : Measurable (fun W : C(Paper.Overlap,ℝ) => (s,W)) := measurable_const.prodMk measurable_id
  have hder : Measurable (deriv F) := by
    simpa only [iteratedDeriv_one] using (hF.continuous_iteratedDeriv 1 (by norm_num)).measurable
  have hU : Measurable U := by
    convert! (transitionAverageIntegrand_meas β μ hder
      (hF.continuous_iteratedDeriv 2 (by norm_num)).measurable a b x).comp harg using 1
  change G (s*u) = ∫ W, U W ∂canonicalWienerMeasure
  have htime : (t:ℝ)-a = s*u := by unfold t elapsedPoint u; ring
  have hmap : (∫ W, U W ∂canonicalWienerMeasure) =
      ∫ ω, U (canonicalBrownianPath ω) ∂canonicalBrownianMeasure :=
    integral_map measurable_canonicalBrownianPath.aemeasurable hU.aestronglyMeasurable
  rw [hmap]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  have hYY : scalarFutureEndpointExtended β μ a (projIcc 0 1 zero_le_one (elapsedPoint a b s)) x
      (canonicalBrownianPath ω) = X (s*u).toNNReal ω := by
    rw [htπ,scalarFutureEndpointExtended_eq β μ a t hat,scalarRestartEndpoint_canonical β μ a t hat]
    rw [htime]
  have hT : (a:ℝ)+s*u = elapsedPoint a b s := rfl
  dsimp only [U,transitionAverageIntegrand,fixedPayoffSource]
  rw [hYY,hT]

theorem continuousAt_transitionAverageSource_of_tie {A : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    (β : ℝ) (μ : Paper.ParisiMeasure) (F₁ F₂ : A → ℝ → ℝ)
    (h₁ : Continuous (Function.uncurry F₁)) (h₂ : Continuous (Function.uncurry F₂))
    {B₁ B₂ : ℝ} (hb₁ : ∀ p y, ‖F₁ p y‖ ≤ B₁) (hb₂ : ∀ p y, ‖F₂ p y‖ ≤ B₂)
    (a b : A → Paper.Overlap) (x : A → ℝ) (ha : Continuous a) (hb : Continuous b) (hx : Continuous x)
    {p : A} (htie : a p = b p) (hCDF : ContinuousAt (parisiCDF μ) (a p:ℝ)) :
    ContinuousAt (fun p => transitionAverageSource β μ (F₁ p) (F₂ p) (a p) (b p) (x p)) p ∧
      transitionAverageSource β μ (F₁ p) (F₂ p) (a p) (b p) (x p) =
        β^2/2*F₂ p (x p)+β^2*parisiCDF μ (a p)*parisiGradient β μ (a p,x p)*F₁ p (x p) := by
  let Z (p : A) (s : ℝ) (W : C(Paper.Overlap,ℝ)) :=
    transitionAverageIntegrand β μ (F₁ p) (F₂ p) (a p) (b p) (x p) s W
  let C := β^2/2*B₂+β^2*B₁
  have hmeas (p : A) : Measurable (Function.uncurry (Z p)) := by
    have hf₁ : Continuous (F₁ p) := h₁.comp (continuous_const.prodMk continuous_id)
    have hf₂ : Continuous (F₂ p) := h₂.comp (continuous_const.prodMk continuous_id)
    exact transitionAverageIntegrand_meas β μ hf₁.measurable hf₂.measurable (a p) (b p) (x p)
  have hbound (p : A) (s : ℝ) (W : C(Paper.Overlap,ℝ)) : ‖Z p s W‖ ≤ C :=
    transitionAverageIntegrand_bound β μ (hb₁ p) (hb₂ p) (a p) (b p) (x p) s W
  have htime (s : ℝ) : Continuous (fun p => elapsedPoint (a p) (b p) s) := by
    unfold elapsedPoint
    exact (continuous_subtype_val.comp ha).add (continuous_const.mul
      ((continuous_subtype_val.comp hb).sub (continuous_subtype_val.comp ha)))
  have htime₀ (s : ℝ) : elapsedPoint (a p) (b p) s = a p := by rw [←htie]; simp [elapsedPoint]
  have hZ (s : ℝ) (W : C(Paper.Overlap,ℝ)) : ContinuousAt (fun p => Z p s W) p := by
    let Y (p : A) := scalarFutureEndpointExtended β μ (a p)
      (projIcc 0 1 zero_le_one (elapsedPoint (a p) (b p) s)) (x p) W
    have harg : Continuous (fun p => ((μ,a p,projIcc 0 1 zero_le_one (elapsedPoint (a p) (b p) s),x p),W) :
        _ → ScalarFutureParameters × C(Paper.Overlap,ℝ)) :=
      (continuous_const.prodMk (ha.prodMk ((continuous_projIcc.comp (htime s)).prodMk hx))).prodMk continuous_const
    have hY : Continuous Y := by
      convert! (continuous_scalarFutureEndpointExtended β).comp harg using 1
    have hA : ContinuousAt (fun p => parisiCDF μ (elapsedPoint (a p) (b p) s)) p :=
      hCDF.comp_of_eq (htime s).continuousAt (htime₀ s)
    have hG : Continuous (fun p => parisiGradient β μ (elapsedPoint (a p) (b p) s,Y p)) :=
      (continuous_parisiGradient β μ).comp ((htime s).prodMk hY)
    have h₁' : Continuous (fun p => F₁ p (Y p)) := h₁.comp (continuous_id.prodMk hY)
    have h₂' : Continuous (fun p => F₂ p (Y p)) := h₂.comp (continuous_id.prodMk hY)
    exact (h₂'.continuousAt.const_mul (β^2/2)).add
      (((hA.const_mul (β^2)).mul hG.continuousAt).mul h₁'.continuousAt)
  constructor
  · apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C)
    · exact .of_forall fun p => (hmeas p).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact .of_forall fun p => .of_forall fun s _ => by
        simpa only [probReal_univ,mul_one] using
          norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (.of_forall fun W => hbound p s W)
    · exact intervalIntegrable_const
    · exact .of_forall fun s _ => continuousAt_of_dominated (μ := canonicalWienerMeasure) (bound := fun _ => C)
        (.of_forall fun p => ((hmeas p).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (.of_forall fun p => .of_forall fun W => hbound p s W) (integrable_const _) (.of_forall (hZ s))
  · unfold transitionAverageSource
    trans ∫ _ in (0:ℝ)..1, (β^2/2*F₂ p (x p)+β^2*parisiCDF μ (a p)*parisiGradient β μ (a p,x p)*F₁ p (x p))
    · apply intervalIntegral.integral_congr
      intro s _
      have he : ∀ᵐ W ∂canonicalWienerMeasure,
          transitionAverageIntegrand β μ (F₁ p) (F₂ p) (a p) (b p) (x p) s W =
            β^2/2*F₂ p (x p)+β^2*parisiCDF μ (a p)*parisiGradient β μ (a p,x p)*F₁ p (x p) := by
        filter_upwards [canonicalWiener_zero_ae] with W hW
        change W ⟨0,by norm_num⟩ = 0 at hW
        simp only [transitionAverageIntegrand,htime₀ s,
          projIcc_of_mem zero_le_one (a p).property,scalarFutureEndpointExtended_eq β μ _ _ le_rfl,
          scalarPhysicalRestartEndpoint_self,hW,mul_zero,add_zero]
      simpa only [integral_const,probReal_univ,one_smul] using integral_congr_ae he
    · simp

end
end SKSharp.Scalar
