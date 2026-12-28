module
public import KConditional

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativeFollowup Filter
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

private theorem dynkinSource_self_restart (β : ℝ) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a : Paper.Overlap) (x : ℝ) (s : ℝ) (hs : s ∈ Icc 0 (1-(a:ℝ)))
    (ω : Paper.BrownianSample) :
    let X := canonicalParisiRestartState β x μ a a.property.1
    let d := canonicalParisiRestartDrift β x μ a a.property.1
    scalarDynkinSource X d β β μ P a s ω =
      β^2*(scalarDynkinField X β μ (momentDrift0 P) a s ω +
        parisiCDF μ ((a:ℝ)+s)*scalarDynkinField X β μ (momentDrift1 P) a s ω) := by
  dsimp only
  rw [scalarDynkinSource,canonicalParisiRestartDrift_eq β x μ a a.property.1 s.toNNReal (by
    rw [Real.coe_toNNReal _ hs.1]; linarith only [hs.2,a.property.1]),Real.coe_toNNReal _ hs.1]
  simp only [scalarDynkinField,dynkinTransportPolynomial,polynomialJetField,map_sub,map_mul,
    MvPolynomial.eval_X,zero_add,parisiSpatialJet_one,sub_self,zero_div,zero_mul,add_zero]
  ring

private theorem conditionalMoment_integrable_canonical (β : ℝ) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a : Paper.Overlap) (x s : ℝ) :
    Integrable (scalarDynkinField (canonicalParisiRestartState β x μ a a.property.1) β μ P a s)
      canonicalBrownianMeasure :=
  integrable_scalarDynkinField (boundedDriftItoCharacteristics_canonicalParisiRestartState β x μ a a.property.1)
    β μ P a s

theorem conditionalMoment_end_increment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a c b : Paper.Overlap) (hac : a ≤ c) (hcb : c ≤ b) (x : ℝ) :
    conditionalMoment β μ P a b x - conditionalMoment β μ P a c x =
      ∫ t in (c:ℝ)..(b:ℝ), β^2*(
        conditionalMoment β μ (momentDrift0 P) a (projIcc 0 1 zero_le_one t) x +
        parisiCDF μ t*conditionalMoment β μ (momentDrift1 P) a (projIcc 0 1 zero_le_one t) x) := by
  let X := canonicalParisiRestartState β x μ a a.property.1
  let d := canonicalParisiRestartDrift β x μ a a.property.1
  let U (t : ℝ) := β^2*(conditionalMoment β μ (momentDrift0 P) a (projIcc 0 1 zero_le_one t) x +
    parisiCDF μ t*conditionalMoment β μ (momentDrift1 P) a (projIcc 0 1 zero_le_one t) x)
  have hac' : (a:ℝ) ≤ c := hac
  have hib : (b:ℝ)-a ≤ 1-a := sub_le_sub_right b.property.2 _
  have hlr : (c:ℝ)-a ≤ (b:ℝ)-a := sub_le_sub_right (show (c:ℝ) ≤ b from hcb) _
  have h := scalarDynkin_interval
    (boundedDriftItoCharacteristics_canonicalParisiRestartState β x μ a a.property.1)
    β hβ μ P a.property (sub_nonneg.mpr hac') hlr hib
  rw [conditionalMoment_eq_canonical β hβ μ P a b (hac.trans hcb),
    conditionalMoment_eq_canonical β hβ μ P a c hac,h]
  change (∫ s in ((c:ℝ)-a)..((b:ℝ)-a), ∫ ω, scalarDynkinSource X d β β μ P a s ω
    ∂canonicalBrownianMeasure) = ∫ t in (c:ℝ)..(b:ℝ), U t
  have he := intervalIntegral.integral_comp_add_left (a := (c:ℝ)-a) (b := (b:ℝ)-a) U (a:ℝ)
  simp only [add_sub_cancel] at he
  rw [←he]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hlr] at hs
  have hs' : s ∈ Icc 0 (1-(a:ℝ)) := ⟨(sub_nonneg.mpr hac').trans hs.1,hs.2.trans hib⟩
  have htime : (a:ℝ)+s ∈ Icc 0 1 := ⟨by linarith only [a.property.1,hs'.1],by linarith only [hs'.2]⟩
  let t : Paper.Overlap := ⟨(a:ℝ)+s,htime⟩
  have hat : a ≤ t := by change (a:ℝ) ≤ a+s; linarith only [hs'.1]
  have hπ : projIcc 0 1 zero_le_one ((a:ℝ)+s) = t := projIcc_of_mem zero_le_one htime
  have hcond (Q : MomentPolynomial) : conditionalMoment β μ Q a t x =
      ∫ ω, scalarDynkinField X β μ Q a s ω ∂canonicalBrownianMeasure := by
    rw [conditionalMoment_eq_canonical β hβ μ Q a t hat]
    change scalarDynkinMoment canonicalBrownianMeasure X β μ Q a ((a:ℝ)+s-a) = _
    simp only [add_sub_cancel_left,scalarDynkinMoment]
  have hsrc (ω : Paper.BrownianSample) : scalarDynkinSource X d β β μ P a s ω =
      β^2*(scalarDynkinField X β μ (momentDrift0 P) a s ω+
        parisiCDF μ ((a:ℝ)+s)*scalarDynkinField X β μ (momentDrift1 P) a s ω) :=
    dynkinSource_self_restart β μ P a x s hs' ω
  simp only [hsrc,U,hπ,hcond]
  rw [integral_const_mul,integral_add (conditionalMoment_integrable_canonical β μ (momentDrift0 P) a x s)
    ((conditionalMoment_integrable_canonical β μ (momentDrift1 P) a x s).const_mul _),integral_const_mul]

theorem conditionalDerivative_end_increment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a c b : Paper.Overlap) (hac : a ≤ c) (hcb : c ≤ b) (x : ℝ) :
    conditionalDerivative β μ P a b x - conditionalDerivative β μ P a c x =
      ∫ t in (c:ℝ)..(b:ℝ), β^2*(
        conditionalDerivative β μ (momentDrift0 P) a (projIcc 0 1 zero_le_one t) x +
        parisiCDF μ t*conditionalDerivative β μ (momentDrift1 P) a (projIcc 0 1 zero_le_one t) x) := by
  let π : ℝ → Paper.Overlap := projIcc 0 1 zero_le_one
  let ν := volume.restrict (Ioc (c:ℝ) (b:ℝ))
  let U (z t : ℝ) := β^2*(conditionalMoment β μ (momentDrift0 P) a (π t) z +
    parisiCDF μ t*conditionalMoment β μ (momentDrift1 P) a (π t) z)
  let U₁ (z t : ℝ) := β^2*(conditionalDerivative β μ (momentDrift0 P) a (π t) z +
    parisiCDF μ t*conditionalDerivative β μ (momentDrift1 P) a (π t) z)
  have hA (t : ℝ) : ‖parisiCDF μ t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (parisiCDF_nonneg μ t)]
    exact parisiCDF_le_one μ t
  have hU (z : ℝ) : Measurable (U z) := by
    have harg : Continuous (fun t => (a,π t,z)) := by dsimp only [π]; fun_prop
    exact measurable_const.mul (((continuous_conditionalMoment β μ _).comp harg).measurable.add
      ((parisiCDF_measurable μ).mul ((continuous_conditionalMoment β μ _).comp harg).measurable))
  have hU₁ (z : ℝ) : Measurable (U₁ z) := by
    have harg : Continuous (fun t => (a,π t,z)) := by dsimp only [π]; fun_prop
    exact measurable_const.mul (((continuous_conditionalDerivative β hβ μ _).comp harg).measurable.add
      ((parisiCDF_measurable μ).mul ((continuous_conditionalDerivative β hβ μ _).comp harg).measurable))
  have hi : Integrable (U x) ν := by
    let B₀ := β^2*(uniformPolynomialMomentBound β (momentDrift0 P)+
      uniformPolynomialMomentBound β (momentDrift1 P))
    refine (integrable_const B₀).mono' (hU x).aestronglyMeasurable (.of_forall fun t => ?_)
    rw [show U x t = _ from rfl,norm_mul,Real.norm_of_nonneg (sq_nonneg β)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      (conditionalMoment_bound β μ _ a (π t) x) ?_)) (sq_nonneg β)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA t)).trans (conditionalMoment_bound β μ _ a (π t) x)
  let B₁ (Q : MomentPolynomial) := uniformPolynomialMomentBound β (polynomialSpatialDerivative Q)*Real.exp (β^2)
  let B := β^2*(B₁ (momentDrift0 P)+B₁ (momentDrift1 P))
  have hb (z t : ℝ) : ‖U₁ z t‖ ≤ B := by
    rw [show U₁ z t = _ from rfl,norm_mul,Real.norm_of_nonneg (sq_nonneg β)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      (conditionalDerivative_bound β μ _ a (π t) z) ?_)) (sq_nonneg β)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA t)).trans
      (conditionalDerivative_bound β μ _ a (π t) z)
  have hdiff : ∀ᵐ t ∂ν, ∀ z ∈ univ, HasDerivAt (fun y => U y t) (U₁ z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z _
    have htt : t ∈ Icc (0:ℝ) 1 := ⟨c.property.1.trans ht.1.le,ht.2.trans b.property.2⟩
    have hπ : (π t : ℝ) = t := by rw [show π t = ⟨t,htt⟩ from projIcc_of_mem zero_le_one htt]
    have hac' : (a:ℝ) ≤ c := hac
    have hlev : a ≤ π t := by change (a:ℝ) ≤ (π t:ℝ); rw [hπ]; exact hac'.trans ht.1.le
    exact (((hasDerivAt_conditionalMoment β hβ μ _ a (π t) hlev z).add
      ((hasDerivAt_conditionalMoment β hβ μ _ a (π t) hlev z).const_mul (parisiCDF μ t))).const_mul (β^2))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := U) (F' := U₁) (bound := fun _ => B) (s := univ) (univ_mem : univ ∈ nhds x)
    (.of_forall fun z => (hU z).aestronglyMeasurable) hi (hU₁ x).aestronglyMeasurable
    (.of_forall fun t z _ => hb z t) (integrable_const _) hdiff).2
  have hleft := (hasDerivAt_conditionalMoment β hβ μ P a b (hac.trans hcb) x).sub
    (hasDerivAt_conditionalMoment β hβ μ P a c hac x)
  have he : (fun z => conditionalMoment β μ P a b z - conditionalMoment β μ P a c z) =
      fun z => ∫ t, U z t ∂ν := by
    funext z
    rw [conditionalMoment_end_increment β hβ μ P a c b hac hcb z,intervalIntegral.integral_of_le hcb]
  change HasDerivAt (fun z => conditionalMoment β μ P a b z - conditionalMoment β μ P a c z)
    (conditionalDerivative β μ P a b x - conditionalDerivative β μ P a c x) x at hleft
  rw [he] at hleft
  rw [intervalIntegral.integral_of_le hcb]
  exact hleft.unique hd

theorem conditionalDerivative_end_lip (β : ℝ) (hβ : β ≠ 0) (P : MomentPolynomial) :
    ∃ K : ℝ≥0, ∀ (μ : Paper.ParisiMeasure) (a c b : Paper.Overlap), a ≤ c → a ≤ b → ∀ x : ℝ,
      dist (conditionalDerivative β μ P a b x) (conditionalDerivative β μ P a c x) ≤
        K * dist b c := by
  let B₁ (Q : MomentPolynomial) := uniformPolynomialMomentBound β (polynomialSpatialDerivative Q)*Real.exp (β^2)
  let K := β^2*(B₁ (momentDrift0 P)+B₁ (momentDrift1 P))
  have hK : 0 ≤ K := by
    unfold K B₁
    exact mul_nonneg (sq_nonneg _) (add_nonneg
      (mul_nonneg (uniformPolynomialMomentBound_nonneg _ _) (Real.exp_pos _).le)
      (mul_nonneg (uniformPolynomialMomentBound_nonneg _ _) (Real.exp_pos _).le))
  refine ⟨⟨K,hK⟩,?_⟩
  intro μ
  have step (a c b : Paper.Overlap) (hac : a ≤ c) (hcb : c ≤ b) (x : ℝ) :
      dist (conditionalDerivative β μ P a b x) (conditionalDerivative β μ P a c x) ≤
        K * dist b c := by
    rw [dist_eq_norm,conditionalDerivative_end_increment β hβ μ P a c b hac hcb x,
      show dist b c = |(b:ℝ)-c| from Real.dist_eq _ _]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    let u := projIcc (0:ℝ) 1 zero_le_one t
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg β)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg β)
    refine (norm_add_le _ _).trans (add_le_add
      (conditionalDerivative_bound β μ _ a u x) ?_)
    rw [norm_mul]
    have hA : ‖parisiCDF μ t‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (parisiCDF_nonneg μ t)]
      exact parisiCDF_le_one μ t
    exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans (conditionalDerivative_bound β μ _ a u x)
  intro a c b hac hab x
  change _ ≤ K*dist b c
  rcases le_total c b with hcb | hbc
  · exact step a c b hac hcb x
  · simpa only [dist_comm] using step a b c hab hbc x

end
end SKSharp.Scalar
