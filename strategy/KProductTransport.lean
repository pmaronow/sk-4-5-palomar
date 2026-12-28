module
public import KContinuation

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped NNReal Topology ContDiff

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

def conditionalProductMean (β : ℝ) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (a c d : Paper.Overlap) (x t : ℝ) : ℝ :=
  let b := max a (kernelLevel t)
  compactTransition β μ a b (fun y =>
    conditionalMoment β μ P b (max b c) y*conditionalMoment β μ Q b (max b d) y) x

theorem conditionalProductMean_eval (β : ℝ) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (a c d b : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (hbd : b ≤ d) (x : ℝ) :
    conditionalProductMean β μ P Q a c d x b =
      compactTransition β μ a b (fun y => conditionalMoment β μ P b c y*conditionalMoment β μ Q b d y) x := by
  simp only [conditionalProductMean,kernelLevel,projIcc_of_mem zero_le_one b.property,
    max_eq_right hab,max_eq_right hbc,max_eq_right hbd]

theorem continuous_conditionalProductMean (β : ℝ) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (a c d : Paper.Overlap) (x : ℝ) : Continuous (conditionalProductMean β μ P Q a c d x) := by
  let b (t : ℝ) := max a (kernelLevel t)
  have hb : Continuous b := continuous_const.max continuous_projIcc
  have h (R : MomentPolynomial) (q : Paper.Overlap) :
      Continuous (fun z : ℝ×ℝ => conditionalMoment β μ R (b z.1) (max (b z.1) q) z.2) := by
    have harg : Continuous (fun z : ℝ×ℝ => (b z.1,max (b z.1) q,z.2)) :=
      (hb.comp continuous_fst).prodMk (((hb.max continuous_const).comp continuous_fst).prodMk continuous_snd)
    simpa only [Function.comp_def] using (continuous_conditionalMoment β μ R).comp harg
  unfold conditionalProductMean
  exact continuous_compactTransition_family β (fun _ => μ) continuous_const (fun _ => a) b continuous_const hb
    (fun _ => x) continuous_const (fun t y =>
      conditionalMoment β μ P (b t) (max (b t) c) y*conditionalMoment β μ Q (b t) (max (b t) d) y)
    ((h P c).mul (h Q d)) (B := uniformPolynomialMomentBound β P*uniformPolynomialMomentBound β Q)
    (fun t y => by
      rw [norm_mul]
      exact mul_le_mul (conditionalMoment_bound β μ P (b t) (max (b t) c) y)
        (conditionalMoment_bound β μ Q (b t) (max (b t) d) y) (norm_nonneg _)
        (uniformPolynomialMomentBound_nonneg β P))

private def covPayoff₀ (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial) (c b : Paper.Overlap) :=
  conditionalMoment β μ P b (max b c)

private def covPayoff₁ (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial) (c b : Paper.Overlap) :=
  conditionalDerivative β μ P b (max b c)

private def covPayoff₂ (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial) (c b : Paper.Overlap) :=
  conditionalSecondDerivative β μ P b (max b c)

private abbrev covBound₀ := uniformPolynomialMomentBound
private abbrev covBound₁ := kernelBound
private def covBound₂ (β : ℝ) (P : MomentPolynomial) :=
  uniformPolynomialMomentBound β (polynomialSpatialDerivative (polynomialSpatialDerivative P))*(Real.exp (β^2))^2 +
    uniformPolynomialMomentBound β (polynomialSpatialDerivative P)*
      (β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2)

private theorem covPayoff₀_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (c b : Paper.Overlap) (x : ℝ) : ‖covPayoff₀ β μ P c b x‖ ≤ covBound₀ β P :=
  conditionalMoment_bound β μ P b (max b c) x

private theorem covPayoff₁_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (c b : Paper.Overlap) (x : ℝ) : ‖covPayoff₁ β μ P c b x‖ ≤ covBound₁ β P :=
  conditionalDerivative_bound β μ P b (max b c) x

private theorem covPayoff₂_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (c b : Paper.Overlap) (x : ℝ) : ‖covPayoff₂ β μ P c b x‖ ≤ covBound₂ β P :=
  conditionalSecondDerivative_bounded β μ P b (max b c) (le_max_left _ _) x

private theorem continuous_covPayoff₀ (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial) (c : Paper.Overlap) :
    Continuous (fun z : Paper.Overlap×ℝ => covPayoff₀ β μ P c z.1 z.2) := by
  have h : Continuous (fun z : Paper.Overlap×ℝ => (z.1,max z.1 c,z.2)) := by fun_prop
  simpa only [Function.comp_def,covPayoff₀] using (continuous_conditionalMoment β μ P).comp h

private theorem continuous_covPayoff₁ (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (c : Paper.Overlap) :
    Continuous (fun z : Paper.Overlap×ℝ => covPayoff₁ β μ P c z.1 z.2) := by
  have h : Continuous (fun z : Paper.Overlap×ℝ => (z.1,max z.1 c,z.2)) := by fun_prop
  simpa only [Function.comp_def,covPayoff₁] using (continuous_conditionalDerivative β hβ μ P).comp h

private theorem continuous_covPayoff₂ (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (c : Paper.Overlap) :
    Continuous (fun z : Paper.Overlap×ℝ => covPayoff₂ β μ P c z.1 z.2) := by
  have h : Continuous (fun z : Paper.Overlap×ℝ => (z.1,c,z.2)) := by fun_prop
  convert! (continuous_conditionalSecondDerivative_ordered β hβ μ P).comp h using 1

private def productCovAverage (β : ℝ) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (a b c d : Paper.Overlap) (x : ℝ) : ℝ :=
  transitionCovarianceAverage β μ (covPayoff₀ β μ P c b) (covPayoff₁ β μ P c b) (covPayoff₂ β μ P c b)
    (covPayoff₀ β μ Q d b) (covPayoff₁ β μ Q d b) (covPayoff₂ β μ Q d b) a b x

private theorem productCovAverage_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial) :
    ∃ B : ℝ, ∀ a b c d x, ‖productCovAverage β μ P Q a b c d x‖ ≤ B := by
  let U := β^2/2*covBound₂ β P+β^2*covBound₁ β P
  let V := β^2/2*covBound₂ β Q+β^2*covBound₁ β Q
  refine ⟨β^2/2*(covBound₂ β P*covBound₀ β Q+2*covBound₁ β P*covBound₁ β Q+covBound₀ β P*covBound₂ β Q)+
    β^2*(covBound₁ β P*covBound₀ β Q+covBound₀ β P*covBound₁ β Q)+covBound₀ β P*V+covBound₀ β Q*U+U*V,?_⟩
  intro a b c d x
  exact transitionCovarianceAverage_bound β μ _ _ _ _ _ _ a b x
    (covPayoff₀_bound β μ P c b) (covPayoff₁_bound β μ P c b) (covPayoff₂_bound β μ P c b)
    (covPayoff₀_bound β μ Q d b) (covPayoff₁_bound β μ Q d b) (covPayoff₂_bound β μ Q d b)

private theorem continuous_productCovAverage_field (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P Q : MomentPolynomial) (a b c d : Paper.Overlap) :
    Continuous (productCovAverage β μ P Q a b c d) := by
  have h : Continuous (fun x : ℝ => (b,x)) := continuous_const.prodMk continuous_id
  have h₀ (R : MomentPolynomial) (q : Paper.Overlap) : Continuous (covPayoff₀ β μ R q b) := by
    simpa only [Function.comp_def] using (continuous_covPayoff₀ β μ R q).comp h
  have h₁ (R : MomentPolynomial) (q : Paper.Overlap) : Continuous (covPayoff₁ β μ R q b) := by
    simpa only [Function.comp_def] using (continuous_covPayoff₁ β hβ μ R q).comp h
  have h₂ (R : MomentPolynomial) (q : Paper.Overlap) : Continuous (covPayoff₂ β μ R q b) := by
    simpa only [Function.comp_def] using (continuous_covPayoff₂ β hβ μ R q).comp h
  exact continuous_transitionCovarianceAverage_field β μ a b _ _ _ _ _ _
    (h₀ P c) (h₁ P c) (h₂ P c) (h₀ Q d) (h₁ Q d) (h₂ Q d)
    (covPayoff₀_bound β μ P c b) (covPayoff₁_bound β μ P c b) (covPayoff₂_bound β μ P c b)
    (covPayoff₀_bound β μ Q d b) (covPayoff₁_bound β μ Q d b) (covPayoff₂_bound β μ Q d b)

private theorem productCovAverage_tie (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P Q : MomentPolynomial) (c d : Paper.Overlap) (a b : ℝ → Paper.Overlap) (x : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hx : Continuous x) {t : ℝ}
    (htie : a t = b t) (hCDF : ContinuousAt (parisiCDF μ) (a t:ℝ)) :
    ContinuousAt (fun s => productCovAverage β μ P Q (a s) (b s) c d (x s)) t ∧
      productCovAverage β μ P Q (a t) (b t) c d (x t) =
        β^2*covPayoff₁ β μ P c (b t) (x t)*covPayoff₁ β μ Q d (b t) (x t) := by
  have h : Continuous (fun z : ℝ×ℝ => (b z.1,z.2)) := (hb.comp continuous_fst).prodMk continuous_snd
  have h₀ (R : MomentPolynomial) (q : Paper.Overlap) :
      Continuous (Function.uncurry (fun s => covPayoff₀ β μ R q (b s))) := by
    simpa only [Function.uncurry_def,Function.comp_def] using (continuous_covPayoff₀ β μ R q).comp h
  have h₁ (R : MomentPolynomial) (q : Paper.Overlap) :
      Continuous (Function.uncurry (fun s => covPayoff₁ β μ R q (b s))) := by
    simpa only [Function.uncurry_def,Function.comp_def] using (continuous_covPayoff₁ β hβ μ R q).comp h
  have h₂ (R : MomentPolynomial) (q : Paper.Overlap) :
      Continuous (Function.uncurry (fun s => covPayoff₂ β μ R q (b s))) := by
    simpa only [Function.uncurry_def,Function.comp_def] using (continuous_covPayoff₂ β hβ μ R q).comp h
  exact continuousAt_transitionCovarianceAverage_of_tie β μ
    (fun s => covPayoff₀ β μ P c (b s)) (fun s => covPayoff₁ β μ P c (b s)) (fun s => covPayoff₂ β μ P c (b s))
    (fun s => covPayoff₀ β μ Q d (b s)) (fun s => covPayoff₁ β μ Q d (b s)) (fun s => covPayoff₂ β μ Q d (b s))
    (h₀ P c) (h₁ P c) (h₂ P c) (h₀ Q d) (h₁ Q d) (h₂ Q d)
    (fun s => covPayoff₀_bound β μ P c (b s)) (fun s => covPayoff₁_bound β μ P c (b s))
    (fun s => covPayoff₂_bound β μ P c (b s))
    (fun s => covPayoff₀_bound β μ Q d (b s)) (fun s => covPayoff₁_bound β μ Q d (b s))
    (fun s => covPayoff₂_bound β μ Q d (b s))
    a b x ha hb hx htie hCDF

private theorem productMean_sub (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P Q : MomentPolynomial) (a b e c d : Paper.Overlap)
    (hab : a ≤ b) (hbe : b ≤ e) (hec : e ≤ c) (hed : e ≤ d) (x : ℝ) :
    conditionalProductMean β μ P Q a c d x e-conditionalProductMean β μ P Q a c d x b =
      ((e:ℝ)-b)*compactTransition β μ a b (productCovAverage β μ P Q b e c d) x := by
  let F := covPayoff₀ β μ P c e
  let F₁ := covPayoff₁ β μ P c e
  let F₂ := covPayoff₂ β μ P c e
  let G := covPayoff₀ β μ Q d e
  let G₁ := covPayoff₁ β μ Q d e
  let G₂ := covPayoff₂ β μ Q d e
  have hF : ContDiff ℝ 2 F := contDiff_conditionalMoment β hβ μ P e (max e c) (le_max_left _ _)
  have hG : ContDiff ℝ 2 G := contDiff_conditionalMoment β hβ μ Q e (max e d) (le_max_left _ _)
  have hF₁ : deriv F = F₁ := deriv_conditionalMoment β hβ μ P e (max e c) (le_max_left _ _)
  have hG₁ : deriv G = G₁ := deriv_conditionalMoment β hβ μ Q e (max e d) (le_max_left _ _)
  have hF₂ : iteratedDeriv 2 F = F₂ := iteratedDeriv_two_conditionalMoment β hβ μ P e (max e c) (le_max_left _ _)
  have hG₂ : iteratedDeriv 2 G = G₂ := iteratedDeriv_two_conditionalMoment β hβ μ Q e (max e d) (le_max_left _ _)
  have hprod : ∀ y, ‖(F*G) y‖ ≤ covBound₀ β P*covBound₀ β Q := by
    intro y
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (covPayoff₀_bound β μ P c e y) (covPayoff₀_bound β μ Q d e y)
      (norm_nonneg _) (uniformPolynomialMomentBound_nonneg β P)
  have hF' (y : ℝ) : conditionalMoment β μ P b c y = compactTransition β μ b e F y := by
    rw [compactTransition_of_le β μ hbe,conditionalMoment_semigroup β hβ μ P b e c hbe hec]
    simp only [F,covPayoff₀,max_eq_right hec]
  have hG' (y : ℝ) : conditionalMoment β μ Q b d y = compactTransition β μ b e G y := by
    rw [compactTransition_of_le β μ hbe,conditionalMoment_semigroup β hβ μ Q b e d hbe hed]
    simp only [G,covPayoff₀,max_eq_right hed]
  have hE (y : ℝ) : compactTransition β μ b e (F*G) y-
      compactTransition β μ b e F y*compactTransition β μ b e G y =
        ((e:ℝ)-b)*productCovAverage β μ P Q b e c d y := by
    simp only [compactTransition_of_le β μ hbe]
    have h := transition_covariance_eq_average β hβ μ b e hbe F G hF hG
      (covPayoff₀_bound β μ P c e) (by rw [hF₁]; exact covPayoff₁_bound β μ P c e)
      (by rw [hF₂]; exact covPayoff₂_bound β μ P c e) (covPayoff₀_bound β μ Q d e)
      (by rw [hG₁]; exact covPayoff₁_bound β μ Q d e)
      (by rw [hG₂]; exact covPayoff₂_bound β μ Q d e) y
    simpa only [productCovAverage,hF₁,hF₂,hG₁,hG₂,F,F₁,F₂,G,G₁,G₂] using h
  rw [conditionalProductMean_eval β μ P Q a c d e (hab.trans hbe) hec hed,
    conditionalProductMean_eval β μ P Q a c d b hab (hbe.trans hec) (hbe.trans hed)]
  simp only [hF',hG']
  have hfg : (fun y => conditionalMoment β μ P e c y*conditionalMoment β μ Q e d y) = F*G := by
    funext y
    simp only [F,G,covPayoff₀,max_eq_right hec,max_eq_right hed,Pi.mul_apply]
  rw [hfg,compactTransition_semigroup β hβ μ a b e hab hbe (hF.continuous.mul hG.continuous).measurable hprod]
  have hMF := measurable_compactTransition β hβ μ b e hF.continuous.measurable
  have hMG := measurable_compactTransition β hβ μ b e hG.continuous.measurable
  have hMM : Measurable (fun y => compactTransition β μ b e F y*compactTransition β μ b e G y) := by
    have he : compactTransition β μ b e F*compactTransition β μ b e G =
        (fun y => compactTransition β μ b e F y*compactTransition β μ b e G y) := rfl
    rw [←he]
    exact hMF.mul hMG
  rw [←compactTransition_sub β μ a b
    (measurable_compactTransition β hβ μ b e (hF.continuous.mul hG.continuous).measurable) hMM
    (compactTransition_bound β μ b e hprod) (A := covBound₀ β P*covBound₀ β Q)
    (B := covBound₀ β P*covBound₀ β Q) (fun y => ?_) x,funext hE,compactTransition_mulConst]
  rw [norm_mul]
  exact mul_le_mul (compactTransition_bound β μ b e (covPayoff₀_bound β μ P c e) y)
    (compactTransition_bound β μ b e (covPayoff₀_bound β μ Q d e) y) (norm_nonneg _)
    (uniformPolynomialMomentBound_nonneg β P)

theorem hasDerivAt_conditionalProductMean (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P Q : MomentPolynomial) (a c d : Paper.Overlap) (x : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (a:ℝ) (min (c:ℝ) (d:ℝ))) (hCDF : ContinuousAt (parisiCDF μ) t) :
    HasDerivAt (conditionalProductMean β μ P Q a c d x)
      (compactTransition β μ a (kernelLevel t) (fun y =>
        β^2*conditionalDerivative β μ P (kernelLevel t) c y*conditionalDerivative β μ Q (kernelLevel t) d y) x) t := by
  let u (s : ℝ) := max a (min (kernelLevel s) (kernelLevel t))
  let v (s : ℝ) := max a (max (kernelLevel s) (kernelLevel t))
  let B (s : ℝ) := compactTransition β μ a (u s) (productCovAverage β μ P Q (u s) (v s) c d) x
  have hu : Continuous u := continuous_const.max (continuous_projIcc.min continuous_const)
  have hv : Continuous v := continuous_const.max (continuous_projIcc.max continuous_const)
  have haut (s : ℝ) : a ≤ u s := le_max_left _ _
  have ht' : t ∈ Icc (0:ℝ) 1 :=
    ⟨a.property.1.trans ht.1.le,(ht.2.le.trans (min_le_left _ _)).trans c.property.2⟩
  have hπt : kernelLevel t = ⟨t,ht'⟩ := projIcc_of_mem zero_le_one ht'
  have haπ : a ≤ kernelLevel t := by rw [hπt]; exact ht.1.le
  have htu : u t = kernelLevel t := by simp only [u,min_self,max_eq_right haπ]
  have htv : v t = kernelLevel t := by simp only [v,max_self,max_eq_right haπ]
  have htie : u t = v t := htu.trans htv.symm
  have hCDF' : ContinuousAt (parisiCDF μ) (u t:ℝ) := by simpa only [htu,hπt] using hCDF
  let R (s : ℝ) (W : C(Paper.Overlap,ℝ)) := scalarFutureEndpointExtended β μ a (u s) x W
  have hR (W : C(Paper.Overlap,ℝ)) : Continuous (fun s => R s W) := by
    have h : Continuous (fun s => ((μ,a,u s,x),W) : ℝ → ScalarFutureParameters×C(Paper.Overlap,ℝ)) :=
      (continuous_const.prodMk (continuous_const.prodMk (hu.prodMk continuous_const))).prodMk continuous_const
    simpa only [R,Function.comp_def] using (continuous_scalarFutureEndpointExtended β).comp h
  have hRm (s : ℝ) : Measurable (R s) := by
    have h : Continuous (fun W : C(Paper.Overlap,ℝ) => ((μ,a,u s,x),W) :
        _ → ScalarFutureParameters×C(Paper.Overlap,ℝ)) := continuous_const.prodMk continuous_id
    simpa only [R,Function.comp_def] using ((continuous_scalarFutureEndpointExtended β).comp h).measurable
  have hBr (s : ℝ) : B s = ∫ W, productCovAverage β μ P Q (u s) (v s) c d (R s W) ∂canonicalWienerMeasure := by
    simp only [B,compactTransition_of_le β μ (haut s),scalarTransitionExpectation,R,
      scalarFutureEndpointExtended_eq β μ a (u s) (haut s)]
  have hB : ContinuousAt B t := by
    obtain ⟨C,hC⟩ := productCovAverage_bound β μ P Q
    rw [funext hBr]
    apply continuousAt_of_dominated (bound := fun _ => C)
    · exact .of_forall fun s => (((continuous_productCovAverage_field β hβ μ P Q (u s) (v s) c d).measurable).comp
        (hRm s)).aestronglyMeasurable
    · exact .of_forall fun s => .of_forall fun W => hC (u s) (v s) c d (R s W)
    · exact integrable_const _
    · exact .of_forall fun W => (productCovAverage_tie β hβ μ P Q c d u v (fun s => R s W)
        hu hv (hR W) htie hCDF').1
  have hBt : B t = compactTransition β μ a (kernelLevel t) (fun y =>
        β^2*conditionalDerivative β μ P (kernelLevel t) c y*conditionalDerivative β μ Q (kernelLevel t) d y) x := by
    have htc : kernelLevel t ≤ c := by rw [hπt]; exact ht.2.le.trans (min_le_left _ _)
    have htd : kernelLevel t ≤ d := by rw [hπt]; exact ht.2.le.trans (min_le_right _ _)
    have he (y : ℝ) := (productCovAverage_tie β hβ μ P Q c d u v (fun _ => y)
      hu hv continuous_const htie hCDF').2
    simp only [htv,covPayoff₁,max_eq_right htc,max_eq_right htd] at he
    unfold B
    rw [htv,funext he,htu]
  rw [←hBt]
  apply hasDerivAt_of_min_max_increment hB
  have hnear : Ioo (a:ℝ) (min (c:ℝ) (d:ℝ)) ∈ 𝓝[≠] t :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)
  filter_upwards [hnear] with s hs
  have hs' : s ∈ Icc (0:ℝ) 1 :=
    ⟨a.property.1.trans hs.1.le,(hs.2.le.trans (min_le_left _ _)).trans c.property.2⟩
  have hπs : kernelLevel s = ⟨s,hs'⟩ := projIcc_of_mem zero_le_one hs'
  have hu' : (u s:ℝ) = min s t := by
    simp only [u,hπs,hπt,max_eq_right (show a ≤ min (⟨s,hs'⟩:Paper.Overlap) ⟨t,ht'⟩ from le_min hs.1.le ht.1.le)]
    rfl
  have hv' : (v s:ℝ) = max s t := by
    simp only [v,hπs,hπt,max_eq_right (show a ≤ max (⟨s,hs'⟩:Paper.Overlap) ⟨t,ht'⟩ from hs.1.le.trans (le_max_left s t))]
    rfl
  have huv : u s ≤ v s := max_le_max_left a ((min_le_left _ _).trans (le_max_left _ _))
  have hvc : v s ≤ c := by change (v s:ℝ) ≤ c; rw [hv']; exact (max_le hs.2.le ht.2.le).trans (min_le_left _ _)
  have hvd : v s ≤ d := by change (v s:ℝ) ≤ d; rw [hv']; exact (max_le hs.2.le ht.2.le).trans (min_le_right _ _)
  rw [←hu',←hv']
  exact productMean_sub β hβ μ P Q a (u s) (v s) c d (haut s) huv hvc hvd x

end
end SKSharp.Scalar
