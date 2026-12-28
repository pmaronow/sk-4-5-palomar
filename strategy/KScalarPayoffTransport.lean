module
public import KScalarPayoffJet
public import KContinuation
public import KFlowShort

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev payoffDerivative (β : ℝ) (μ : Paper.ParisiMeasure) {F : ℝ → ℝ} (j : BoundedPayoffJet F)
    (a b : Paper.Overlap) : ℝ → ℝ :=
  transitionFieldDerivative β μ a b j.first

def payoffDerivativeBound (β : ℝ) {F : ℝ → ℝ} (j : BoundedPayoffJet F) : ℝ :=
  j.firstBound*Real.exp (β^2)

theorem payoffDerivativeBound_nonneg (β : ℝ) {F : ℝ → ℝ} (j : BoundedPayoffJet F) :
    0 ≤ payoffDerivativeBound β j := by unfold payoffDerivativeBound; positivity

theorem payoffDerivative_bound (β : ℝ) (μ : Paper.ParisiMeasure) {F : ℝ → ℝ} (j : BoundedPayoffJet F)
    (a b : Paper.Overlap) (x : ℝ) : ‖payoffDerivative β μ j a b x‖ ≤ payoffDerivativeBound β j :=
  transitionFieldDerivative_bound β μ a b j.firstBounded x

theorem continuous_payoffDerivative (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {F : ℝ → ℝ} (j : BoundedPayoffJet F) :
    Continuous (fun v : Paper.Overlap×Paper.Overlap×ℝ => payoffDerivative β μ j v.1 v.2.1 v.2.2) :=
  continuous_transitionFieldDerivative β hβ μ j.firstContinuous j.firstBounded

theorem payoffDerivative_transport_increment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {f : ℝ → ℝ} (j : BoundedPayoffJet f) (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    compactTransition β μ a b (payoffDerivative β μ j b c) x-
      payoffDerivative β μ j a c x =
        -(((b:ℝ)-a)*flowCorrection β μ a b (payoffDerivative β μ j b c) x) := by
  let F := payoffDerivative β μ j b c
  let Y (W : C(Paper.Overlap,ℝ)) := scalarFutureEndpointExtended β μ a b x W
  let J (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobian β μ a a.property.1 x W ((b:ℝ)-a)
  let C (W : C(Paper.Overlap,ℝ)) := flowIncrementFactor β μ a b x W
  have hY (W : C(Paper.Overlap,ℝ)) : Y W = parisiPhysicalRestartEndpoint β μ a b hab (x,W) :=
    scalarFutureEndpointExtended_eq β μ a b hab x W
  have hc : Continuous F := by
    have h : Continuous (fun z : ℝ => (b,c,z)) := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    simpa only [F,Function.comp_def] using (continuous_payoffDerivative β hβ μ j).comp h
  have hYm : Measurable Y := by
    have h : Continuous (fun W : C(Paper.Overlap,ℝ) => ((μ,a,b,x),W) :
        _ → ScalarFutureParameters×C(Paper.Overlap,ℝ)) := continuous_const.prodMk continuous_id
    simpa only [Y,Function.comp_def] using ((continuous_scalarFutureEndpointExtended β).comp h).measurable
  have hCm : Measurable C := by
    have h : Measurable (fun W : C(Paper.Overlap,ℝ) => (x,W)) := measurable_const.prodMk measurable_id
    simpa only [C,Function.comp_def] using (flowIncrementFactor_measurable β μ a b).comp h
  have hCJ (W : C(Paper.Overlap,ℝ)) : J W-1 = ((b:ℝ)-a)*C W :=
    scalarRestartFlowJacobian_sub_eq_incrementFactor β μ a b hab x W
  have hFB : ∀ y, ‖F y‖ ≤ payoffDerivativeBound β j := payoffDerivative_bound β μ j b c
  have hFi : Integrable (fun W => F (Y W)) canonicalWienerMeasure :=
    (integrable_const (payoffDerivativeBound β j)).mono' (hc.measurable.comp hYm).aestronglyMeasurable
      (.of_forall fun W => hFB (Y W))
  have hCi : Integrable (fun W => F (Y W)*C W) canonicalWienerMeasure :=
    (integrable_const (payoffDerivativeBound β j*(β^2*Real.exp (β^2)))).mono'
      ((hc.measurable.comp hYm).mul hCm).aestronglyMeasurable (.of_forall fun W => by
        rw [norm_mul]
        exact mul_le_mul (hFB _) (flowIncrementFactor_bound β μ a b x W)
          (norm_nonneg _) (payoffDerivativeBound_nonneg β j))
  have hJ : (fun W => F (Y W)*J W) = (fun W => F (Y W)+((b:ℝ)-a)*(F (Y W)*C W)) := by
    funext W
    linear_combination F (Y W)*hCJ W
  have hD : payoffDerivative β μ j a c x =
      ∫ W, F (parisiPhysicalRestartEndpoint β μ a b hab (x,W))*J W ∂canonicalWienerMeasure :=
    (transitionFieldDerivative_semigroup β hβ μ a b c hab hbc j x).trans
      (transitionFieldDerivative_ordered β μ a b hab F x)
  rw [compactTransition_of_le β μ hab,hD]
  simp only [scalarTransitionExpectation,←hY]
  change (∫ W, F (Y W) ∂canonicalWienerMeasure)-(∫ W, F (Y W)*J W ∂canonicalWienerMeasure) =
    -(((b:ℝ)-a)*(∫ W, F (Y W)*C W ∂canonicalWienerMeasure))
  rw [hJ,integral_add hFi (hCi.const_mul _),integral_const_mul]
  ring

def payoffDerivativeMean (β : ℝ) (μ : Paper.ParisiMeasure) {f : ℝ → ℝ} (j : BoundedPayoffJet f)
    (a c : Paper.Overlap) (x t : ℝ) : ℝ :=
  let b := max a (kernelLevel t)
  compactTransition β μ a b (payoffDerivative β μ j b (max b c)) x

theorem continuous_payoffDerivativeMean (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {f : ℝ → ℝ} (j : BoundedPayoffJet f) (a c : Paper.Overlap) (x : ℝ) :
    Continuous (payoffDerivativeMean β μ j a c x) := by
  let b (t : ℝ) := max a (kernelLevel t)
  let U (t : ℝ) := payoffDerivative β μ j (b t) (max (b t) c)
  have hb : Continuous b := continuous_const.max continuous_projIcc
  have hU : Continuous (Function.uncurry U) := by
    have h : Continuous (fun z : ℝ×ℝ => (b z.1,max (b z.1) c,z.2)) :=
      (hb.comp continuous_fst).prodMk (((hb.max continuous_const).comp continuous_fst).prodMk continuous_snd)
    simpa only [U,Function.uncurry_def,Function.comp_def] using (continuous_payoffDerivative β hβ μ j).comp h
  unfold payoffDerivativeMean
  exact continuous_compactTransition_family β (fun _ => μ) continuous_const (fun _ => a) b
    continuous_const hb (fun _ => x) continuous_const U hU
    (fun t => payoffDerivative_bound β μ j (b t) (max (b t) c))

theorem payoffDerivativeMean_eval (β : ℝ) (μ : Paper.ParisiMeasure) {f : ℝ → ℝ} (j : BoundedPayoffJet f)
    (a c b : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    payoffDerivativeMean β μ j a c x b =
      compactTransition β μ a b (payoffDerivative β μ j b c) x := by
  simp only [payoffDerivativeMean,kernelLevel,projIcc_of_mem zero_le_one b.property,
    max_eq_right hab,max_eq_right hbc]

theorem hasDerivAt_payoffDerivativeMean (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {f : ℝ → ℝ} (j : BoundedPayoffJet f) (a c : Paper.Overlap) (x : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (a:ℝ) (c:ℝ)) (hCDF : ContinuousAt (parisiCDF μ) t) :
    HasDerivAt (payoffDerivativeMean β μ j a c x)
      (-parisiCDF μ t*compactTransition β μ a (kernelLevel t) (fun y =>
        β^2*parisiHessian β μ (t,y)*payoffDerivative β μ j (kernelLevel t) c y) x) t := by
  let u (s : ℝ) := max a (min (kernelLevel s) (kernelLevel t))
  let v (s : ℝ) := max a (max (kernelLevel s) (kernelLevel t))
  let U (s : ℝ) := payoffDerivative β μ j (v s) (max (v s) c)
  let B (s : ℝ) := -compactTransition β μ a (u s) (flowCorrection β μ (u s) (v s) (U s)) x
  have hu : Continuous u := continuous_const.max (continuous_projIcc.min continuous_const)
  have hv : Continuous v := continuous_const.max (continuous_projIcc.max continuous_const)
  have hU : Continuous (Function.uncurry U) := by
    have h : Continuous (fun z : ℝ×ℝ => (v z.1,max (v z.1) c,z.2)) :=
      (hv.comp continuous_fst).prodMk (((hv.max continuous_const).comp continuous_fst).prodMk continuous_snd)
    simpa only [U,Function.uncurry_def,Function.comp_def] using (continuous_payoffDerivative β hβ μ j).comp h
  have hU₀ (s : ℝ) : Continuous (U s) := by
    simpa only [Function.comp_def,Function.uncurry_def,id_eq] using hU.comp (continuous_const.prodMk continuous_id)
  have hUb (s : ℝ) : ∀ y, ‖U s y‖ ≤ payoffDerivativeBound β j :=
    payoffDerivative_bound β μ j (v s) (max (v s) c)
  have haut (s : ℝ) : a ≤ u s := le_max_left _ _
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨a.property.1.trans ht.1.le,ht.2.le.trans c.property.2⟩
  have hπt : kernelLevel t = ⟨t,ht'⟩ := projIcc_of_mem zero_le_one ht'
  have haπ : a ≤ kernelLevel t := by rw [hπt]; exact ht.1.le
  have htu : u t = kernelLevel t := by simp only [u,min_self,max_eq_right haπ]
  have htv : v t = kernelLevel t := by simp only [v,max_self,max_eq_right haπ]
  have htie : u t = v t := htu.trans htv.symm
  have hCDF' : ContinuousAt (parisiCDF μ) (u t:ℝ) := by simpa only [htu,hπt] using hCDF
  let R (s : ℝ) (W : C(Paper.Overlap,ℝ)) :=
    scalarFutureEndpointExtended β μ a (u s) x W
  have hR (W : C(Paper.Overlap,ℝ)) : Continuous (fun s => R s W) := by
    have h : Continuous (fun s => ((μ,a,u s,x),W) : ℝ → ScalarFutureParameters×C(Paper.Overlap,ℝ)) :=
      (continuous_const.prodMk (continuous_const.prodMk (hu.prodMk continuous_const))).prodMk continuous_const
    simpa only [R,Function.comp_def] using (continuous_scalarFutureEndpointExtended β).comp h
  have hRm (s : ℝ) : Measurable (R s) := by
    have h : Continuous (fun W : C(Paper.Overlap,ℝ) => ((μ,a,u s,x),W) :
        _ → ScalarFutureParameters×C(Paper.Overlap,ℝ)) := continuous_const.prodMk continuous_id
    simpa only [R,Function.comp_def] using ((continuous_scalarFutureEndpointExtended β).comp h).measurable
  have hBr (s : ℝ) : B s = -∫ W, flowCorrection β μ (u s) (v s) (U s) (R s W) ∂canonicalWienerMeasure := by
    simp only [B,compactTransition_of_le β μ (haut s),scalarTransitionExpectation,R,
      scalarFutureEndpointExtended_eq β μ a (u s) (haut s)]
  have hB : ContinuousAt B t := by
    rw [funext hBr]
    apply ContinuousAt.neg
    apply continuousAt_of_dominated (bound := fun _ => payoffDerivativeBound β j*(β^2*Real.exp (β^2)))
    · exact .of_forall fun s => ((measurable_flowCorrection β μ (u s) (v s) (hU₀ s).measurable).comp
        (hRm s)).aestronglyMeasurable
    · exact .of_forall fun s => .of_forall fun W => flowCorrection_bound β μ (u s) (v s) (U s) (hUb s) (R s W)
    · exact integrable_const _
    · exact .of_forall fun W => (continuousAt_flowCorrection_of_tie β μ u v (fun s => R s W)
        hu hv (hR W) U hU hUb htie hCDF').1
  have hBt : B t = -parisiCDF μ t*compactTransition β μ a (kernelLevel t) (fun y =>
      β^2*parisiHessian β μ (t,y)*payoffDerivative β μ j (kernelLevel t) c y) x := by
    let F (y : ℝ) := β^2*parisiHessian β μ (t,y)*payoffDerivative β μ j (kernelLevel t) c y
    have he' (y : ℝ) := (continuousAt_flowCorrection_of_tie β μ u v (fun _ => y)
      hu hv continuous_const U hU hUb htie hCDF').2
    have htc : kernelLevel t ≤ c := by rw [hπt]; exact ht.2.le
    have hr : (kernelLevel t:ℝ) = t := by rw [hπt]
    have he (y : ℝ) : flowCorrection β μ (u t) (v t) (U t) y = parisiCDF μ t*F y := by
      rw [he' y]
      simp only [U,htv,max_eq_right htc,htu,hr,F]
      ring
    change -compactTransition β μ a (u t) (flowCorrection β μ (u t) (v t) (U t)) x =
      -parisiCDF μ t*compactTransition β μ a (kernelLevel t) F x
    rw [funext he,htu,compactTransition_mulConst,neg_mul]
  rw [←hBt]
  apply hasDerivAt_of_min_max_increment hB
  have hnear : Ioo (a:ℝ) (c:ℝ) ∈ 𝓝[≠] t := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)
  filter_upwards [hnear] with s hs
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨a.property.1.trans hs.1.le,hs.2.le.trans c.property.2⟩
  have hπs : kernelLevel s = ⟨s,hs'⟩ := projIcc_of_mem zero_le_one hs'
  have hu' : (u s:ℝ) = min s t := by
    simp only [u,hπs,hπt,max_eq_right (show a ≤ min (⟨s,hs'⟩:Paper.Overlap) ⟨t,ht'⟩ from le_min hs.1.le ht.1.le)]
    rfl
  have hv' : (v s:ℝ) = max s t := by
    simp only [v,hπs,hπt,max_eq_right (show a ≤ max (⟨s,hs'⟩:Paper.Overlap) ⟨t,ht'⟩ from hs.1.le.trans (le_max_left s t))]
    rfl
  have huv : u s ≤ v s := max_le_max_left a ((min_le_left _ _).trans (le_max_left _ _))
  have hvc : v s ≤ c := by change (v s:ℝ) ≤ c; rw [hv']; exact max_le hs.2.le ht.2.le
  have hU' : U s = payoffDerivative β μ j (v s) c := by simp only [U,max_eq_right hvc]
  have hinc (y : ℝ) := payoffDerivative_transport_increment β hβ μ j (u s) (v s) c huv hvc y
  rw [←hu',←hv',payoffDerivativeMean_eval β μ j a c (u s) (haut s) (huv.trans hvc),
    payoffDerivativeMean_eval β μ j a c (v s) ((haut s).trans huv) hvc]
  have hUm : Measurable (payoffDerivative β μ j (v s) c) := hU' ▸ (hU₀ s).measurable
  have hQm : Measurable (payoffDerivative β μ j (u s) c) := by
    have hh : Continuous (fun y : ℝ => (u s,c,y)) := by fun_prop
    exact ((continuous_payoffDerivative β hβ μ j).comp hh).measurable
  rw [compactTransition_semigroup β hβ μ a (u s) (v s) (haut s) huv hUm
    (payoffDerivative_bound β μ j (v s) c),
    ←compactTransition_sub β μ a (u s) (measurable_compactTransition β hβ μ _ _ hUm) hQm
    (compactTransition_bound β μ _ _ (payoffDerivative_bound β μ j (v s) c))
    (payoffDerivative_bound β μ j (u s) c),funext hinc]
  simp only [B,hU']
  have he (y : ℝ) : -(((v s:ℝ)-u s)*flowCorrection β μ (u s) (v s) (payoffDerivative β μ j (v s) c) y) =
      (-( (v s:ℝ)-u s))*flowCorrection β μ (u s) (v s) (payoffDerivative β μ j (v s) c) y :=
    (neg_mul _ _).symm
  simp_rw [he,compactTransition_mulConst,neg_mul,mul_neg]

end
end SKSharp.Scalar
