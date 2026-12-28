module
public import KMagGradientShort

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

def magnetizationDerivativeMean (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a c : Paper.Overlap) (x t : ℝ) : ℝ :=
  let b := max a (kernelLevel t)
  compactTransition β μ a b (fun y => scalarMagnetization β μ b y*
    conditionalDerivative β μ P b (max b c) y) x

theorem magnetizationDerivativeMean_eval (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    magnetizationDerivativeMean β μ P a c x b =
      compactTransition β μ a b (fun y => scalarMagnetization β μ b y*conditionalDerivative β μ P b c y) x := by
  simp only [magnetizationDerivativeMean,kernelLevel,projIcc_of_mem zero_le_one b.property,
    max_eq_right hab,max_eq_right hbc]

private theorem magDerivative_payoff_measurable (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (b c : Paper.Overlap) :
    Measurable (fun x => scalarMagnetization β μ b x*conditionalDerivative β μ P b c x) := by
  have h₁ : Continuous (fun y : ℝ => (b,y)) := by fun_prop
  have h₂ : Continuous (fun y : ℝ => (b,c,y)) := by fun_prop
  exact (((continuous_scalarMagnetization β μ).comp h₁).mul
    ((continuous_conditionalDerivative β hβ μ P).comp h₂)).measurable

private theorem magDerivative_payoff_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (b c : Paper.Overlap) (x : ℝ) :
    ‖scalarMagnetization β μ b x*conditionalDerivative β μ P b c x‖ ≤ kernelBound β P := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (scalarMagnetization_bound β μ b x)).trans
    (conditionalDerivative_bound β μ P b c x)

theorem magnetizationDerivativeMean_increment_approx (β : ℝ) (hβ : β ≠ 0) (P : MomentPolynomial) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Paper.ParisiMeasure) (a b e c : Paper.Overlap), a ≤ b → b ≤ e → e ≤ c →
      ∀ x : ℝ, |magnetizationDerivativeMean β μ P a c x e-magnetizationDerivativeMean β μ P a c x b-
          ((e:ℝ)-b)*compactTransition β μ a b (magnetizationDerivativeSource β μ P b e c) x| ≤
        K*((e:ℝ)-b)*Real.sqrt ((e:ℝ)-b) := by
  obtain ⟨K,hK,hpoint⟩ := magnetizationDerivative_increment_approx β hβ P
  refine ⟨K,hK,?_⟩
  intro μ a b e c hab hbe hec x
  let F (y : ℝ) := scalarMagnetization β μ e y*conditionalDerivative β μ P e c y
  let G (y : ℝ) := scalarMagnetization β μ b y*conditionalDerivative β μ P b c y
  let Q := compactTransition β μ b e F
  let S := magnetizationDerivativeSource β μ P b e c
  let δ := (e:ℝ)-b
  have hFm : Measurable F := magDerivative_payoff_measurable β hβ μ P e c
  have hGm : Measurable G := magDerivative_payoff_measurable β hβ μ P b c
  have hQm : Measurable Q := measurable_compactTransition β hβ μ b e hFm
  have hSm : Measurable S := measurable_magnetizationDerivativeSource β hβ μ P b e c
  have hFb (y : ℝ) : ‖F y‖ ≤ kernelBound β P := magDerivative_payoff_bound β μ P e c y
  have hGb (y : ℝ) : ‖G y‖ ≤ kernelBound β P := magDerivative_payoff_bound β μ P b c y
  have hQb (y : ℝ) : ‖Q y‖ ≤ kernelBound β P := compactTransition_bound β μ b e hFb y
  have hSb (y : ℝ) : ‖S y‖ ≤ β^2*conditionalHessianBound β P+kernelBound β P*(β^2*Real.exp (β^2)) :=
    magnetizationDerivativeSource_bound β μ P b e c y
  have hpoint' (y : ℝ) : ‖Q y-G y-δ*S y‖ ≤ K*δ*Real.sqrt δ := by
    simpa only [Q,F,G,S,δ,Real.norm_eq_abs] using hpoint μ b e c hbe hec y
  rw [magnetizationDerivativeMean_eval β μ P a e c (hab.trans hbe) hec,
    magnetizationDerivativeMean_eval β μ P a b c hab (hbe.trans hec)]
  change |compactTransition β μ a e F x-compactTransition β μ a b G x-δ*compactTransition β μ a b S x| ≤ _
  rw [compactTransition_semigroup β hβ μ a b e hab hbe hFm hFb,←compactTransition_mulConst,
    ←compactTransition_sub β μ a b hQm hGm hQb hGb]
  let L (y : ℝ) := Q y-G y
  have hLm : Measurable L := hQm.sub hGm
  have hLb (y : ℝ) : ‖L y‖ ≤ kernelBound β P+kernelBound β P :=
    (norm_sub_le _ _).trans (add_le_add (hQb y) (hGb y))
  have hDS (y : ℝ) : ‖δ*S y‖ ≤ ‖δ‖*(β^2*conditionalHessianBound β P+kernelBound β P*(β^2*Real.exp (β^2))) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hSb y) (norm_nonneg _)
  change |compactTransition β μ a b L x-compactTransition β μ a b (fun y => δ*S y) x| ≤ _
  rw [←compactTransition_sub β μ a b hLm (hSm.const_mul _) hLb hDS,←Real.norm_eq_abs]
  exact compactTransition_bound β μ a b hpoint' x

private theorem source_tie_limit (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (c : Paper.Overlap) (a b : ℝ → Paper.Overlap) (x : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hx : Continuous x) {t : ℝ}
    (htie : a t = b t) (hCDF : ContinuousAt (parisiCDF μ) (a t:ℝ)) :
    ContinuousAt (fun s => magnetizationDerivativeSource β μ P (a s) (b s) c (x s)) t ∧
    magnetizationDerivativeSource β μ P (a t) (b t) c (x t) =
      β^2*parisiHessian β μ (b t,x t)*conditionalSecondDerivative β μ P (b t) (max (b t) c) (x t)-
        scalarMagnetization β μ (a t) (x t)*
          (conditionalDerivative β μ P (b t) (max (b t) c) (x t)*
            (β^2*parisiCDF μ (a t)*parisiHessian β μ (a t,x t))) := by
  let U (s : ℝ) := conditionalDerivative β μ P (b s) (max (b s) c)
  have hU : Continuous (Function.uncurry U) := by
    have h : Continuous (fun p : ℝ×ℝ => (b p.1,max (b p.1) c,p.2)) :=
      (hb.comp continuous_fst).prodMk (((hb.max continuous_const).comp continuous_fst).prodMk continuous_snd)
    simpa only [U,Function.uncurry_def,Function.comp_def] using (continuous_conditionalDerivative β hβ μ P).comp h
  have hUb (s y : ℝ) : ‖U s y‖ ≤ kernelBound β P := conditionalDerivative_bound β μ P (b s) (max (b s) c) y
  have hJ := continuousAt_flowCorrection_of_tie β μ a b x ha hb hx U hU hUb htie hCDF
  have hH : Continuous (fun s => parisiHessian β μ (b s,x s)) :=
    (continuous_parisiHessian_all β μ).comp ((continuous_subtype_val.comp hb).prodMk hx)
  have hM : Continuous (fun s => scalarMagnetization β μ (a s) (x s)) :=
    (continuous_scalarMagnetization β μ).comp (ha.prodMk hx)
  have hN : Continuous (fun s => conditionalSecondDerivative β μ P (b s) (max (b s) c) (x s)) := by
    have harg : Continuous (fun s => (b s,c,x s)) := hb.prodMk (continuous_const.prodMk hx)
    simpa only [Function.comp_def] using (continuous_conditionalSecondDerivative_ordered β hβ μ P).comp harg
  refine ⟨?_,?_⟩
  · exact ((hH.const_mul (β^2)).mul hN).continuousAt.sub (hM.continuousAt.mul hJ.1)
  · have he := hJ.2
    dsimp only [U] at he
    rw [magnetizationDerivativeSource,he]

theorem hasDerivAt_magnetizationDerivativeMean (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a c : Paper.Overlap) (x : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (a:ℝ) (c:ℝ)) (hCDF : ContinuousAt (parisiCDF μ) t) :
    HasDerivAt (magnetizationDerivativeMean β μ P a c x)
      (compactTransition β μ a (kernelLevel t) (magnetizationDerivativeSource β μ P (kernelLevel t) (kernelLevel t) c) x) t := by
  let u (s : ℝ) := max a (min (kernelLevel s) (kernelLevel t))
  let v (s : ℝ) := max a (max (kernelLevel s) (kernelLevel t))
  let B (s : ℝ) := compactTransition β μ a (u s) (magnetizationDerivativeSource β μ P (u s) (v s) c) x
  have hu : Continuous u := continuous_const.max (continuous_projIcc.min continuous_const)
  have hv : Continuous v := continuous_const.max (continuous_projIcc.max continuous_const)
  have haut (s : ℝ) : a ≤ u s := le_max_left _ _
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨a.property.1.trans ht.1.le,ht.2.le.trans c.property.2⟩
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
  have hBr (s : ℝ) : B s = ∫ W, magnetizationDerivativeSource β μ P (u s) (v s) c (R s W) ∂canonicalWienerMeasure := by
    simp only [B,compactTransition_of_le β μ (haut s),scalarTransitionExpectation,R,
      scalarFutureEndpointExtended_eq β μ a (u s) (haut s)]
  have hB : ContinuousAt B t := by
    rw [funext hBr]
    apply continuousAt_of_dominated (bound := fun _ =>
      β^2*conditionalHessianBound β P+kernelBound β P*(β^2*Real.exp (β^2)))
    · exact .of_forall fun s => ((measurable_magnetizationDerivativeSource β hβ μ P (u s) (v s) c).comp
        (hRm s)).aestronglyMeasurable
    · exact .of_forall fun s => .of_forall fun W => magnetizationDerivativeSource_bound β μ P (u s) (v s) c (R s W)
    · exact integrable_const _
    · exact .of_forall fun W => (source_tie_limit β hβ μ P c u v (fun s => R s W)
        hu hv (hR W) htie hCDF').1
  have hBt : B t = compactTransition β μ a (kernelLevel t)
      (magnetizationDerivativeSource β μ P (kernelLevel t) (kernelLevel t) c) x := by
    simp only [B,htu,htv]
  rw [←hBt]
  obtain ⟨K,_hK,hKinc⟩ := magnetizationDerivativeMean_increment_approx β hβ P
  apply hasDerivAt_of_min_max_increment_approx (K := K) hB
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
  rw [←hu',←hv']
  exact hKinc μ a (u s) (v s) c (haut s) huv hvc x

theorem magnetizationDerivativeSource_self (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (b c : Paper.Overlap) (hbc : b ≤ c)
    (hCDF : ContinuousAt (parisiCDF μ) (b:ℝ)) (x : ℝ) :
    magnetizationDerivativeSource β μ P b b c x =
      β^2*parisiHessian β μ (b,x)*conditionalSecondDerivative β μ P b c x-
        β^2*parisiCDF μ b*scalarMagnetization β μ b x*parisiHessian β μ (b,x)*
          conditionalDerivative β μ P b c x := by
  have he := (source_tie_limit β hβ μ P c (fun _ => b) (fun _ => b) (fun _ => x)
    continuous_const continuous_const continuous_const (t := 0) rfl hCDF).2
  rw [he,max_eq_right hbc]
  ring

end
end SKSharp.Scalar
