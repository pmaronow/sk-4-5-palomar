module
public import KScalarPayoffAbsolute

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option maxHeartbeats 730000 in

theorem scalarPayoffNode_balance_all (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a c : Paper.Overlap) (hac : a ≤ c) {f : ℝ → ℝ} (j : BoundedPayoffJet f) (x : ℝ) :
    payoffDerivative β μ j a c x+
      parisiCDF μ a*scalarMagnetization β μ a x*compactTransition β μ a c f x =
      compactTransition β μ a c j.first x+
      parisiCDF μ c*compactTransition β μ a c (scalarMagnetization β μ c*f) x-
        ∫ b in Ioc a c, payoffMarkMoment β μ a c b f x ∂(μ:Measure Paper.Overlap) := by
  let F (t : ℝ) := payoffProductMean β μ (scalarMagnetization β μ c) f a c c x t
  let G (t : ℝ) := payoffDerivativeMean β μ j a c x t
  let b (t : ℝ) := max a (kernelLevel t)
  let H (t y : ℝ) := β^2*parisiHessian β μ (b t,y)*payoffDerivative β μ j (b t) (max (b t) c) y
  let k (t : ℝ) := compactTransition β μ a (b t) (H t) x
  have hb : Continuous b := continuous_const.max continuous_projIcc
  have hH : Continuous (Function.uncurry H) := by
    have h₀ : Continuous (fun z : ℝ×ℝ => ((b z.1:ℝ),z.2)) :=
      (continuous_subtype_val.comp (hb.comp continuous_fst)).prodMk continuous_snd
    have h₁ : Continuous (fun z : ℝ×ℝ => (b z.1,max (b z.1) c,z.2)) :=
      (hb.comp continuous_fst).prodMk (((hb.max continuous_const).comp continuous_fst).prodMk continuous_snd)
    exact (((continuous_parisiHessian_all β μ).comp h₀).const_mul (β^2)).mul
      ((continuous_payoffDerivative β hβ μ j).comp h₁)
  let K := β^2*payoffDerivativeBound β j
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (payoffDerivativeBound_nonneg β j)
  have hHb (t y : ℝ) : ‖H t y‖ ≤ K := by
    unfold H K
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg β)]
    exact mul_le_mul
      ((mul_le_mul_of_nonneg_left (norm_parisiHessian_le_one_all β μ _) (sq_nonneg β)).trans_eq (mul_one _))
      (payoffDerivative_bound β μ j (b t) (max (b t) c) y) (norm_nonneg _) (sq_nonneg _)
  have hk : Continuous k := continuous_compactTransition_family β (fun _ => μ) continuous_const
    (fun _ => a) b continuous_const hb (fun _ => x) continuous_const H hH hHb
  have hkb (t : ℝ) : ‖k t‖ ≤ K := compactTransition_bound β μ a (b t) (hHb t) x
  have hb' (t : ℝ) (ht : t ∈ Ioo (a:ℝ) (c:ℝ)) :
      b t = kernelLevel t ∧ kernelLevel t ≤ c ∧ (kernelLevel t:ℝ) = t := by
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨a.property.1.trans ht.1.le,ht.2.le.trans c.property.2⟩
    change max a (kernelLevel t) = kernelLevel t ∧ kernelLevel t ≤ c ∧ (kernelLevel t:ℝ) = t
    rw [show kernelLevel t = ⟨t,ht'⟩ from projIcc_of_mem zero_le_one ht']
    refine ⟨?_,ht.2.le,rfl⟩
    exact max_eq_right (show a ≤ (⟨t,ht'⟩:Paper.Overlap) from ht.1.le)
  have hkEval (t : ℝ) (ht : t ∈ Ioo (a:ℝ) (c:ℝ)) :
      k t = compactTransition β μ a (kernelLevel t) (fun y =>
        β^2*parisiHessian β μ (t,y)*payoffDerivative β μ j (kernelLevel t) c y) x := by
    obtain ⟨he,hbc,hbt⟩ := hb' t ht
    simp only [k,H,he,max_eq_right hbc,hbt]
  have hF (t : ℝ) (ht : t ∈ Ioo (a:ℝ) (c:ℝ)) : HasDerivAt F (k t) t := by
    have hh := hasDerivAt_payoffProductMean β hβ μ (magnetizationPayoffJet β μ c) j a c c x
      (show t ∈ Ioo (a:ℝ) (min (c:ℝ) c) by simpa only [min_self] using ht)
    obtain ⟨_,hbc,he⟩ := hb' t ht
    simpa only [hkEval t ht,payoffDerivative_magnetization β hβ μ (kernelLevel t) c hbc,he] using hh
  have hFC : Continuous F := continuous_payoffProductMean β μ (magnetizationPayoffJet β μ c) j a c c x
  have hfi (q : Paper.Overlap) (hq : q ∈ Ioc a c) : F q-F a = ∫ t in (a:ℝ)..(q:ℝ), k t := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.1.le hFC.continuousOn
      (fun t ht => hF t ⟨ht.1,ht.2.trans_le hq.2⟩) (hk.intervalIntegrable a q)
  have hgi : (∫ t in (a:ℝ)..(c:ℝ), -parisiCDF μ t*k t) = G c-G a :=
    payoffDerivativeMean_fundamental β hβ μ j a c hac x k hkEval
  simp_rw [neg_mul,intervalIntegral.integral_neg] at hgi
  have hf := profileStieltjes_increment μ a c hac (fun t => F t) k hk.measurable hK hkb hfi
  have hMF (q : Paper.Overlap) (hq : q ∈ Ioc a c) : F q = payoffMarkMoment β μ a c q f x :=
    payoffMarkMoment_eval β hβ μ a c q hq.1.le hq.2 f x
  have hFa : F a = scalarMagnetization β μ a x*compactTransition β μ a c f x := by
    change payoffProductMean β μ (scalarMagnetization β μ c) f a c c x a = _
    rw [payoffMarkMoment_eval β hβ μ a c a le_rfl hac,payoffMarkMoment]
    exact compactTransition_self β hβ μ a
      (((magnetizationPayoffJet β μ a).mul (j.continuation β hβ μ a c)).continuous.measurable) x
  have hFc : F c = compactTransition β μ a c (scalarMagnetization β μ c*f) x := by
    change payoffProductMean β μ (scalarMagnetization β μ c) f a c c x c = _
    rw [payoffMarkMoment_eval β hβ μ a c c hac le_rfl,payoffMarkMoment,
      funext (compactTransition_self β hβ μ c j.continuous.measurable)]
  have hGa : G a = payoffDerivative β μ j a c x := by
    change payoffDerivativeMean β μ j a c x a = _
    rw [payoffDerivativeMean_eval β μ j a c a le_rfl hac]
    have hh : Continuous (fun z : ℝ => (a,c,z)) := by fun_prop
    exact compactTransition_self β hβ μ a ((continuous_payoffDerivative β hβ μ j).comp hh).measurable x
  have hGc : G c = compactTransition β μ a c j.first x := by
    change payoffDerivativeMean β μ j a c x c = _
    have he : payoffDerivative β μ j c c = j.first := funext (transitionFieldDerivative_self β hβ μ c j)
    rw [payoffDerivativeMean_eval β μ j a c c hac le_rfl,he]
  have heq : (∫ b in Ioc a c, F b ∂(μ:Measure Paper.Overlap)) =
      ∫ b in Ioc a c, payoffMarkMoment β μ a c b f x ∂(μ:Measure Paper.Overlap) :=
    setIntegral_congr_fun measurableSet_Ioc hMF
  rw [heq,hFa,hFc] at hf
  rw [hGa,hGc] at hgi
  linarith only [hf,hgi]

end
end SKSharp.Scalar
