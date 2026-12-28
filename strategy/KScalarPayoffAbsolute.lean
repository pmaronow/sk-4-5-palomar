module
public import KScalarPayoffNode
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

theorem payoffDerivativeMean_sub (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {F : ℝ → ℝ} (j : BoundedPayoffJet F) (a u v c : Paper.Overlap)
    (hau : a ≤ u) (huv : u ≤ v) (hvc : v ≤ c) (x : ℝ) :
    payoffDerivativeMean β μ j a c x v-payoffDerivativeMean β μ j a c x u =
      -(((v:ℝ)-u)*compactTransition β μ a u (flowCorrection β μ u v (payoffDerivative β μ j v c)) x) := by
  have hM (p : Paper.Overlap) : Measurable (payoffDerivative β μ j p c) := by
    have h : Continuous (fun z : ℝ => (p,c,z)) := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact ((continuous_payoffDerivative β hβ μ j).comp h).measurable
  rw [payoffDerivativeMean_eval β μ j a c v (hau.trans huv) hvc,
    payoffDerivativeMean_eval β μ j a c u hau (huv.trans hvc),
    compactTransition_semigroup β hβ μ a u v hau huv (hM v) (payoffDerivative_bound β μ j v c),
    ←compactTransition_sub β μ a u (measurable_compactTransition β hβ μ u v (hM v)) (hM u)
      (compactTransition_bound β μ u v (payoffDerivative_bound β μ j v c))
      (payoffDerivative_bound β μ j u c),
    funext (payoffDerivative_transport_increment β hβ μ j u v c huv hvc)]
  have he (y : ℝ) : -(((v:ℝ)-u)*flowCorrection β μ u v (payoffDerivative β μ j v c) y) =
      (-((v:ℝ)-u))*flowCorrection β μ u v (payoffDerivative β μ j v c) y := (neg_mul _ _).symm
  rw [funext he,compactTransition_mulConst,neg_mul]

theorem payoffDerivativeMean_lipschitzOn (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {F : ℝ → ℝ} (j : BoundedPayoffJet F) (a c : Paper.Overlap) (hac : a ≤ c) (x : ℝ) :
    LipschitzOnWith (payoffDerivativeBound β j*(β^2*Real.exp (β^2))).toNNReal
      (payoffDerivativeMean β μ j a c x) (uIcc (a:ℝ) (c:ℝ)) := by
  let G := payoffDerivativeMean β μ j a c x
  let B := payoffDerivativeBound β j*(β^2*Real.exp (β^2))
  have hB : 0 ≤ B := mul_nonneg (payoffDerivativeBound_nonneg β j) (by positivity)
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  rw [uIcc_of_le (show (a:ℝ) ≤ c from hac)]
  have hOrdered (r t : ℝ) (hr : r ∈ Icc (a:ℝ) (c:ℝ)) (ht : t ∈ Icc (a:ℝ) (c:ℝ)) (hrt : r ≤ t) :
      dist (G t) (G r) ≤ B*dist t r := by
    let u : Paper.Overlap := ⟨r,⟨a.property.1.trans hr.1,hr.2.trans c.property.2⟩⟩
    let v : Paper.Overlap := ⟨t,⟨a.property.1.trans ht.1,ht.2.trans c.property.2⟩⟩
    have he := payoffDerivativeMean_sub β hβ μ j a u v c hr.1 hrt ht.2 x
    change G t-G r = -((t-r)*compactTransition β μ a u
      (flowCorrection β μ u v (payoffDerivative β μ j v c)) x) at he
    simp only [Real.dist_eq,he,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr hrt)]
    rw [mul_comm B (t-r)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hrt)
    rw [←Real.norm_eq_abs]
    exact compactTransition_bound β μ a u
      (flowCorrection_bound β μ u v _ (payoffDerivative_bound β μ j v c)) x
  intro r hr t ht
  change dist (G r) (G t) ≤ (B.toNNReal:ℝ)*dist r t
  rw [Real.coe_toNNReal _ hB]
  cases le_total r t with
  | inl h => rw [dist_comm (G r) (G t),dist_comm r t]; exact hOrdered r t hr ht h
  | inr h => exact hOrdered t r ht hr h

theorem payoffDerivativeMean_fundamental (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {F : ℝ → ℝ} (j : BoundedPayoffJet F) (a c : Paper.Overlap) (hac : a ≤ c) (x : ℝ)
    (k : ℝ → ℝ)
    (hk : ∀ t ∈ Ioo (a:ℝ) (c:ℝ), k t = compactTransition β μ a (kernelLevel t) (fun y =>
      β^2*parisiHessian β μ (t,y)*payoffDerivative β μ j (kernelLevel t) c y) x) :
    (∫ t in (a:ℝ)..(c:ℝ), -parisiCDF μ t*k t) =
      payoffDerivativeMean β μ j a c x c-payoffDerivativeMean β μ j a c x a := by
  let G := payoffDerivativeMean β μ j a c x
  have hG := (payoffDerivativeMean_lipschitzOn β hβ μ j a c hac x).absolutelyContinuousOnInterval
  have hA : ∀ᵐ t ∂volume, ContinuousAt (parisiCDF μ) t := by
    simpa only [Set.mem_ofPred_eq,not_not] using
      ((parisiCDF_monotone μ).countable_not_continuousAt.ae_notMem volume)
  have hEnd : ∀ᵐ t : ℝ ∂volume, t ≠ (c:ℝ) :=
    (Set.countable_singleton (c:ℝ)).ae_notMem volume
  have he : (∫ t in (a:ℝ)..(c:ℝ), -parisiCDF μ t*k t) = ∫ t in (a:ℝ)..(c:ℝ), deriv G t := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le (show (a:ℝ) ≤ c from hac)]
    filter_upwards [hA,hEnd] with t hAt hne htc
    have ht : t ∈ Ioo (a:ℝ) (c:ℝ) := ⟨htc.1,lt_of_le_of_ne htc.2 hne⟩
    rw [hk t ht]
    exact (hasDerivAt_payoffDerivativeMean β hβ μ j a c x ht hAt).deriv.symm
  rw [he]
  exact hG.integral_deriv_eq_sub

end
end SKSharp.Scalar
