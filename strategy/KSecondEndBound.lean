module
public import KMagGradientShort

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

def conditionalHessianEndBound (β : ℝ) (P : MomentPolynomial) : ℝ :=
  β^2*(conditionalHessianBound β (momentDrift0 P)+conditionalHessianBound β (momentDrift1 P))

theorem conditionalHessianEndBound_nonneg (β : ℝ) (P : MomentPolynomial) :
    0 ≤ conditionalHessianEndBound β P :=
  mul_nonneg (sq_nonneg _) (add_nonneg (conditionalHessianBound_nonneg _ _) (conditionalHessianBound_nonneg _ _))

theorem conditionalSecondDerivative_end_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    ‖conditionalSecondDerivative β μ P a c x-conditionalSecondDerivative β μ P a b x‖ ≤
      conditionalHessianEndBound β P*((c:ℝ)-b) := by
  let δ := (c:ℝ)-b
  let L := conditionalHessianEndBound β P
  let Q := momentDrift0 P
  let R := momentDrift1 P
  let S (y t : ℝ) := β^2*(conditionalDerivative β μ Q a (kernelLevel t) y+
    parisiCDF μ t*conditionalDerivative β μ R a (kernelLevel t) y)
  let D (y : ℝ) := conditionalDerivative β μ P a c y-conditionalDerivative β μ P a b y
  have hδ : 0 ≤ δ := sub_nonneg.mpr hbc
  have hL : 0 ≤ L := conditionalHessianEndBound_nonneg β P
  have hS (y : ℝ) : Measurable (S y) := by
    have harg : Continuous (fun t => (a,kernelLevel t,y)) := by unfold kernelLevel; fun_prop
    exact measurable_const.mul ((((continuous_conditionalDerivative β hβ μ Q).comp harg).measurable).add
      ((parisiCDF_measurable μ).mul (((continuous_conditionalDerivative β hβ μ R).comp harg).measurable)))
  have hSi (y : ℝ) : IntervalIntegrable (S y) volume (b:ℝ) (c:ℝ) := by
    refine (intervalIntegrable_const (c := β^2*(kernelBound β Q+kernelBound β R))).mono_fun'
      (hS y).aestronglyMeasurable (.of_forall fun t => ?_)
    change ‖S y t‖ ≤ _
    rw [show S y t = _ from rfl,norm_mul,Real.norm_of_nonneg (sq_nonneg β)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (conditionalDerivative_bound β μ Q a (kernelLevel t) y) ?_)) (sq_nonneg β)
    rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ t)).trans
      (conditionalDerivative_bound β μ R a (kernelLevel t) y)
  have hLipS (t : ℝ) (ht : t ∈ Icc (b:ℝ) (c:ℝ)) : LipschitzWith L.toNNReal (fun y => S y t) := by
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨b.property.1.trans ht.1,ht.2.trans c.property.2⟩
    have hπ : kernelLevel t = ⟨t,ht'⟩ := projIcc_of_mem zero_le_one ht'
    have hat : a ≤ kernelLevel t := by rw [hπ]; exact (show (a:ℝ) ≤ b from hab).trans ht.1
    let E (y : ℝ) := β^2*(conditionalSecondDerivative β μ Q a (kernelLevel t) y+
      parisiCDF μ t*conditionalSecondDerivative β μ R a (kernelLevel t) y)
    have hD (y : ℝ) : HasDerivAt (fun z => S z t) (E y) y :=
      (((hasDerivAt_conditionalDerivative β hβ μ Q a (kernelLevel t) hat y).add
        ((hasDerivAt_conditionalDerivative β hβ μ R a (kernelLevel t) hat y).const_mul (parisiCDF μ t))).const_mul (β^2))
    apply lipschitzWith_of_nnnorm_deriv_le (fun y => (hD y).differentiableAt)
    intro y
    change ‖deriv (fun z => S z t) y‖ ≤ (L.toNNReal:ℝ)
    rw [(hD y).deriv,Real.coe_toNNReal _ hL,show E y = _ from rfl,norm_mul,Real.norm_of_nonneg (sq_nonneg β)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (conditionalSecondDerivative_bounded β μ Q a (kernelLevel t) hat y) ?_)) (sq_nonneg β)
    rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ t)).trans
      (conditionalSecondDerivative_bounded β μ R a (kernelLevel t) hat y)
  have hDi (y : ℝ) : D y = ∫ t in (b:ℝ)..(c:ℝ), S y t :=
    conditionalDerivative_end_increment β hβ μ P a b c hab hbc y
  have hD : LipschitzWith (L*δ).toNNReal D := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm,hDi,hDi,←intervalIntegral.integral_sub (hSi y) (hSi z),
      Real.coe_toNNReal _ (mul_nonneg hL hδ)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := L*dist y z)
      (a := (b:ℝ)) (b := (c:ℝ)) (f := fun t => S y t-S z t) (fun t ht => ?_)
    · exact h.trans_eq (by rw [abs_of_nonneg hδ]; ring)
    · rw [uIoc_of_le (show (b:ℝ) ≤ c from hbc)] at ht
      simpa only [dist_eq_norm,Real.coe_toNNReal _ hL] using (hLipS t ⟨ht.1.le,ht.2⟩).dist_le_mul y z
  have hDx : HasDerivAt D (conditionalSecondDerivative β μ P a c x-conditionalSecondDerivative β μ P a b x) x :=
    (hasDerivAt_conditionalDerivative β hβ μ P a c (hab.trans hbc) x).sub
      (hasDerivAt_conditionalDerivative β hβ μ P a b hab x)
  rw [←hDx.deriv,←Real.coe_toNNReal _ (mul_nonneg hL hδ)]
  exact norm_deriv_le_of_lipschitz hD

end
end SKSharp.Scalar
