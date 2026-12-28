module
public import KFlowSecond

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem lipschitz_product_of_bounds {f g : ℝ → ℝ} {A B K L : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hbF : ∀ x, ‖f x‖ ≤ A) (hbG : ∀ x, ‖g x‖ ≤ B) :
    LipschitzWith (K*B+A*L) (fun x => f x*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul,
    show f x*g x-f y*g y = (f x-f y)*g x+f y*(g x-g y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hF := hf.dist_le_mul x y
  have hG := hg.dist_le_mul x y
  rw [dist_eq_norm] at hF hG
  calc
    _ ≤ (K*dist x y)*B+A*(L*dist x y) :=
      add_le_add (mul_le_mul hF (hbG x) (norm_nonneg _) (by positivity))
        (mul_le_mul (hbF y) hG (norm_nonneg _) (by positivity))
    _ = _ := by ring

private theorem lipschitz_intervalIntegral_of_bounds {F : ℝ → ℝ → ℝ} {K : ℝ≥0}
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hi : ∀ x, IntervalIntegrable (F x) volume 0 t)
    (hK : ∀ r ∈ uIoc 0 t, LipschitzWith K (fun x => F x r)) :
    LipschitzWith K (fun x => ∫ r in (0:ℝ)..t, F x r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,←intervalIntegral.integral_sub (hi x) (hi y)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*dist x y) ?_).trans ?_
  · intro r hr
    simpa only [dist_eq_norm] using (hK r hr).dist_le_mul x y
  · rw [sub_zero,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (by positivity) ht.2

theorem scalarRestartFlow_initial_lip (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : ℝ) (ha : 0 ≤ a) (W : C(Paper.Overlap,ℝ)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    LipschitzWith (Real.exp (β^2)).toNNReal (fun x => scalarRestartFlow β μ a ha x W t) := by
  have hd (x : ℝ) := hasDerivAt_scalarRestartFlow_initial β hβ μ a ha x W t ht
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  obtain ⟨hp,h⟩ := scalarRestartFlowJacobian_pos_le β μ a ha x W t ht
  change ‖deriv (fun y => scalarRestartFlow β μ a ha y W t) x‖ ≤ ((Real.exp (β^2)).toNNReal:ℝ)
  rwa [(hd x).deriv,Real.norm_of_nonneg hp.le,Real.coe_toNNReal _ (Real.exp_pos _).le]

theorem scalarRestartFlowJacobian_initial_lip (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a : ℝ) (ha : 0 ≤ a) (W : C(Paper.Overlap,ℝ))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    LipschitzWith (β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2).toNNReal
      (fun x => scalarRestartFlowJacobian β μ a ha x W t) := by
  have hd (x : ℝ) := hasDerivAt_scalarRestartFlowJacobian_initial β hβ μ a ha x W ht
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  change ‖deriv (fun y => scalarRestartFlowJacobian β μ a ha y W t) x‖ ≤
    ((β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2).toNNReal:ℝ)
  have h₀ : 0 ≤ β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (uniformSpatialConstant_pos _ _).le) (sq_nonneg _)
  rw [(hd x).deriv,Real.coe_toNNReal _ h₀]
  exact (norm_scalarRestartFlowJacobianSlope_le β μ a ha x W ht).trans
    (mul_le_of_le_one_right h₀ ht.2)

private theorem scalarRestartDriftSecond_initial_lip (β : ℝ) (μ : Paper.ParisiMeasure)
    (a : ℝ) (ha : 0 ≤ a) (r : ℝ) :
    LipschitzWith (β^2*uniformSpatialConstant β 3).toNNReal (scalarRestartDriftSecond β μ a ha r) := by
  have hd (x : ℝ) := (hasDerivAt_parisiSpatialJet_succ β μ 2 (a+r) x).const_mul
    (β^2*parisiCDF (parisiRestartMeasure μ a ha) r)
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  change ‖deriv (scalarRestartDriftSecond β μ a ha r) x‖ ≤ ((β^2*uniformSpatialConstant β 3).toNNReal:ℝ)
  unfold scalarRestartDriftSecond
  rw [(hd x).deriv,Real.coe_toNNReal _
    (mul_nonneg (sq_nonneg _) (uniformSpatialConstant_pos _ _).le),
    norm_mul,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (parisiCDF_nonneg _ _))]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left (parisiCDF_le_one _ _) (sq_nonneg _)).trans_eq (mul_one _))
    ((norm_parisiSpatialJet_succ_le β μ 3 _ _).trans (norm_spatialDerivativeBCF_le_uniform _ _ _))
    (norm_nonneg _) (sq_nonneg _)

theorem scalarRestartFlowJacobianSlope_initial_lip (β : ℝ) (hβ : β ≠ 0) :
    ∃ K : ℝ≥0, ∀ (μ : Paper.ParisiMeasure) (a : ℝ) (ha : 0 ≤ a) (W : C(Paper.Overlap,ℝ))
      {t : ℝ}, t ∈ Icc (0:ℝ) 1 →
      LipschitzWith K (fun x => scalarRestartFlowJacobianSlope β μ a ha x W t) := by
  let E := (Real.exp (β^2)).toNNReal
  let B := (β^2*uniformSpatialConstant β 2).toNNReal
  let K := (β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2).toNNReal
  let U := (β^2*uniformSpatialConstant β 3).toNNReal
  let L := U*E*E+B*K
  refine ⟨K*(B*E)+E*L,?_⟩
  intro μ a ha W t ht
  let J (x r : ℝ) := scalarRestartFlowJacobian β μ a ha x W r
  let Y (x r : ℝ) := scalarRestartFlow β μ a ha x W r
  let G (x r : ℝ) := scalarRestartDriftSecond β μ a ha r (Y x r)*J x r
  have hY (x : ℝ) : Continuous (Y x) := continuous_scalarRestartFlow β μ a ha x W
  have hJ (x : ℝ) : Continuous (J x) := by
    let D (r : ℝ) := scalarRestartDriftDerivative β μ a ha r (Y x r)
    have hm : Measurable D := (measurable_scalarRestartDriftDerivative β μ a ha).comp
      (measurable_id.prodMk (hY x).measurable)
    have hI (u v : ℝ) : IntervalIntegrable D volume u v :=
      (intervalIntegrable_const (c := β^2)).mono_fun' hm.aestronglyMeasurable
        (.of_forall fun r => norm_scalarRestartDriftDerivative_le β μ a ha r (Y x r))
    exact Real.continuous_exp.comp (intervalIntegral.continuous_primitive hI 0)
  have hbJ (x r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ‖J x r‖ ≤ E := by
    obtain ⟨h0,h1⟩ := scalarRestartFlowJacobian_pos_le β μ a ha x W r hr
    change 0 < J x r at h0
    rw [Real.norm_of_nonneg h0.le,show (E:ℝ) = Real.exp (β^2) from Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact h1
  have hbD (x r : ℝ) : ‖scalarRestartDriftSecond β μ a ha r (Y x r)‖ ≤ B := by
    rw [show (B:ℝ) = β^2*uniformSpatialConstant β 2 from Real.coe_toNNReal _
      (mul_nonneg (sq_nonneg _) (uniformSpatialConstant_pos _ _).le)]
    exact scalarRestartDriftSecond_bound β μ a ha r (Y x r)
  have hm (x : ℝ) : Measurable (G x) := ((measurable_scalarRestartDriftSecond β μ a ha).comp
    (measurable_id.prodMk (hY x).measurable)).mul (hJ x).measurable
  have hbG (x r : ℝ) (hr : r ∈ uIoc 0 t) : ‖G x r‖ ≤ B*E := by
    rw [uIoc_of_le ht.1] at hr
    rw [show G x r = _ from rfl,norm_mul]
    exact mul_le_mul (hbD x r) (hbJ x r ⟨hr.1.le,hr.2.trans ht.2⟩) (norm_nonneg _) B.coe_nonneg
  have hi (x : ℝ) : IntervalIntegrable (G x) volume 0 t := by
    refine (intervalIntegrable_const (c := ((B*E:ℝ≥0):ℝ))).mono_fun' (hm x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    exact hbG x r hr
  have hlip (r : ℝ) (hr : r ∈ uIoc 0 t) : LipschitzWith L (fun x => G x r) := by
    rw [uIoc_of_le ht.1] at hr
    have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2.trans ht.2⟩
    exact lipschitz_product_of_bounds
      ((scalarRestartDriftSecond_initial_lip β μ a ha r).comp (scalarRestartFlow_initial_lip β hβ μ a ha W hr'))
      (scalarRestartFlowJacobian_initial_lip β hβ μ a ha W hr')
      (fun x => hbD x r) (fun x => hbJ x r hr')
  exact lipschitz_product_of_bounds (scalarRestartFlowJacobian_initial_lip β hβ μ a ha W ht)
    (lipschitz_intervalIntegral_of_bounds ht hi hlip) (fun x => hbJ x t ht) (fun x => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (hbG x)).trans ?_
      rw [sub_zero,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (by positivity) ht.2)

end
end SKSharp.Scalar
