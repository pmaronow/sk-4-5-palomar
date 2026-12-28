module
public import KWindowKernelEnd

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Thermal

set_option backward.isDefEq.respectTransparency false

def flowFieldCap (B : ℝ) : ℝ := Real.exp (B^2)
def flowJacobianRate (B : ℝ) (R : ℕ → ℝ) : ℝ := B^2*R 2*(flowFieldCap B)^2

theorem flowFieldCap_nonneg (B : ℝ) : 0≤flowFieldCap B := (Real.exp_pos _).le

theorem flowJacobianRate_nonneg (B : ℝ) {R : ℕ → ℝ} (hR₀ : ∀ j,0≤R j) :
    0≤flowJacobianRate B R := mul_nonneg (mul_nonneg (sq_nonneg _) (hR₀ 2)) (sq_nonneg _)

theorem norm_scalarRestartFlowJacobian_le_common {β B : ℝ} (hB : β^2≤B^2)
    (μ : Paper.ParisiMeasure) (a : Paper.Overlap) (x : ℝ) (W : C(Paper.Overlap,ℝ))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ‖scalarRestartFlowJacobian β μ a a.property.1 x W t‖≤flowFieldCap B := by
  obtain ⟨hp,he⟩ := scalarRestartFlowJacobian_pos_le β μ a a.property.1 x W t ht
  rw [Real.norm_of_nonneg hp.le]
  exact he.trans (Real.exp_le_exp.mpr hB)

theorem scalarRestartDriftSecond_bound_common {β B : ℝ} {R : ℕ → ℝ}
    (hB : β^2≤B^2) (hR : JetCaps β R) (μ : Paper.ParisiMeasure) (a : Paper.Overlap)
    {r : ℝ} (hr : 0≤r) (har : (a:ℝ)+r≤1) (x : ℝ) :
    ‖scalarRestartDriftSecond β μ a a.property.1 r x‖≤B^2*R 2 := by
  let q : Paper.Overlap := ⟨(a:ℝ)+r,add_nonneg a.property.1 hr,har⟩
  let F := parisiCDF (parisiRestartMeasure μ a a.property.1) r
  have hF : 0≤F := parisiCDF_nonneg _ _
  have hF₁ : F≤1 := parisiCDF_le_one _ _
  rw [scalarRestartDriftSecond,norm_mul,Real.norm_of_nonneg (mul_nonneg (sq_nonneg β) hF)]
  exact mul_le_mul ((mul_le_of_le_one_right (sq_nonneg β) hF₁).trans hB) (hR μ 2 q x)
    (norm_nonneg _) (sq_nonneg _)

theorem norm_scalarRestartFlowJacobianSlope_le_common {β B : ℝ} {R : ℕ → ℝ}
    (hB : β^2≤B^2) (hR : JetCaps β R) (hR₀ : ∀ j,0≤R j)
    (μ : Paper.ParisiMeasure) (a : Paper.Overlap) (x : ℝ) (W : C(Paper.Overlap,ℝ))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hat : (a:ℝ)+t≤1) :
    ‖scalarRestartFlowJacobianSlope β μ a a.property.1 x W t‖≤flowJacobianRate B R*t := by
  let J := scalarRestartFlowJacobian β μ a a.property.1 x W
  let G (r : ℝ) := scalarRestartDriftSecond β μ a a.property.1 r (scalarRestartFlow β μ a a.property.1 x W r)*J r
  let L := B^2*R 2*flowFieldCap B
  have hG (r : ℝ) (hr : r∈uIoc 0 t) : ‖G r‖≤L := by
    rw [uIoc_of_le ht.1] at hr
    rw [show G r=_ from rfl,norm_mul]
    exact mul_le_mul (scalarRestartDriftSecond_bound_common hB hR μ a hr.1.le
      ((add_le_add (le_refl (a:ℝ)) hr.2).trans hat) _) (norm_scalarRestartFlowJacobian_le_common hB μ a x W ⟨hr.1.le,hr.2.trans ht.2⟩)
      (norm_nonneg _) (mul_nonneg (sq_nonneg _) (hR₀ 2))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hG
  rw [sub_zero,abs_of_nonneg ht.1] at hi
  change ‖J t*(∫ r in (0:ℝ)..t,G r)‖≤_
  rw [norm_mul]
  exact (mul_le_mul (norm_scalarRestartFlowJacobian_le_common hB μ a x W ht) hi
    (norm_nonneg _) (flowFieldCap_nonneg B)).trans_eq (by unfold flowJacobianRate L; ring)

theorem scalarRestartFlowJacobian_initial_lip_common {β B : ℝ} {R : ℕ → ℝ}
    (hβ : β≠0) (hB : β^2≤B^2) (hR : JetCaps β R) (hR₀ : ∀ j,0≤R j)
    (μ : Paper.ParisiMeasure) (a : Paper.Overlap) (W : C(Paper.Overlap,ℝ))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hat : (a:ℝ)+t≤1) :
    LipschitzWith (flowJacobianRate B R).toNNReal (fun x => scalarRestartFlowJacobian β μ a a.property.1 x W t) := by
  have hd x := hasDerivAt_scalarRestartFlowJacobian_initial β hβ μ a a.property.1 x W ht
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  change ‖deriv (fun y => scalarRestartFlowJacobian β μ a a.property.1 y W t) x‖≤((flowJacobianRate B R).toNNReal:ℝ)
  rw [(hd x).deriv,Real.coe_toNNReal _ (flowJacobianRate_nonneg B hR₀)]
  exact (norm_scalarRestartFlowJacobianSlope_le_common hB hR hR₀ μ a x W ht hat).trans
    (mul_le_of_le_one_right (flowJacobianRate_nonneg B hR₀) ht.2)

private theorem scalarRestartDriftSecond_initial_lip_common {β B : ℝ} {R : ℕ → ℝ}
    (hB : β^2≤B^2) (hR : JetCaps β R) (hR₀ : ∀ j,0≤R j)
    (μ : Paper.ParisiMeasure) (a : Paper.Overlap) {r : ℝ} (hr : 0≤r) (har : (a:ℝ)+r≤1) :
    LipschitzWith (B^2*R 3).toNNReal (scalarRestartDriftSecond β μ a a.property.1 r) := by
  let q : Paper.Overlap := ⟨(a:ℝ)+r,add_nonneg a.property.1 hr,har⟩
  let F := parisiCDF (parisiRestartMeasure μ a a.property.1) r
  have hF : 0≤F := parisiCDF_nonneg _ _
  have hF₁ : F≤1 := parisiCDF_le_one _ _
  have hd (x : ℝ) : HasDerivAt (scalarRestartDriftSecond β μ a a.property.1 r)
      (β^2*F*parisiSpatialJet β μ 4 q x) x :=
    (hasDerivAt_parisiSpatialJet_succ β μ 2 q x).const_mul (β^2*F)
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  change ‖deriv (scalarRestartDriftSecond β μ a a.property.1 r) x‖≤((B^2*R 3).toNNReal:ℝ)
  rw [(hd x).deriv,Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (hR₀ 3)),
    norm_mul,Real.norm_of_nonneg (mul_nonneg (sq_nonneg β) hF)]
  exact mul_le_mul ((mul_le_of_le_one_right (sq_nonneg β) hF₁).trans hB) (hR μ 3 q x)
    (norm_nonneg _) (sq_nonneg _)

private theorem lipschitz_intervalIntegral_window {F : ℝ → ℝ → ℝ} {K : ℝ≥0}
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (hi : ∀ x,IntervalIntegrable (F x) volume 0 t)
    (hK : ∀ r∈uIoc 0 t,LipschitzWith K (fun x => F x r)) :
    LipschitzWith K (fun x => ∫ r in (0:ℝ)..t,F x r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,←intervalIntegral.integral_sub (hi x) (hi y)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*dist x y) ?_).trans ?_
  · intro r hr
    simpa only [dist_eq_norm] using (hK r hr).dist_le_mul x y
  · rw [sub_zero,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (mul_nonneg K.coe_nonneg dist_nonneg) ht.2

def flowJacobianSlopeLip (B : ℝ) (R : ℕ → ℝ) : ℝ≥0 :=
  let E := (flowFieldCap B).toNNReal
  let C := (B^2*R 2).toNNReal
  let K := (flowJacobianRate B R).toNNReal
  let U := (B^2*R 3).toNNReal
  K*(C*E)+E*(U*E*E+C*K)

theorem scalarRestartFlowJacobianSlope_initial_lip_common {β B : ℝ} {R : ℕ → ℝ}
    (hβ : β≠0) (hB : β^2≤B^2) (hR : JetCaps β R) (hR₀ : ∀ j,0≤R j)
    (μ : Paper.ParisiMeasure) (a : Paper.Overlap) (W : C(Paper.Overlap,ℝ))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hat : (a:ℝ)+t≤1) :
    LipschitzWith (flowJacobianSlopeLip B R) (fun x => scalarRestartFlowJacobianSlope β μ a a.property.1 x W t) := by
  let E := (flowFieldCap B).toNNReal
  let C := (B^2*R 2).toNNReal
  let K := (flowJacobianRate B R).toNNReal
  let U := (B^2*R 3).toNNReal
  let L := U*E*E+C*K
  let J (x r : ℝ) := scalarRestartFlowJacobian β μ a a.property.1 x W r
  let Y (x r : ℝ) := scalarRestartFlow β μ a a.property.1 x W r
  let G (x r : ℝ) := scalarRestartDriftSecond β μ a a.property.1 r (Y x r)*J x r
  have hY (x : ℝ) : Continuous (Y x) := continuous_scalarRestartFlow β μ a a.property.1 x W
  have hJ (x : ℝ) : Continuous (J x) := by
    let D (r : ℝ) := scalarRestartDriftDerivative β μ a a.property.1 r (Y x r)
    have hm : Measurable D := (measurable_scalarRestartDriftDerivative β μ a a.property.1).comp
      (measurable_id.prodMk (hY x).measurable)
    have hI (u v : ℝ) : IntervalIntegrable D volume u v :=
      (intervalIntegrable_const (c := β^2)).mono_fun' hm.aestronglyMeasurable
        (.of_forall fun r => norm_scalarRestartDriftDerivative_le β μ a a.property.1 r (Y x r))
    exact Real.continuous_exp.comp (intervalIntegral.continuous_primitive hI 0)
  have hbJ (x r : ℝ) (hr : r∈Icc (0:ℝ) 1) : ‖J x r‖≤E := by
    rw [show (E:ℝ)=flowFieldCap B from Real.coe_toNNReal _ (flowFieldCap_nonneg _)]
    exact norm_scalarRestartFlowJacobian_le_common hB μ a x W hr
  have hbD (x r : ℝ) (hr : 0≤r) (har : (a:ℝ)+r≤1) :
      ‖scalarRestartDriftSecond β μ a a.property.1 r (Y x r)‖≤C := by
    rw [show (C:ℝ)=B^2*R 2 from Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (hR₀ 2))]
    exact scalarRestartDriftSecond_bound_common hB hR μ a hr har _
  have hm (x : ℝ) : Measurable (G x) := ((measurable_scalarRestartDriftSecond β μ a a.property.1).comp
    (measurable_id.prodMk (hY x).measurable)).mul (hJ x).measurable
  have hbG (x r : ℝ) (hr : r∈uIoc 0 t) : ‖G x r‖≤C*E := by
    rw [uIoc_of_le ht.1] at hr
    rw [show G x r=_ from rfl,norm_mul]
    exact mul_le_mul (hbD x r hr.1.le ((add_le_add (le_refl (a:ℝ)) hr.2).trans hat))
      (hbJ x r ⟨hr.1.le,hr.2.trans ht.2⟩) (norm_nonneg _) C.coe_nonneg
  have hi (x : ℝ) : IntervalIntegrable (G x) volume 0 t := by
    refine (intervalIntegrable_const (c := ((C*E:ℝ≥0):ℝ))).mono_fun' (hm x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    exact hbG x r hr
  have hlip (r : ℝ) (hr : r∈uIoc 0 t) : LipschitzWith L (fun x => G x r) := by
    rw [uIoc_of_le ht.1] at hr
    have hr' : r∈Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2.trans ht.2⟩
    have har : (a:ℝ)+r≤1 := (add_le_add (le_refl (a:ℝ)) hr.2).trans hat
    have hYL : LipschitzWith E (fun x => Y x r) :=
      (scalarRestartFlow_initial_lip β hβ μ a a.property.1 W hr').weaken
        (Real.toNNReal_mono (Real.exp_le_exp.mpr hB))
    exact lipschitz_product_of_bounds
      ((scalarRestartDriftSecond_initial_lip_common hB hR hR₀ μ a hr.1.le har).comp hYL)
      (scalarRestartFlowJacobian_initial_lip_common hβ hB hR hR₀ μ a W hr' har)
      (fun x => hbD x r hr.1.le har) (fun x => hbJ x r hr')
  exact lipschitz_product_of_bounds (scalarRestartFlowJacobian_initial_lip_common hβ hB hR hR₀ μ a W ht hat)
    (lipschitz_intervalIntegral_window ht hi hlip) (fun x => hbJ x t ht) (fun x => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (hbG x)).trans ?_
      rw [sub_zero,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (by positivity) ht.2)

end
end SKSharp.Scalar
