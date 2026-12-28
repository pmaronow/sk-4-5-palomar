module
public import KSemigroup
public import FRSB.PolynomialMomentConvergence

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

def scalarRestartDriftSecond (β : ℝ) (μ : Paper.ParisiMeasure) (a : ℝ) (ha : 0 ≤ a)
    (r x : ℝ) : ℝ :=
  β^2*parisiCDF (parisiRestartMeasure μ a ha) r*parisiSpatialJet β μ 3 (a+r) x

private theorem hasDerivAt_scalarRestartDriftDerivative (β : ℝ) (μ : Paper.ParisiMeasure)
    (a : ℝ) (ha : 0 ≤ a) (r x : ℝ) :
    HasDerivAt (scalarRestartDriftDerivative β μ a ha r) (scalarRestartDriftSecond β μ a ha r x) x := by
  unfold scalarRestartDriftDerivative scalarRestartDriftSecond
  simp only [←parisiSpatialJet_two]
  exact (hasDerivAt_parisiSpatialJet_succ β μ 1 (a+r) x).const_mul _

theorem measurable_scalarRestartDriftSecond (β : ℝ) (μ : Paper.ParisiMeasure) (a : ℝ) (ha : 0 ≤ a) :
    Measurable (Function.uncurry (scalarRestartDriftSecond β μ a ha)) := by
  have harg : Continuous (fun z : ℝ×ℝ => (a+z.1,z.2)) := by fun_prop
  have hj := ((continuous_parisiSpatialJet_succ β μ 2).comp harg).measurable
  exact (measurable_const.mul ((parisiCDF_measurable _).comp measurable_fst)).mul hj

theorem scalarRestartDriftSecond_bound (β : ℝ) (μ : Paper.ParisiMeasure) (a : ℝ) (ha : 0 ≤ a)
    (r x : ℝ) : ‖scalarRestartDriftSecond β μ a ha r x‖ ≤ β^2*uniformSpatialConstant β 2 := by
  let A := parisiCDF (parisiRestartMeasure μ a ha) r
  rw [scalarRestartDriftSecond,norm_mul,Real.norm_of_nonneg (mul_nonneg (sq_nonneg β) (parisiCDF_nonneg _ _))]
  have hj : ‖parisiSpatialJet β μ 3 (a+r) x‖ ≤ uniformSpatialConstant β 2 :=
    (norm_parisiSpatialJet_succ_le β μ 2 (a+r) x).trans (norm_spatialDerivativeBCF_le_uniform β μ 2)
  exact mul_le_mul ((mul_le_mul_of_nonneg_left (parisiCDF_le_one _ _) (sq_nonneg β)).trans_eq (mul_one _))
    hj (norm_nonneg _) (sq_nonneg _)

def scalarRestartFlowJacobianSlope (β : ℝ) (μ : Paper.ParisiMeasure) (a : ℝ) (ha : 0 ≤ a)
    (x : ℝ) (W : C(Paper.Overlap,ℝ)) (t : ℝ) : ℝ :=
  scalarRestartFlowJacobian β μ a ha x W t*(∫ r in (0:ℝ)..t,
    scalarRestartDriftSecond β μ a ha r (scalarRestartFlow β μ a ha x W r)*
      scalarRestartFlowJacobian β μ a ha x W r)

theorem hasDerivAt_scalarRestartFlowJacobian_initial (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : ℝ) (ha : 0 ≤ a) (x : ℝ) (W : C(Paper.Overlap,ℝ)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun x => scalarRestartFlowJacobian β μ a ha x W t)
      (scalarRestartFlowJacobianSlope β μ a ha x W t) x := by
  let Y (z r : ℝ) := scalarRestartFlow β μ a ha z W r
  let J (z r : ℝ) := scalarRestartFlowJacobian β μ a ha z W r
  let G (z r : ℝ) := scalarRestartDriftDerivative β μ a ha r (Y z r)
  let G₁ (z r : ℝ) := scalarRestartDriftSecond β μ a ha r (Y z r)*J z r
  let ν := volume.restrict (Ioc (0:ℝ) t)
  have hY (z : ℝ) : Continuous (Y z) := continuous_scalarRestartFlow β μ a ha z W
  have hm (z : ℝ) : Measurable (G z) :=
    (measurable_scalarRestartDriftDerivative β μ a ha).comp (measurable_id.prodMk (hY z).measurable)
  have hJ (z : ℝ) : Continuous (J z) := by
    have hI (u v : ℝ) : IntervalIntegrable (G z) volume u v :=
      (intervalIntegrable_const (c := β^2)).mono_fun' (hm z).aestronglyMeasurable
        (.of_forall fun r => norm_scalarRestartDriftDerivative_le β μ a ha r (Y z r))
    exact Real.continuous_exp.comp (intervalIntegral.continuous_primitive hI 0)
  have hm₁ (z : ℝ) : Measurable (G₁ z) :=
    ((measurable_scalarRestartDriftSecond β μ a ha).comp (measurable_id.prodMk (hY z).measurable)).mul
      (hJ z).measurable
  have hi : Integrable (G x) ν :=
    (integrable_const (β^2)).mono' (hm x).aestronglyMeasurable
      (.of_forall fun r => norm_scalarRestartDriftDerivative_le β μ a ha r (Y x r))
  have hder : ∀ᵐ r ∂ν, ∀ z ∈ univ, HasDerivAt (fun u => G u r) (G₁ z r) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr z _
    have hF : HasDerivAt (fun u => Y u r) (J z r) z :=
      hasDerivAt_scalarRestartFlow_initial β hβ μ a ha z W r ⟨hr.1.le,hr.2.trans ht.2⟩
    have he := (hasDerivAt_scalarRestartDriftDerivative β μ a ha r (Y z r)).comp z hF
    convert! he using 1
  let K := (β^2*uniformSpatialConstant β 2)*Real.exp (β^2)
  have hb : ∀ᵐ r ∂ν, ∀ z ∈ univ, ‖G₁ z r‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr z _
    obtain ⟨hj₀,hj₁⟩ := scalarRestartFlowJacobian_pos_le β μ a ha z W r ⟨hr.1.le,hr.2.trans ht.2⟩
    change 0 < J z r at hj₀
    change J z r ≤ Real.exp (β^2) at hj₁
    rw [show G₁ z r = _ from rfl,norm_mul,Real.norm_of_nonneg hj₀.le]
    exact mul_le_mul (scalarRestartDriftSecond_bound β μ a ha r (Y z r)) hj₁ hj₀.le
      (mul_nonneg (sq_nonneg _) (uniformSpatialConstant_pos _ _).le)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := G) (F' := G₁)
    (bound := fun _ => K) (s := univ) (univ_mem : univ ∈ nhds x)
    (.of_forall fun z => (hm z).aestronglyMeasurable) hi (hm₁ x).aestronglyMeasurable
    hb (integrable_const _) hder).2.exp
  simpa only [scalarRestartFlowJacobianSlope,scalarRestartFlowJacobian,intervalIntegral.integral_of_le ht.1,
    ν,G,G₁,J,Y] using hd

theorem norm_scalarRestartFlowJacobianSlope_le (β : ℝ) (μ : Paper.ParisiMeasure)
    (a : ℝ) (ha : 0 ≤ a) (x : ℝ) (W : C(Paper.Overlap,ℝ)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖scalarRestartFlowJacobianSlope β μ a ha x W t‖ ≤
      β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2*t := by
  let J := scalarRestartFlowJacobian β μ a ha x W
  let G (r : ℝ) := scalarRestartDriftSecond β μ a ha r (scalarRestartFlow β μ a ha x W r)*J r
  let B := β^2*uniformSpatialConstant β 2*Real.exp (β^2)
  have hG (r : ℝ) (hr : r ∈ uIoc 0 t) : ‖G r‖ ≤ B := by
    rw [uIoc_of_le ht.1] at hr
    obtain ⟨hj₀,hj₁⟩ := scalarRestartFlowJacobian_pos_le β μ a ha x W r ⟨hr.1.le,hr.2.trans ht.2⟩
    change 0 < J r at hj₀
    change J r ≤ Real.exp (β^2) at hj₁
    rw [show G r = _ from rfl,norm_mul,Real.norm_of_nonneg hj₀.le]
    exact mul_le_mul (scalarRestartDriftSecond_bound β μ a ha r _) hj₁ hj₀.le
      (mul_nonneg (sq_nonneg _) (uniformSpatialConstant_pos _ _).le)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hG
  rw [sub_zero,abs_of_nonneg ht.1] at hi
  obtain ⟨hj₀,hj₁⟩ := scalarRestartFlowJacobian_pos_le β μ a ha x W t ht
  change 0 < J t at hj₀
  change J t ≤ Real.exp (β^2) at hj₁
  change ‖J t*(∫ r in (0:ℝ)..t, G r)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg hj₀.le]
  calc
    _ ≤ Real.exp (β^2)*(B*t) := mul_le_mul hj₁ hi (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by unfold B; ring

end
end SKSharp.Scalar
