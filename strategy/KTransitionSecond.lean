module
public import KFlowSecond
public import KConditionalTime

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem measurable_scalarRestartJacobianSlope (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : Paper.Overlap) (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Measurable (fun W => scalarRestartFlowJacobianSlope β μ a a.property.1 x W t) := by
  let J (W : C(Paper.Overlap,ℝ)) (r : ℝ) := scalarRestartFlowJacobian β μ a a.property.1 x W r
  let Y (W : C(Paper.Overlap,ℝ)) (r : ℝ) := scalarRestartFlow β μ a a.property.1 x W r
  let G (W : C(Paper.Overlap,ℝ)) (r : ℝ) := scalarRestartDriftSecond β μ a a.property.1 r (Y W r)*J W r
  let π : ℝ → Paper.Overlap := projIcc 0 1 zero_le_one
  have hp : Continuous (fun z : C(Paper.Overlap,ℝ)×ℝ => (μ,a,x,z.1,π z.2)) := by
    dsimp only [π]
    fun_prop
  have hj : Measurable (fun z : C(Paper.Overlap,ℝ)×ℝ => J z.1 (π z.2)) := by
    convert! ((continuous_scalarRestartFlowJacobian β hβ).comp hp).measurable using 1
  have hg : Measurable (fun z : C(Paper.Overlap,ℝ)×ℝ =>
      scalarRestartDriftSecond β μ a a.property.1 z.2 (Y z.1 z.2)*J z.1 (π z.2)) :=
    ((measurable_scalarRestartDriftSecond β μ a a.property.1).comp
      (measurable_snd.prodMk (measurable_uncurry_scalarRestartFlow_noise β hβ μ a a.property.1 x))).mul hj
  have hi := (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) t))).measurable
  have he (W : C(Paper.Overlap,ℝ)) : scalarRestartFlowJacobianSlope β μ a a.property.1 x W t =
      J W t * (∫ r in Ioc (0:ℝ) t, scalarRestartDriftSecond β μ a a.property.1 r (Y W r)*J W (π r)) := by
    unfold scalarRestartFlowJacobianSlope
    rw [intervalIntegral.integral_of_le ht.1]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    change G W r = scalarRestartDriftSecond β μ a a.property.1 r (Y W r)*J W (π r)
    rw [show (π r:ℝ) = r from congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hr.1.le,hr.2.trans ht.2⟩)]
  simp_rw [he]
  exact (measurable_scalarRestartFlowJacobian β hβ μ a a.property.1 x t ht.1).mul hi

theorem hasDerivAt_scalarTransitionDerivative (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a t : Paper.Overlap) (hat : a ≤ t) (F₁ F₂ : ℝ → ℝ) (hF : ∀ y, HasDerivAt F₁ (F₂ y) y)
    {B₁ B₂ : ℝ} (hb₁ : ∀ y, ‖F₁ y‖ ≤ B₁) (hb₂ : ∀ y, ‖F₂ y‖ ≤ B₂) (x : ℝ) :
    let q := (t:ℝ)-a
    let Y (z : ℝ) (W : C(Paper.Overlap,ℝ)) := parisiPhysicalRestartEndpoint β μ a t hat (z,W)
    let J (z : ℝ) (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobian β μ a a.property.1 z W q
    let J₁ (z : ℝ) (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobianSlope β μ a a.property.1 z W q
    HasDerivAt (fun z => ∫ W, F₁ (Y z W)*J z W ∂canonicalWienerMeasure)
      (∫ W, F₂ (Y x W)*(J x W)^2+F₁ (Y x W)*J₁ x W ∂canonicalWienerMeasure) x := by
  let q := (t:ℝ)-a
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (show (a:ℝ) ≤ t from hat),by unfold q; linarith only [t.property.2,a.property.1]⟩
  let Y (z : ℝ) (W : C(Paper.Overlap,ℝ)) := parisiPhysicalRestartEndpoint β μ a t hat (z,W)
  let J (z : ℝ) (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobian β μ a a.property.1 z W q
  let J₁ (z : ℝ) (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobianSlope β μ a a.property.1 z W q
  let G (z : ℝ) (W : C(Paper.Overlap,ℝ)) := F₁ (Y z W)*J z W
  let G₁ (z : ℝ) (W : C(Paper.Overlap,ℝ)) := F₂ (Y z W)*(J z W)^2+F₁ (Y z W)*J₁ z W
  have hY (z : ℝ) : Measurable (Y z) :=
    (measurable_parisiPhysicalRestartEndpoint β hβ μ a t hat).comp (measurable_const.prodMk measurable_id)
  have hJ (z : ℝ) : Measurable (J z) := measurable_scalarRestartFlowJacobian β hβ μ a a.property.1 z q hq.1
  have hJ₁ (z : ℝ) : Measurable (J₁ z) := measurable_scalarRestartJacobianSlope β hβ μ a z hq
  have hm₁ : Measurable F₁ := (continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt).measurable
  have hm₂ : Measurable F₂ := by
    rw [←funext (fun y => (hF y).deriv)]
    exact measurable_deriv _
  have hg (z : ℝ) : Measurable (G z) := (hm₁.comp (hY z)).mul (hJ z)
  have hg₁ (z : ℝ) : Measurable (G₁ z) :=
    ((hm₂.comp (hY z)).mul ((hJ z).pow_const 2)).add ((hm₁.comp (hY z)).mul (hJ₁ z))
  have hd (z : ℝ) (W : C(Paper.Overlap,ℝ)) : HasDerivAt (fun u => G u W) (G₁ z W) z := by
    have hY' : HasDerivAt (fun u => Y u W) (J z W) z :=
      hasDerivAt_scalarPhysicalRestartEndpoint_initial β hβ μ a t hat z W
    have hJ' : HasDerivAt (fun u => J u W) (J₁ z W) z :=
      hasDerivAt_scalarRestartFlowJacobian_initial β hβ μ a a.property.1 z W hq
    have h := ((hF (Y z W)).comp z hY').mul hJ'
    convert! h using 1
    unfold G₁
    simp only [Function.comp_apply]
    ring
  let E := Real.exp (β^2)
  let K := β^2*uniformSpatialConstant β 2*E^2
  have hb₁' := (norm_nonneg (F₁ 0)).trans (hb₁ 0)
  have hb₂' := (norm_nonneg (F₂ 0)).trans (hb₂ 0)
  have hJbound (z : ℝ) (W : C(Paper.Overlap,ℝ)) : ‖J z W‖ ≤ E := by
    obtain ⟨h₀,h₁⟩ := scalarRestartFlowJacobian_pos_le β μ a a.property.1 z W q hq
    change 0 < J z W at h₀
    rwa [Real.norm_of_nonneg h₀.le]
  have hi : Integrable (G x) canonicalWienerMeasure :=
    (integrable_const (B₁*E)).mono' (hg x).aestronglyMeasurable (.of_forall fun W => by
      rw [show G x W = _ from rfl,norm_mul]
      exact mul_le_mul (hb₁ _) (hJbound _ _) (norm_nonneg _) hb₁')
  have hbound (z : ℝ) (W : C(Paper.Overlap,ℝ)) : ‖G₁ z W‖ ≤ B₂*E^2+B₁*K := by
    have hJ₁bound : ‖J₁ z W‖ ≤ K :=
      (norm_scalarRestartFlowJacobianSlope_le β μ a a.property.1 z W hq).trans
        (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (sq_nonneg _)
          (uniformSpatialConstant_pos β 2).le) (sq_nonneg _)) hq.2)
    have h := norm_add_le (F₂ (Y z W)*J z W ^ 2) (F₁ (Y z W)*J₁ z W)
    apply h.trans
    rw [norm_mul,norm_pow,norm_mul]
    exact add_le_add (mul_le_mul (hb₂ _) (pow_le_pow_left₀ (norm_nonneg _) (hJbound _ _) 2)
      (by positivity) hb₂') (mul_le_mul (hb₁ _) hJ₁bound (norm_nonneg _) hb₁')
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := G₁) (bound := fun _ => B₂*E^2+B₁*K) (s := univ) (univ_mem : univ ∈ nhds x)
    (.of_forall fun z => (hg z).aestronglyMeasurable) hi (hg₁ x).aestronglyMeasurable
    (.of_forall fun W z _ => hbound z W) (integrable_const _) (.of_forall fun W z _ => hd z W)).2

end
end SKSharp.Scalar
