module
public import QuantitativeFollowup.ScalarFutureContinuity
public import QuantitativeFollowup.ScalarDynkinGrid

@[expose] public section

open MeasureTheory Set Filter Paper ProbabilityTheory FourPapersCommon QuantitativeFollowup StochasticCalculus
open scoped NNReal

namespace SKSharp.Scalar
noncomputable section

theorem scalarRestartEndpoint_canonical (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (x : ℝ) (ω : Paper.BrownianSample) :
    parisiPhysicalRestartEndpoint β μ a b hab (x, canonicalBrownianPath ω) =
      canonicalParisiRestartState β x μ a a.property.1 ((b:ℝ)-a).toNNReal ω := by
  rw [scalarPhysicalRestartEndpoint_eq_flow,canonicalParisiRestartState,
    canonicalParisiItoState_eq _ _ _ _ _ _ _ (by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
      linarith only [a.property.1,b.property.2]),Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
  rfl

theorem scalarTransition_eq_canonical (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (F : ℝ → ℝ) (hF : Measurable F) (x : ℝ) :
    scalarTransitionExpectation β μ a b hab F x =
      ∫ ω, F (canonicalParisiRestartState β x μ a a.property.1 ((b:ℝ)-a).toNNReal ω)
        ∂canonicalBrownianMeasure := by
  unfold scalarTransitionExpectation canonicalWienerMeasure
  have hm : Measurable (fun W : C(Paper.Overlap,ℝ) =>
      F (parisiPhysicalRestartEndpoint β μ a b hab (x,W))) :=
    hF.comp ((measurable_parisiPhysicalRestartEndpoint β hβ μ a b hab).comp
      (measurable_const.prodMk measurable_id))
  rw [integral_map measurable_canonicalBrownianPath.aemeasurable hm.aestronglyMeasurable]
  simp_rw [scalarRestartEndpoint_canonical β μ a b hab x]

theorem hasDerivAt_scalarTransitionExpectation (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (F F₁ : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt F (F₁ x) x) {B₀ B₁ : ℝ}
    (hB₀ : ∀ x, ‖F x‖ ≤ B₀) (hB₁ : ∀ x, ‖F₁ x‖ ≤ B₁) (x : ℝ) :
    HasDerivAt (scalarTransitionExpectation β μ a b hab F)
      (∫ W, F₁ (parisiPhysicalRestartEndpoint β μ a b hab (x,W)) *
        scalarRestartFlowJacobian β μ a a.property.1 x W ((b:ℝ)-a) ∂canonicalWienerMeasure) x := by
  let Y (x : ℝ) (W : C(Paper.Overlap,ℝ)) := parisiPhysicalRestartEndpoint β μ a b hab (x,W)
  let J (x : ℝ) (W : C(Paper.Overlap,ℝ)) :=
    scalarRestartFlowJacobian β μ a a.property.1 x W ((b:ℝ)-a)
  let G (x : ℝ) (W : C(Paper.Overlap,ℝ)) := F (Y x W)
  let G₁ (x : ℝ) (W : C(Paper.Overlap,ℝ)) := F₁ (Y x W)*J x W
  have hYm (z : ℝ) : Measurable (Y z) :=
    (measurable_parisiPhysicalRestartEndpoint β hβ μ a b hab).comp
      (measurable_const.prodMk measurable_id)
  have hFm : Measurable F := (continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt).measurable
  have hF₁m : Measurable F₁ := by
    have he : deriv F = F₁ := funext fun z => (hF z).deriv
    rw [←he]
    exact measurable_deriv _
  have hJm (z : ℝ) : Measurable (J z) :=
    measurable_scalarRestartFlowJacobian β hβ μ a a.property.1 z _ (sub_nonneg.mpr hab)
  have hGm (z : ℝ) : Measurable (G z) := hFm.comp (hYm z)
  have hG₁m (z : ℝ) : Measurable (G₁ z) := (hF₁m.comp (hYm z)).mul (hJm z)
  have hi : Integrable (G x) canonicalWienerMeasure :=
    (integrable_const B₀).mono' (hGm x).aestronglyMeasurable (.of_forall fun W => hB₀ _)
  have hd (z : ℝ) (W : C(Paper.Overlap,ℝ)) : HasDerivAt (fun y => G y W) (G₁ z W) z :=
    (hF (Y z W)).comp z (hasDerivAt_scalarPhysicalRestartEndpoint_initial β hβ μ a b hab z W)
  have htime : (b:ℝ)-a ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hab,by linarith only [b.property.2,a.property.1]⟩
  have hB₁0 := (norm_nonneg (F₁ 0)).trans (hB₁ 0)
  have hbound (z : ℝ) (W : C(Paper.Overlap,ℝ)) : ‖G₁ z W‖ ≤ B₁*Real.exp (β^2) := by
    obtain ⟨hpos,hle⟩ := scalarRestartFlowJacobian_pos_le β μ a a.property.1 z W _ htime
    rw [show G₁ z W = F₁ (Y z W)*J z W from rfl,norm_mul,Real.norm_of_nonneg hpos.le]
    exact mul_le_mul (hB₁ _) hle hpos.le hB₁0
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => B₁*Real.exp (β^2)) (s := univ) (univ_mem : univ ∈ nhds x)
    (.of_forall fun z => (hGm z).aestronglyMeasurable) hi (hG₁m x).aestronglyMeasurable
    (.of_forall fun W z _ => hbound z W) (integrable_const _)
    (.of_forall fun W z _ => hd z W)).2

end
end SKSharp.Scalar
