module
public import ShortThermalJetBV

@[expose] public section

open Set MeasureTheory Filter Paper FRSB FourPapersCommon QuantitativeFollowup SKUpper MvPolynomial
open scoped NNReal Topology Classical

namespace SKSharp.Thermal
noncomputable section

open SKSharp.Scalar

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {β B : ℝ} {R : ℕ → ℝ} (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) {a q y p t : Level} {Z : Paper.BrownianSample → ℝ}

def jetMixed (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (Z : Paper.BrownianSample → ℝ) (q : Level) :=
  ∫ ω, Z ω * polynomialJetField β μ P q (scalarField β μ q ω) ∂canonicalBrownianMeasure

include hβ in
theorem jetMixed_eq (haq : a≤q) (hZ : Measurable[canonicalBrownianFiltration (a:ℝ).toNNReal] Z)
    (hB : ∀ ω, ‖Z ω‖ ≤ 1) :
    jetMixed β μ P Z q =
      ∫ ω, Z ω * conditionalMoment β μ P a q (scalarField β μ a ω) ∂canonicalBrownianMeasure := by
  have hF : Measurable (polynomialJetField β μ P q) :=
    ((continuous_polynomialJetField β μ P).comp (continuous_const.prodMk continuous_id)).measurable
  simp_rw [conditionalMoment_eq_transition β μ P a q haq]
  exact scalarTransition_weighted_expectation β 0 hβ μ a q haq _ hF _ (norm_polynomialJetField_le_uniform β μ P q)
    Z hZ 1 hB

include hβ in
theorem jetMixed_int (hZ : Measurable[canonicalBrownianFiltration (a:ℝ).toNNReal] Z)
    (hB : ∀ ω, ‖Z ω‖ ≤ 1) (q : Level) :
    Integrable (fun ω => Z ω * polynomialJetField β μ P q (scalarField β μ q ω)) canonicalBrownianMeasure := by
  have hF : Measurable (polynomialJetField β μ P q) :=
    ((continuous_polynomialJetField β μ P).comp (continuous_const.prodMk continuous_id)).measurable
  have H := (hZ.mono (canonicalBrownianFiltration.le _) le_rfl).mul (hF.comp
    ((measurable_parisiPhysicalSplitState_past β 0 hβ μ q).mono (canonicalBrownianFiltration.le _) le_rfl))
  refine (integrable_const (uniformPolynomialMomentBound β P)).mono' H.aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hB ω)).trans (norm_polynomialJetField_le_uniform β μ P q _)

include hβ in
theorem JetCaps.mixed (hr : JetCaps β R) (hb : β^2 ≤ B^2) (haq : a≤q) (hqy : q≤y)
    (hZ : Measurable[canonicalBrownianFiltration (a:ℝ).toNNReal] Z) (hB : ∀ ω, ‖Z ω‖ ≤ 1) :
    |jetMixed β μ P Z y-jetMixed β μ P Z q| ≤ jetRate B R P * ((y:ℝ)-q) := by
  let F (v : Level) (ω : Paper.BrownianSample) := Z ω * conditionalMoment β μ P a v (scalarField β μ a ω)
  have hi (v : Level) : Integrable (F v) canonicalBrownianMeasure := by
    have harg : Measurable (fun ω => (a,v,scalarField β μ a ω)) := measurable_const.prodMk (measurable_const.prodMk
      ((measurable_parisiPhysicalSplitState_past β 0 hβ μ a).mono (canonicalBrownianFiltration.le _) le_rfl))
    have H := (hZ.mono (canonicalBrownianFiltration.le _) le_rfl).mul ((continuous_conditionalMoment β μ P).measurable.comp harg)
    refine (integrable_const (uniformPolynomialMomentBound β P)).mono' H.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hB ω)).trans (conditionalMoment_bound β μ P _ _ _)
  rw [jetMixed_eq hβ μ P (haq.trans hqy) hZ hB,jetMixed_eq hβ μ P haq hZ hB,
    ← integral_sub (hi y) (hi q),← Real.norm_eq_abs]
  have h (ω : Paper.BrownianSample) : ‖F y ω - F q ω‖ ≤ jetRate B R P * ((y:ℝ)-q) := by
    unfold F
    rw [←mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hB ω)).trans (hr.increment hβ μ P hb haq hqy _)
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalBrownianMeasure) (.of_forall h)

end
end SKSharp.Thermal
