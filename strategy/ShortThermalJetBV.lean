module
public import KConditionalTime
public import KJetStability
public import ShortThermalNativeLaterPrice

@[expose] public section

open Set MeasureTheory Filter Paper FRSB FourPapersCommon QuantitativeFollowup SKUpper MvPolynomial
open scoped NNReal Topology Classical

namespace SKSharp.Thermal
noncomputable section

open SKSharp.Scalar

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def JetCaps (β : ℝ) (R : ℕ → ℝ) : Prop :=
  ∀ (μ : Paper.ParisiMeasure) (j : ℕ) (q : Level) (x : ℝ),
    ‖parisiSpatialJet β μ (j+1) q x‖ ≤ R j

def jetPrice (R : ℕ → ℝ) (P : MomentPolynomial) : ℝ :=
  ∑ d ∈ P.support, ‖P.coeff d‖ * ∏ j ∈ d.support, R j ^ d j

theorem singleJetCaps (β : ℝ) : JetCaps β (uniformSpatialConstant β) :=
  fun μ j q x => (norm_parisiSpatialJet_succ_le β μ j q x).trans (norm_spatialDerivativeBCF_le_uniform β μ j)

theorem windowJetCaps (B : ℝ) (hB : 0<B) :
    ∃ R : ℕ → ℝ, (∀ j, 0≤R j) ∧ ∀ β : ℝ, 0<β → β^2 ∈ Icc (B^2/2) (B^2) → JetCaps β R := by
  choose R hR h using fun j : ℕ => jetWindowBound B hB (j+1) (by omega)
  exact ⟨R,fun j => (hR j).le, fun β hβ hb μ j q x => h j β hβ hb μ q x q.property⟩

variable {β B : ℝ} {R : ℕ → ℝ} (hβ : β≠0) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)

theorem jetPrice_nonneg (hR : ∀ j, 0≤R j) : 0 ≤ jetPrice R P :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg (hR j) _)

theorem JetCaps.field (hr : JetCaps β R) (q : Level) (x : ℝ) :
    ‖polynomialJetField β μ P q x‖ ≤ jetPrice R P := by
  unfold polynomialJetField jetPrice
  rw [eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul,norm_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _ => ?_)) (norm_nonneg _)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hr μ j q x) _

theorem JetCaps.conditional (hr : JetCaps β R) (p q : Level) (x : ℝ) :
    ‖conditionalMoment β μ P p q x‖ ≤ jetPrice R P := by
  simpa only [conditionalMoment,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure)
    (.of_forall fun W => hr.field μ P q (scalarFutureEndpointExtended β μ p q x W))

def jetRate (B : ℝ) (R : ℕ → ℝ) (P : MomentPolynomial) :=
  B^2*(jetPrice R (momentDrift0 P) + jetPrice R (momentDrift1 P))

theorem jetRate_nonneg (B : ℝ) (hR : ∀ j, 0≤R j) : 0 ≤ jetRate B R P :=
  mul_nonneg (sq_nonneg _) (add_nonneg (jetPrice_nonneg _ hR) (jetPrice_nonneg _ hR))

include hβ in
theorem JetCaps.increment (hr : JetCaps β R) (hb : β^2≤B^2) {a q y : Level} (haq : a≤q) (hqy : q≤y) (x : ℝ) :
    ‖conditionalMoment β μ P a y x - conditionalMoment β μ P a q x‖ ≤ jetRate B R P * ((y:ℝ)-q) := by
  rw [conditionalMoment_end_increment β hβ μ P a q y haq hqy x,
    ← abs_of_nonneg (sub_nonneg.mpr (show (q:ℝ) ≤ y from hqy))]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  let u := projIcc (0:ℝ) 1 zero_le_one t
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg β)]
  refine mul_le_mul hb ((norm_add_le _ _).trans (add_le_add (hr.conditional μ _ a u x) ?_))
    (norm_nonneg _) (sq_nonneg _)
  rw [norm_mul]
  have hA : ‖parisiCDF μ t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (parisiCDF_nonneg μ t)]
    exact parisiCDF_le_one μ t
  exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans (hr.conditional μ _ a u x)

end
end SKSharp.Thermal
