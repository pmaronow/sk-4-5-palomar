module
public import ShortThermalJetMixed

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

private theorem pathMag_bound (β : ℝ) (p : Level) (ω : Paper.BrownianSample) :
    ‖scalarPathMagnetization β μ p ω‖ ≤ 1 := magField_bound β μ p _

def pathMagProduct (β : ℝ) (μ : Paper.ParisiMeasure) (p t : Level) (ω : Paper.BrownianSample) :=
  scalarPathMagnetization β μ p ω * scalarPathMagnetization β μ t ω

include hβ in
theorem pathMagProduct_adapted (hpt : p≤t) :
    Measurable[canonicalBrownianFiltration (t:ℝ).toNNReal] (pathMagProduct β μ p t) :=
  ((scalarPathMagnetization_adapted β hβ μ p).mono
    (canonicalBrownianFiltration.mono (Real.toNNReal_mono hpt)) le_rfl).mul (scalarPathMagnetization_adapted β hβ μ t)

theorem pathMagProduct_bound (β : ℝ) (p t : Level) (ω : Paper.BrownianSample) :
    ‖pathMagProduct β μ p t ω‖ ≤ 1 := by
  rw [pathMagProduct,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pathMag_bound μ β t ω)).trans (pathMag_bound μ β p ω)

theorem coefficientH_jet (β : ℝ) (p q : Level) :
    coefficientH β μ p q = jetMixed β μ (X 0*X 1) (scalarPathMagnetization β μ p) q := by
  simp only [coefficientH,jetMixed,polynomialJetField,map_mul,eval_X,Nat.reduceAdd,parisiSpatialJet_one,
    parisiSpatialJet_two,scalarPathMagnetization,mul_assoc]

include hβ in
theorem coefficientD_jet (hpt : p≤t) (q : Level) :
    coefficientD β μ p t q =
      jetMixed β μ (X 0^2) (pathMagProduct β μ p t) q -
        jetMixed β μ (X 0^2) (pathMagProduct β μ p p) q := by
  have hi r (h : p≤r) := jetMixed_int hβ μ (X 0^2) (pathMagProduct_adapted hβ μ h)
    (pathMagProduct_bound μ β p r) q
  unfold jetMixed
  rw [←integral_sub (hi t hpt) (hi p le_rfl)]
  simp only [coefficientD,polynomialJetField,map_pow,eval_X,Nat.reduceAdd,parisiSpatialJet_one,
    pathMagProduct,scalarPathMagnetization]
  simp only [sq]

include hβ in
theorem coefficientB_jet (p q : Level) :
    coefficientB β μ p q =
      jetMixed β μ (X 0^3) (scalarPathMagnetization β μ p) q -
        jetMixed β μ (X 0^2) (pathMagProduct β μ p p) q := by
  have hi := jetMixed_int hβ μ (X 0^3) (scalarPathMagnetization_adapted β hβ μ p) (pathMag_bound μ β p) q
  have hj := jetMixed_int hβ μ (X 0^2) (pathMagProduct_adapted hβ μ (le_refl p))
    (pathMagProduct_bound μ β p p) q
  unfold jetMixed
  rw [←integral_sub hi hj]
  simp only [coefficientB,polynomialJetField,map_pow,eval_X,Nat.reduceAdd,parisiSpatialJet_one,
    pathMagProduct,scalarPathMagnetization]
  simp only [sq]

include hβ in
theorem JetCaps.H (hr : JetCaps β R) (hb : β^2≤B^2) (hpq : p≤q) (hqy : q≤y) :
    |coefficientH β μ p y - coefficientH β μ p q| ≤ jetRate B R (X 0*X 1) * ((y:ℝ)-q) := by
  rw [coefficientH_jet,coefficientH_jet]
  exact hr.mixed hβ μ _ hb hpq hqy (scalarPathMagnetization_adapted β hβ μ p) (pathMag_bound μ β p)

include hβ in
theorem JetCaps.cubic (hr : JetCaps β R) (hb : β^2≤B^2) (hpq : p≤q) (hqy : q≤y) :
    |coefficientB β μ p y - coefficientB β μ p q| ≤
      (jetRate B R (X 0^3)+jetRate B R (X 0^2)) * ((y:ℝ)-q) := by
  rw [coefficientB_jet hβ,coefficientB_jet hβ,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add
    (hr.mixed hβ μ _ hb hpq hqy (scalarPathMagnetization_adapted β hβ μ p) (pathMag_bound μ β p))
    (hr.mixed hβ μ _ hb hpq hqy (pathMagProduct_adapted hβ μ le_rfl) (pathMagProduct_bound μ β p p)))

include hβ in
theorem JetCaps.D (hr : JetCaps β R) (hb : β^2≤B^2) (hpt : p≤t) (htq : t≤q) (hqy : q≤y) :
    |coefficientD β μ p t y - coefficientD β μ p t q| ≤
      (jetRate B R (X 0^2)+jetRate B R (X 0^2)) * ((y:ℝ)-q) := by
  rw [coefficientD_jet hβ μ hpt,coefficientD_jet hβ μ hpt,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add
    (hr.mixed hβ μ _ hb htq hqy (pathMagProduct_adapted hβ μ hpt) (pathMagProduct_bound μ β p t))
    (hr.mixed hβ μ _ hb (hpt.trans htq) hqy (pathMagProduct_adapted hβ μ le_rfl) (pathMagProduct_bound μ β p p)))

end
end SKSharp.Thermal
