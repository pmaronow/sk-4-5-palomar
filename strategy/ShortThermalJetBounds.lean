module
public import ShortThermalJetTerms

@[expose] public section

open Set MeasureTheory Filter Paper FRSB FourPapersCommon QuantitativeFollowup SKUpper MvPolynomial
open scoped NNReal Topology Classical

namespace SKSharp.Thermal
noncomputable section

open SKSharp.Scalar

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def thermalRate (B : ℝ) (R : ℕ → ℝ) : ℝ :=
  1 + 4*(jetRate B R (X 0*X 1)+jetRate B R (X 0^3)+2*jetRate B R (X 0^2)) + 2*B^2

theorem thermalRate_pos (B : ℝ) {R : ℕ → ℝ} (hR : ∀ j, 0≤R j) : 0<thermalRate B R := by
  unfold thermalRate
  linarith only [sq_nonneg B,jetRate_nonneg (X 0*X 1) B hR,jetRate_nonneg (X 0^3) B hR,jetRate_nonneg (X 0^2) B hR]

private theorem product_increment {a b f g V : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) (hf : |f|≤4*V) :
    |(b/2)*g-(a/2)*f| ≤ |g-f| + (2*V)*(b-a) := by
  rw [show (b/2)*g-(a/2)*f=(b/2)*(g-f)+((b-a)/2)*f by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤b/2 by linarith),abs_of_nonneg (show 0≤(b-a)/2 by linarith)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
    ((mul_le_mul_of_nonneg_left hf (by linarith : 0≤(b-a)/2)).trans_eq (by ring))

variable {β B : ℝ} {R : ℕ → ℝ} (D : Trial) (clock : VarianceClockGeometry D)
    (hβ : β≠0) (hR : ∀ j, 0≤R j) {p t q y : Level}

include clock in
theorem later_clock_dist (hqy : q≤y) :
    (varianceMap D y:ℝ)-(varianceMap D q:ℝ) ≤ 4*((y:ℝ)-q) := by
  rcases hqy.eq_or_lt with rfl | h
  · simp
  exact (clock.2.2.2.2.2.2.2.1 q y h).2

include hβ hR in
theorem JetCaps.twig_span (hr : JetCaps β R) (hb : β^2≤B^2) (hpt : p≤t) (htq : t≤q) (hqy : q≤y)
    (hφ : Monotone (varianceMap D)) {δ : ℝ} (hδ : 0≤δ)
    (h : (varianceMap D y:ℝ) - varianceMap D q ≤ 4*δ) :
    |twigScalarWeight D β p t y - twigScalarWeight D β p t q| ≤ thermalRate B R * (δ) := by
  let φ := varianceMap D
  have hm : Monotone φ := hφ
  have J := jetRate_nonneg (X 0^2) B hR
  have H := jetRate_nonneg (X 0*X 1) B hR
  have K := jetRate_nonneg (X 0^3) B hR
  refine (hr.D hβ (imageProfile D) hb (hm hpt) (hm htq) (hm hqy)).trans ?_
  refine (mul_le_mul_of_nonneg_left h (add_nonneg J J)).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hδ
  unfold thermalRate
  linarith only [H,J,K,sq_nonneg B]

include hβ hR in
theorem JetCaps.later_span (hr : JetCaps β R) (hb : β^2≤B^2) (hpq : p≤q) (hqy : q≤y)
    (hφ : Monotone (varianceMap D)) {δ : ℝ} (hδ : 0≤δ)
    (h : (varianceMap D y:ℝ) - varianceMap D q ≤ 4*δ) :
    |laterScalarWeight D β p y - laterScalarWeight D β p q| ≤
      thermalRate B R * (δ+(cdf D y-cdf D q)) := by
  let φ := varianceMap D
  let μ := imageProfile D
  have hm : Monotone φ := hφ
  have J := jetRate_nonneg (X 0^2) B hR
  have H := jetRate_nonneg (X 0*X 1) B hR
  have K := jetRate_nonneg (X 0^3) B hR
  have h₀ : 0 ≤ cdf D q := Paper.parisiCDF_nonneg _ _
  have h₁ : cdf D y ≤ 1 := Paper.parisiCDF_le_one _ _
  have h₂ : cdf D q ≤ cdf D y := Paper.parisiCDF_monotone _ hqy
  have hC : |coefficientB β μ (φ p) (φ q)| ≤ 4*B^2 := by
    refine (coefficientB_increment_le β hβ μ (hm hpq)).trans ?_
    exact (mul_le_of_le_one_right (by positivity) (by linarith only [(φ q).property.2,(φ p).property.1])).trans
      (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hB := hr.cubic hβ μ hb (hm hpq) (hm hqy)
  have hH := hr.H hβ μ hb (hm hpq) (hm hqy)
  unfold laterScalarWeight
  dsimp only
  rw [sub_sub_sub_comm,neg_sub_neg]
  refine (abs_sub _ _).trans ?_
  rw [abs_sub_comm (coefficientH _ _ _ (varianceMap D q))]
  refine (add_le_add hH ((product_increment h₀ h₂ h₁ hC).trans (add_le_add hB le_rfl))).trans ?_
  rw [←add_assoc,←add_mul, mul_add (thermalRate B R)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr h₂))
  · refine (mul_le_mul_of_nonneg_left h (add_nonneg H (add_nonneg K J))).trans ?_
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hδ
    unfold thermalRate
    linarith only [H,J,K,sq_nonneg B]
  unfold thermalRate
  linarith only [H,J,K]

include clock hβ hR in
theorem JetCaps.twig (hr : JetCaps β R) (hb : β^2≤B^2) (hpt : p≤t) (htq : t≤q) (hqy : q≤y) :
    |twigScalarWeight D β p t y - twigScalarWeight D β p t q| ≤ thermalRate B R * ((y:ℝ)-q) :=
  hr.twig_span D hβ hR hb hpt htq hqy clock.2.2.2.2.1.monotone (sub_nonneg.mpr hqy)
    (later_clock_dist D clock hqy)

include clock hβ hR in
theorem JetCaps.later (hr : JetCaps β R) (hb : β^2≤B^2) (hpq : p≤q) (hqy : q≤y) :
    |laterScalarWeight D β p y - laterScalarWeight D β p q| ≤
      thermalRate B R * ((y:ℝ)-q+(cdf D y-cdf D q)) :=
  hr.later_span D hβ hR hb hpq hqy clock.2.2.2.2.1.monotone (sub_nonneg.mpr hqy)
    (later_clock_dist D clock hqy)

end
end SKSharp.Thermal
