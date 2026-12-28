module
public import ShortThermalScalarBV
public import MovingApplication
public import EnergyThermalWeightedY
public import ShortThermalActualReassembly

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal

def thermalVariationClock (D : Trial) (hcdf : Continuous (fun q : Level => cdf D q)) :
    StieltjesFunction Level where
  toFun q := ((q:ℝ)+cdf D q)/2
  mono' := fun a b hab => div_le_div_of_nonneg_right
    (add_le_add hab (Paper.parisiCDF_monotone D.profile.val hab)) (by norm_num)
  right_continuous' := fun q =>
    ((continuous_subtype_val.add hcdf).div_const 2).continuousWithinAt

theorem thermalVariationClock_mass (D : Trial) (hcdf : Continuous (fun q : Level => cdf D q)) :
    (thermalVariationClock D hcdf).measure.real univ ≤ 1 := by
  rw [Moving.variation_mass]
  have h₀ : 0 ≤ cdf D (⊥:Level) := Paper.parisiCDF_nonneg _ _
  have h₁ : cdf D (⊤:Level) ≤ 1 := Paper.parisiCDF_le_one _ _
  change (1+cdf D (⊤:Level))/2-(0+cdf D (⊥:Level))/2 ≤ 1
  linarith only [h₀,h₁]

private theorem thermalChange_of_increment (D : Trial) (hcdf : Continuous (fun q : Level => cdf D q))
    (start : Level) (f : Level → ℝ) {K B : ℝ} (hK : 0 ≤ K) (hB : 2*K ≤ B)
    (hb : ∀ q, start ≤ q → |f q| ≤ B)
    (hInc : ∀ p q, start ≤ p → p ≤ q →
      |f q-f p| ≤ K*((q:ℝ)-(p:ℝ)+(cdf D q-cdf D p))) :
    Moving.Change (thermalVariationClock D hcdf) B (fun q => f (max start q)) := by
  refine ⟨(mul_nonneg (by norm_num) hK).trans hB,fun q => hb (max start q) (le_max_left _ _),?_⟩
  intro p q hpq
  have hM := max_le_max_left start hpq
  have hInc' := hInc (max start p) (max start q) (le_max_left _ _) hM
  let V := thermalVariationClock D hcdf
  have hV : V (max start q)-V (max start p) ≤ V q-V p := by
    by_cases h : start ≤ p
    · rw [max_eq_right h,max_eq_right (h.trans hpq)]
    · by_cases h' : start ≤ q
      · rw [max_eq_left (le_of_not_ge h),max_eq_right h']
        exact sub_le_sub_left (V.mono (le_of_not_ge h)) _
      · rw [max_eq_left (le_of_not_ge h),max_eq_left (le_of_not_ge h'),sub_self]
        exact sub_nonneg.mpr (V.mono hpq)
  have hΔ : 0 ≤ V q-V p := sub_nonneg.mpr (V.mono hpq)
  have hI' : |f (max start q)-f (max start p)| ≤ (2*K)*(V (max start q)-V (max start p)) :=
    hInc'.trans_eq (by
      let x : Level := max start p
      let y : Level := max start q
      change K*((y:ℝ)-(x:ℝ)+(cdf D y-cdf D x)) =
        (2*K)*(((y:ℝ)+cdf D y)/2-((x:ℝ)+cdf D x)/2)
      ring)
  exact hI'.trans ((mul_le_mul_of_nonneg_left hV (mul_nonneg (by norm_num) hK)).trans
    (mul_le_mul_of_nonneg_right hB hΔ))

theorem laterScalarWeight_change (D : Trial) (clock : VarianceClockGeometry D)
    (hcdf : Continuous (fun q : Level => cdf D q)) {β K B : ℝ} (hβ : β ≠ 0) (hK : 0 ≤ K)
    (hB₀ : 2*K ≤ B) (hB₁ : laterScalarConstant β+signedTripleConstant β/2 ≤ B)
    (hInc : ∀ p q y : Level, p ≤ q → q ≤ y →
      |laterScalarWeight D β p y-laterScalarWeight D β p q| ≤ K*((y:ℝ)-q+(cdf D y-cdf D q)))
    (p : Level) :
    Moving.Change (thermalVariationClock D hcdf) B (fun z => laterScalarWeight D β p (max p z)) := by
  have hK' : 0 ≤ laterScalarConstant β+signedTripleConstant β/2 := by
    positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  refine thermalChange_of_increment D hcdf p _ hK hB₀ ?_ (hInc p)
  intro q h
  exact (laterScalarWeight_abs_le D β hβ clock.2.2.2.2.1.monotone h).trans
    ((mul_le_of_le_one_right hK' (varianceMap D p).property.2).trans hB₁)

theorem twigScalarWeight_change (D : Trial) (clock : VarianceClockGeometry D)
    (hcdf : Continuous (fun q : Level => cdf D q)) {β K B : ℝ} (hβ : β ≠ 0) (hK : 0 ≤ K)
    (hB₀ : 2*K ≤ B) (hB₁ : signedTripleConstant β ≤ B)
    (hInc : ∀ p t q y : Level, p ≤ t → t ≤ q → q ≤ y →
      |twigScalarWeight D β p t y-twigScalarWeight D β p t q| ≤ K*((y:ℝ)-q))
    {p t : Level} (hpt : p ≤ t) :
    Moving.Change (thermalVariationClock D hcdf) B (fun z => twigScalarWeight D β p t (max t z)) := by
  refine thermalChange_of_increment D hcdf t _ hK hB₀ ?_ ?_
  · intro q htq
    have hφ := clock.2.2.2.2.1.monotone
    exact (coefficientD_abs_le β hβ (imageProfile D) (hφ hpt) (hφ htq)).trans
      ((mul_le_of_le_one_right (signedTripleConstant_nonneg β) (varianceMap D p).property.2).trans hB₁)
  · intro q y h₀ h₁
    exact (hInc p t q y hpt h₀ h₁).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sub_nonneg.mpr (Paper.parisiCDF_monotone D.profile.val h₁))) hK)

end
end SKSharp.Energy
