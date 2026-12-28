module
public import EnergyThermalMovement
public import EnergyThermalScalePrice
public import ShortThermalJetClock

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 770000
set_option backward.isDefEq.respectTransparency false

def thermalImageVariation (D : Trial) (clock : WeakClock D)
    (hcdf : Continuous (fun q : Level => cdf D q)) : StieltjesFunction Level where
  toFun q := ((varianceMap D q:ℝ)+cdf D q)/2
  mono' := fun a b hab => div_le_div_of_nonneg_right
    (add_le_add (clock.2.2.2.2.1.monotone hab) (Paper.parisiCDF_monotone D.profile.val hab)) (by norm_num)
  right_continuous' := by
    have hm := (SKSharp.Heat.CompactRow.trialVarianceClock_properties D clock).1
    exact fun q => (((continuous_subtype_val.comp hm).add hcdf).div_const 2).continuousWithinAt

theorem thermalImageVariation_mass (D : Trial) (clock : WeakClock D)
    (hcdf : Continuous (fun q : Level => cdf D q)) :
    (thermalImageVariation D clock hcdf).measure.real univ ≤ 1 := by
  rw [Moving.variation_mass]
  change (((varianceMap D 1:ℝ)+cdf D 1)/2)-(((varianceMap D 0:ℝ)+cdf D 0)/2) ≤ 1
  rw [clock.2.2.2.2.2.2.1,clock.2.2.2.2.2.1]
  change (1+cdf D 1)/2-(0+cdf D 0)/2 ≤ 1
  have h₀ : 0 ≤ cdf D 0 := Paper.parisiCDF_nonneg D.profile.val 0
  have h₁ : cdf D 1 ≤ 1 := Paper.parisiCDF_le_one D.profile.val 1
  linarith only [h₀,h₁]

theorem thermalImageChange_of_increment (D : Trial) (clock : WeakClock D)
    (hcdf : Continuous (fun q : Level => cdf D q)) (start : Level) (f : Level → ℝ)
    {K B : ℝ} (hK : 0 ≤ K) (hB : 2*K ≤ B)
    (hb : ∀ q, start ≤ q → |f q| ≤ B)
    (hInc : ∀ p q, start ≤ p → p ≤ q →
      |f q-f p| ≤ K*((varianceMap D q:ℝ)-(varianceMap D p:ℝ)+(cdf D q-cdf D p))) :
    Moving.Change (thermalImageVariation D clock hcdf) B (fun q => f (max start q)) := by
  refine ⟨(mul_nonneg (by norm_num) hK).trans hB,fun q => hb (max start q) (le_max_left _ _),?_⟩
  intro p q hpq
  let V := thermalImageVariation D clock hcdf
  have hV : V (max start q)-V (max start p) ≤ V q-V p := by
    by_cases h : start ≤ p
    · rw [max_eq_right h,max_eq_right (h.trans hpq)]
    · by_cases h' : start ≤ q
      · rw [max_eq_left (le_of_not_ge h),max_eq_right h']
        exact sub_le_sub_left (V.mono (le_of_not_ge h)) _
      · rw [max_eq_left (le_of_not_ge h),max_eq_left (le_of_not_ge h'),sub_self]
        exact sub_nonneg.mpr (V.mono hpq)
  have hΔ : 0 ≤ V q-V p := sub_nonneg.mpr (V.mono hpq)
  have h := hInc (max start p) (max start q) (le_max_left _ _) (max_le_max_left start hpq)
  have h' : |f (max start q)-f (max start p)| ≤ (2*K)*(V (max start q)-V (max start p)) :=
    h.trans_eq (by unfold V; change _ = (2*K)*(_/2-_/2); ring)
  exact h'.trans ((mul_le_mul_of_nonneg_left hV (mul_nonneg (by norm_num) hK)).trans
    (mul_le_mul_of_nonneg_right hB hΔ))

theorem thermalImageVariation_uniform (β : ℝ) (hβ : 0 < β) :
    ∃ B : ℝ, 0 < B ∧ ∀ (D : Trial) (clock : WeakClock D)
      (hcdf : Continuous (fun q : Level => cdf D q)), (thermalBeta D)^2 ∈ Icc (β^2/2) (β^2) →
      (∀ p : Level, Moving.Change (thermalImageVariation D clock hcdf) B
        (fun q => laterScalarWeight D (thermalBeta D) p (max p q))) ∧
      (∀ p t : Level, p ≤ t → Moving.Change (thermalImageVariation D clock hcdf) B
        (fun q => twigScalarWeight D (thermalBeta D) p t (max t q))) := by
  obtain ⟨K,hK,h⟩ := thermalWeight_uniform_clock β hβ
  let B := 2*K+laterScalarConstant β+signedTripleConstant β
  have hB : 0 < B := by
    unfold B
    positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  refine ⟨B,hB,?_⟩
  intro D clock hcdf hβ'
  let b := thermalBeta D
  have hb : 0 < b := Real.sqrt_pos_of_pos clock.2.2.1
  have hφ := clock.2.2.2.2.1.monotone
  obtain ⟨hLater,hTwig⟩ := h D clock b hb hβ'
  obtain ⟨_,hL,hS⟩ := scalarThermalConstants_mono hβ'.2
  have hB' : 2*K ≤ B := by unfold B; linarith only [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  constructor
  · intro p
    refine thermalImageChange_of_increment D clock hcdf p _ hK.le hB' ?_ (hLater p)
    intro q hpq
    have hC : 0 ≤ laterScalarConstant b+signedTripleConstant b/2 := by
      positivity [laterScalarConstant_nonneg b,signedTripleConstant_nonneg b]
    exact (laterScalarWeight_abs_le D b hb.ne' hφ hpq).trans
      ((mul_le_of_le_one_right hC (varianceMap D p).property.2).trans (by
        unfold B
        linarith only [hL,hS,hK.le,signedTripleConstant_nonneg b]))
  · intro p t hpt
    refine thermalImageChange_of_increment D clock hcdf t _ hK.le hB' ?_ ?_
    · intro q htq
      exact (coefficientD_abs_le b hb.ne' (imageProfile D) (hφ hpt) (hφ htq)).trans
        ((mul_le_of_le_one_right (signedTripleConstant_nonneg b) (varianceMap D p).property.2).trans (by
          unfold B
          linarith only [hS,hK.le,laterScalarConstant_nonneg β]))
    · intro x y htx hxy
      exact (hTwig p t x y hpt htx hxy).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (sub_nonneg.mpr (Paper.parisiCDF_monotone D.profile.val hxy))) hK.le)

end
end SKSharp.Energy
