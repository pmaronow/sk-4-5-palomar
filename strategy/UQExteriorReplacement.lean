module
public import EnergyArmIntegral
public import PathLp

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

private theorem weighted_increment_product_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F X Y : Ω → ℝ} {H R T : ℝ} (hH : 0 ≤ H)
    (hF : ∀ᵐ z ∂P, |F z| ≤ H)
    (hXi : Integrable (fun z => (X z)^2) P) (hYi : Integrable (fun z => (Y z)^2) P)
    (hX : (∫ z, (X z)^2 ∂P) ≤ R) (hY : (∫ z, (Y z)^2 ∂P) ≤ T) :
    |∫ z, F z*X z*Y z ∂P| ≤ H*Real.sqrt R*Real.sqrt T := by
  refine abs_integral_le_integral_abs.trans ?_
  have hh := Energy.integral_abs_le_sqrt_mul (f := fun z => F z*X z*Y z)
    (hXi.const_mul (H^2)) hYi (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (.of_forall fun _ => sq_nonneg _) ?_
  swap
  · filter_upwards [hF] with z hz
    rw [abs_mul,abs_mul,Real.sqrt_mul (sq_nonneg H),Real.sqrt_sq hH,Real.sqrt_sq_eq_abs,
      Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (abs_nonneg _)) (abs_nonneg _)
  rw [integral_const_mul,Real.sqrt_mul (sq_nonneg H),Real.sqrt_sq hH] at hh
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hX) hH)
    (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _) (by positivity))

set_option maxHeartbeats 1300000 in
theorem replace_two_exterior_observations {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F X Y C : Ω → ℝ} {H R T : ℝ} (hH : 0 ≤ H)
    (hF : MemLp F ⊤ P) (hX₀ : MemLp X ⊤ P) (hY₀ : MemLp Y ⊤ P) (hC₀ : MemLp C ⊤ P)
    (hBound : ∀ᵐ z ∂P, |F z| ≤ H)
    (hY : (∫ z, (Y z)^2 ∂P) ≤ T)
    (hC : (∫ z, (C z)^2 ∂P) ≤ T)
    (hXC : (∫ z, (X z-C z)^2 ∂P) ≤ R)
    (hYC : (∫ z, (Y z-C z)^2 ∂P) ≤ R) :
    |(∫ z, F z*X z*Y z ∂P)-(∫ z, F z*(C z)^2 ∂P)| ≤
      2*H*Real.sqrt R*Real.sqrt T := by
  let U (z : Ω) := F z*(X z-C z)*Y z
  let V (z : Ω) := F z*C z*(Y z-C z)
  have hXCSq : Integrable (fun z => (X z-C z)^2) P :=
    (Power.boundedPow (hX₀.sub hC₀) 2).integrable le_top
  have hYCSq : Integrable (fun z => (Y z-C z)^2) P :=
    (Power.boundedPow (hY₀.sub hC₀) 2).integrable le_top
  have hYSq : Integrable (fun z => (Y z)^2) P := (Power.boundedPow hY₀ 2).integrable le_top
  have hCSq : Integrable (fun z => (C z)^2) P := (Power.boundedPow hC₀ 2).integrable le_top
  have hU : |∫ z, U z ∂P| ≤ H*Real.sqrt R*Real.sqrt T :=
    weighted_increment_product_abs hH hBound hXCSq hYSq hXC hY
  have hV : |∫ z, V z ∂P| ≤ H*Real.sqrt T*Real.sqrt R :=
    weighted_increment_product_abs hH hBound hCSq hYCSq hC hYC
  have hU' : Integrable U P :=
    (Delay.bounded_mul (Delay.bounded_mul hF (hX₀.sub hC₀)) hY₀).integrable le_top
  have hV' : Integrable V P :=
    (Delay.bounded_mul (Delay.bounded_mul hF hC₀) (hY₀.sub hC₀)).integrable le_top
  have hXY : Integrable (fun z => F z*X z*Y z) P :=
    (Delay.bounded_mul (Delay.bounded_mul hF hX₀) hY₀).integrable le_top
  have hCC : Integrable (fun z => F z*(C z)^2) P :=
    (Delay.bounded_mul hF (Power.boundedPow hC₀ 2)).integrable le_top
  have hEq : (fun z => F z*X z*Y z-F z*(C z)^2) = fun z => U z+V z := by
    funext z
    unfold U V
    ring
  rw [← integral_sub hXY hCC,hEq,integral_add hU' hV']
  exact ((abs_add_le _ _).trans (add_le_add hU hV)).trans_eq (by ring)

theorem exterior_replacement_choice_price {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsFiniteMeasure π] {F G w : Ω → ℝ} {E : Set Ω} (hE : MeasurableSet E)
    {H T R B L : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hw : Integrable w π)
    (hBad : ∀ᵐ z ∂π.restrict E, |F z-G z| ≤ 2*H*T)
    (hGood : ∀ᵐ z ∂π.restrict Eᶜ, |F z-G z| ≤ 2*H*Real.sqrt R*Real.sqrt T)
    (hMassBad : (∫ z in E, |w z| ∂π) ≤ B) (hMassAll : (∫ z, |w z| ∂π) ≤ L) :
    |∫ z, w z*(F z-G z) ∂π| ≤ 2*H*T*B+2*H*Real.sqrt R*Real.sqrt T*L := by
  let f := fun z => |w z*(F z-G z)|
  have hBad' : ∀ᵐ z ∂π.restrict E, f z ≤ (2*H*T)*|w z| := by
    filter_upwards [hBad] with z hz
    unfold f
    rw [abs_mul,mul_comm (2*H*T)]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have hGood' : ∀ᵐ z ∂π.restrict Eᶜ, f z ≤ (2*H*Real.sqrt R*Real.sqrt T)*|w z| := by
    filter_upwards [hGood] with z hz
    unfold f
    rw [abs_mul,mul_comm (2*H*Real.sqrt R*Real.sqrt T)]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  by_cases hI : Integrable f π
  · have hEq := integral_add_compl hE hI
    have h₁ := integral_mono_ae hI.restrict (hw.abs.restrict.const_mul (2*H*T)) hBad'
    have h₂ := integral_mono_ae hI.restrict (hw.abs.restrict.const_mul (2*H*Real.sqrt R*Real.sqrt T)) hGood'
    simp_rw [integral_const_mul] at h₁ h₂
    have hFull := integral_mono_measure (Measure.restrict_le_self (μ := π) (s := Eᶜ))
      (.of_forall fun _ => abs_nonneg _) hw.abs
    have h₁' := h₁.trans (mul_le_mul_of_nonneg_left hMassBad (by positivity : 0 ≤ 2*H*T))
    have h₂' := h₂.trans (mul_le_mul_of_nonneg_left (hFull.trans hMassAll)
      (by positivity : 0 ≤ 2*H*Real.sqrt R*Real.sqrt T))
    exact abs_integral_le_integral_abs.trans (hEq ▸ add_le_add h₁' h₂')
  · have hF : (∫ z, f z ∂π) = 0 := integral_undef hI
    have hB : 0 ≤ B := (integral_nonneg fun _ => abs_nonneg _).trans hMassBad
    have hL : 0 ≤ L := (integral_nonneg fun _ => abs_nonneg _).trans hMassAll
    exact abs_integral_le_integral_abs.trans (hF.trans_le (by positivity))

end
end SKSharp.UpperFlank
