module
public import UQEarlierPrice
public import UQCutoff

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem same_exterior_integrated_price {Ω : Type*} [MeasurableSpace Ω]
    {π : Measure Ω} [IsFiniteMeasure π] {F T : Ω → ℝ}
    {M v u H K L C Δ : ℝ} (hM : 0 < M) (hv : 0 < v) (hu : 0 < u)
    (hH : 0 ≤ H) (hHu : H ≤ u) (hK : 1 ≤ K) (hL : 0 ≤ L) (hC : 0 ≤ C) (hΔ : 0 ≤ Δ)
    (hFi : Integrable F π) (hTi : Integrable T π) (hT₀ : 0 ≤ᵐ[π] T)
    (hMass : π.real univ ≤ v) (hThermal : (∫ z, T z ∂π) ≤ K/(M*v))
    (hPrice : ∀ᵐ z ∂π,
      let R := (4320*H)/(M*v^2*u)
      let A := 8*T z+2*R
      |F z| ≤ L*(A*(2*v+40000*C*(u+Δ))+20000*Real.sqrt R*Real.sqrt A)) :
    |∫ z, F z ∂π| ≤ L*((8*K+8640)/(M*v))*
      (2*v+40000*C*(u+Δ)+20000*Real.sqrt (H/u)) := by
  let R := (4320*H)/(M*v^2*u)
  let B := 8*K+8640
  let A (z : Ω) := 8*T z+2*R
  let W := 2*v+40000*C*(u+Δ)
  have hR : 0 ≤ R := by unfold R; positivity
  have hB : 4320 ≤ B := by unfold B; linarith only [hK]
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hA₀ : 0 ≤ᵐ[π] A := hT₀.mono fun z h => add_nonneg (mul_nonneg (by norm_num) h) (by positivity)
  have hAi : Integrable A π := (hTi.const_mul 8).add (integrable_const _)
  have hA : (∫ z, A z ∂π) ≤ B/(M*v) := by
    unfold A
    rw [integral_add (hTi.const_mul 8) (integrable_const _),integral_const_mul,
      integral_const,smul_eq_mul]
    have hRV : 2*R*π.real univ ≤ 8640/(M*v) := by
      calc
        _ ≤ 2*R*v := mul_le_mul_of_nonneg_left hMass (by positivity)
        _ = (8640/(M*v))*(H/u) := by unfold R; field_simp; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hu).mpr hHu)
    rw [mul_comm (π.real univ),show B/(M*v) = 8*(K/(M*v))+8640/(M*v) by unfold B; ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hThermal (by norm_num)) hRV
  have hS : Integrable (fun z => Real.sqrt (A z)) π := by
    refine Integrable.mono' (hAi.abs.add (integrable_const 1))
      hAi.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable ?_
    filter_upwards [hA₀] with z hz
    change ‖Real.sqrt (A z)‖ ≤ |A z|+1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg hz]
    nlinarith only [Real.sq_sqrt hz,sq_nonneg (Real.sqrt (A z)-1)]
  have hScale : Real.sqrt R*(∫ z, Real.sqrt (A z) ∂π) ≤ (B/(M*v))*Real.sqrt (H/u) := by
    calc
      _ ≤ Real.sqrt R*(Real.sqrt (B/(M*v))*Real.sqrt v) :=
        mul_le_mul_of_nonneg_left ((sqrt_thermal_integral hAi hA₀).trans
          (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hMass)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
      _ = Real.sqrt (4320*B)/(M*v)*Real.sqrt (H/u) := by
        rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul hR]
        rw [show R*(B/(M*v)*v) = ((4320*B)/(M*v)^2)*(H/u) by
          unfold R
          field_simp]
        rw [Real.sqrt_mul (by positivity),Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hB hB₀).trans_eq
          (by ring : B*B = B^2))).trans_eq (Real.sqrt_sq hB₀)
  have hPoint : ∀ᵐ z ∂π, |F z| ≤ (L*W)*A z+(L*20000*Real.sqrt R)*Real.sqrt (A z) := by
    filter_upwards [hPrice] with z hz
    exact hz.trans_eq (by unfold W A; ring)
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hFi.abs
    ((hAi.const_mul _).add (hS.const_mul _)) hPoint).trans ?_)
  change (∫ z, (L*W)*A z+(L*20000*Real.sqrt R)*Real.sqrt (A z) ∂π) ≤ _
  rw [integral_add (hAi.const_mul _) (hS.const_mul _),integral_const_mul,integral_const_mul]
  calc
    _ = (L*W)*(∫ z, A z ∂π)+(L*20000)*(Real.sqrt R*(∫ z, Real.sqrt (A z) ∂π)) := by ring
    _ ≤ (L*W)*(B/(M*v))+(L*20000)*((B/(M*v))*Real.sqrt (H/u)) :=
      add_le_add (mul_le_mul_of_nonneg_left hA (by unfold W; positivity))
        (mul_le_mul_of_nonneg_left hScale (by positivity))
    _ = _ := by unfold W B; ring

theorem exterior_width_ratio {r A H : ℝ} (hr : 0 < r)
    (hA : A ≤ r^(-(7/20:ℝ))) (hH : H ≤ r*A) :
    Real.sqrt (H/(r^(1/10:ℝ))) ≤ r^(11/40:ℝ) := by
  have hD : 0 < r^(1/10:ℝ) := Real.rpow_pos_of_pos hr _
  have hR : H/(r^(1/10:ℝ)) ≤ r^(11/20:ℝ) := by
    calc
      _ ≤ (r*r^(-(7/20:ℝ)))/(r^(1/10:ℝ)) :=
        div_le_div_of_nonneg_right (hH.trans (mul_le_mul_of_nonneg_left hA hr.le)) hD.le
      _ = _ := by
        conv_lhs => lhs; lhs; rw [← Real.rpow_one r]
        rw [← Real.rpow_add hr, ← Real.rpow_sub hr]
        congr 1
        norm_num
  exact (Real.sqrt_le_sqrt hR).trans_eq (by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hr.le]
    congr 1
    norm_num)

end
end SKSharp.UpperFlank
