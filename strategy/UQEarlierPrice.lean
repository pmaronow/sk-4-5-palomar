module
public import UQExteriorReplacement
public import UQScalarAssignments

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem sqrt_thermal_integral {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsFiniteMeasure π] {T : Ω → ℝ} (hT : Integrable T π) (hT₀ : 0 ≤ᵐ[π] T) :
    (∫ z, Real.sqrt (T z) ∂π) ≤ Real.sqrt (∫ z, T z ∂π)*Real.sqrt (π.real univ) := by
  have h := Energy.integral_abs_le_sqrt_mul (f := fun z => Real.sqrt (T z))
    hT (integrable_const (1:ℝ)) hT₀ (.of_forall fun _ => zero_le_one)
    (.of_forall fun _ => by rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_one,mul_one])
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _), integral_const, smul_eq_mul, mul_one] using h

theorem prescribed_earlier_arm_price {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsFiniteMeasure π] {F G T : Ω → ℝ} {M v H u K B L a : ℝ}
    (hM : 0 < M) (hv : 0 < v) (hH : 0 ≤ H) (hu : 0 < u) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hFi : Integrable F π)
    (hTi : Integrable T π) (hT₀ : 0 ≤ᵐ[π] T)
    (hMass : π.real univ ≤ v) (hThermal : (∫ z, T z ∂π) ≤ K/(M*v))
    (hReplace : ∀ᵐ z ∂π,
      |F z-G z| ≤ 2*H*T z*B+2*H*Real.sqrt (H/(M*v^2*u))*Real.sqrt (T z)*L)
    (hCancel : ∀ᵐ z ∂π, |G z| ≤ H*T z*a) :
    |∫ z, F z ∂π| ≤ H*(K/(M*v))*(a+2*B+2*L*Real.sqrt (H/u)) := by
  have hMv : 0 < M*v := mul_pos hM hv
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hS : Integrable (fun z => Real.sqrt (T z)) π := by
    refine Integrable.mono' (hTi.abs.add (integrable_const 1))
      hTi.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable ?_
    filter_upwards [hT₀] with z hz
    change ‖Real.sqrt (T z)‖ ≤ |T z| + 1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg hz]
    nlinarith [Real.sq_sqrt hz,sq_nonneg (Real.sqrt (T z)-1)]
  have hSI := sqrt_thermal_integral hTi hT₀
  have hScale :
      Real.sqrt (H/(M*v^2*u)) * (∫ z, Real.sqrt (T z) ∂π) ≤
        (K/(M*v))*Real.sqrt (H/u) := by
    calc
      _ ≤ Real.sqrt (H/(M*v^2*u))*(Real.sqrt (K/(M*v))*Real.sqrt v) :=
        mul_le_mul_of_nonneg_left (hSI.trans (mul_le_mul
          (Real.sqrt_le_sqrt hThermal) (Real.sqrt_le_sqrt hMass) (Real.sqrt_nonneg _) (by positivity)))
          (Real.sqrt_nonneg _)
      _ = Real.sqrt K / (M*v) * Real.sqrt (H/u) := by
        rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
        rw [show H/(M*v^2*u)*(K/(M*v)*v) = (K/(M*v)^2)*(H/u) by
          field_simp]
        rw [Real.sqrt_mul (by positivity),Real.sqrt_div hK₀,Real.sqrt_sq hMv.le]
      _ ≤ _ := by
        gcongr
        nlinarith [Real.sq_sqrt hK₀,Real.sqrt_nonneg K]
  have hBound : ∀ᵐ z ∂π, |F z| ≤
      (H*(a+2*B))*T z+(2*H*Real.sqrt (H/(M*v^2*u))*L)*Real.sqrt (T z) := by
    filter_upwards [hReplace,hCancel] with z hR hG
    calc
      |F z| = |F z-G z+G z| := by rw [sub_add_cancel]
      _ ≤ |F z-G z|+|G z| := abs_add_le _ _
      _ ≤ _ := (add_le_add hR hG).trans_eq (by ring)
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae hFi.abs ((hTi.const_mul _).add (hS.const_mul _)) hBound).trans ?_)
  change (∫ z, H*(a+2*B)*T z+(2*H*Real.sqrt (H/(M*v^2*u))*L)*Real.sqrt (T z) ∂π) ≤ _
  rw [integral_add (hTi.const_mul _) (hS.const_mul _),integral_const_mul,integral_const_mul]
  calc
    _ = (H*(a+2*B))*(∫ z, T z ∂π)+(2*H*L)*(Real.sqrt (H/(M*v^2*u))*(∫ z, Real.sqrt (T z) ∂π)) := by ring
    _ ≤ (H*(a+2*B))*(K/(M*v))+(2*H*L)*((K/(M*v))*Real.sqrt (H/u)) :=
      add_le_add (mul_le_mul_of_nonneg_left hThermal (by positivity))
        (mul_le_mul_of_nonneg_left hScale (by positivity))
    _ = _ := by ring

end
end SKSharp.UpperFlank
