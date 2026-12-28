module
public import UShortFractionLevel

@[expose] public section

open Function MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem fractionalLevel_clock_real (D : Trial) (clock : VarianceClockGeometry D)
    (p q θ : Level) :
    (varianceMap D (fractionalLevel D clock p q θ):ℝ) =
      (varianceMap D p:ℝ)+((varianceMap D q:ℝ)-(varianceMap D p:ℝ))*(θ:ℝ) := by
  rw [fractionalLevel_clock]
  change (1-(θ:ℝ))*(varianceMap D p:ℝ)+(θ:ℝ)*(varianceMap D q:ℝ) = _
  ring

theorem short_interval_average (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    (∫ θ in (0:ℝ)..1, f (a+(b-a)*θ)) = (∫ x in a..b, f x)/(b-a) := by
  have h := intervalIntegral.integral_comp_add_mul (a:=0) (b:=1) f (sub_ne_zero.mpr hab.ne') a
  have he : a+(b-a)*1 = b := by ring
  simpa only [mul_zero,add_zero,he,smul_eq_mul,div_eq_mul_inv,mul_comm] using h

theorem trialSlopeDelta_between (D : Trial) (k : ℝ) (t a b q : Level) :
    trialSlopeDelta D k t b q - trialSlopeDelta D k t a q = trialSlopeDelta D k a b q := by
  unfold trialSlopeDelta
  ring

theorem integrated_fraction_price {T Θ : Type*} [MeasurableSpace T] [MeasurableSpace Θ]
    (χ : Measure T) [SFinite χ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {F : T → Θ → ℝ} (hF : Integrable (uncurry F) (χ.prod ν)) {C : ℝ}
    (hBound : ∀ᵐ θ ∂ν, (∫ z, |F z θ| ∂χ) ≤ C) :
    (∫ z, |∫ θ, F z θ ∂ν| ∂χ) ≤ C := by
  have hAbs : Integrable (uncurry (fun z θ => |F z θ|)) (χ.prod ν) := hF.abs
  calc
    _ ≤ ∫ z, ∫ θ, |F z θ| ∂ν ∂χ :=
      integral_mono_ae hF.integral_prod_left.abs hAbs.integral_prod_left
        (.of_forall fun _ => abs_integral_le_integral_abs)
    _ = ∫ θ, ∫ z, |F z θ| ∂χ ∂ν := integral_integral_swap hAbs
    _ ≤ ∫ _ : Θ, C ∂ν := integral_mono_ae hAbs.integral_prod_right (integrable_const _) hBound
    _ = C := by simp

theorem integrated_short_interval_price {T : Type*} [MeasurableSpace T]
    (χ : Measure T) [SFinite χ] {a b : T → ℝ} {F : T → ℝ → ℝ}
    (hAB : ∀ᵐ z ∂χ, a z < b z)
    (hF : Integrable (uncurry (fun z θ => F z (a z+(b z-a z)*θ)))
      (χ.prod (volume.restrict (Ioc (0:ℝ) 1))))
    {C : ℝ} (hBound : ∀ᵐ θ ∂volume.restrict (Ioc (0:ℝ) 1),
      (∫ z, |F z (a z+(b z-a z)*θ)| ∂χ) ≤ C) :
    (∫ z, |(∫ x in a z..b z, F z x)/(b z-a z)| ∂χ) ≤ C := by
  let ν : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  let _ : IsProbabilityMeasure ν := ⟨by simp [ν,Real.volume_Ioc]⟩
  have h := integrated_fraction_price χ ν hF hBound
  refine le_trans ?_ h
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hAB] with z hz
  rw [← short_interval_average (F z) hz,intervalIntegral.integral_of_le zero_le_one]

end
end SKSharp.UpperFlank
