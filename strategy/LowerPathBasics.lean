module
public import Maximum
public import QuantitativePaper.VectorOverlapScoreRegularity

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

def realPath (D : Trial) (t : ℝ) (ω : Point D) : Field D.N :=
  x D (projIcc 0 1 zero_le_one t) ω

theorem realPath_continuous (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (ω : Point D) :
    Continuous (fun t => realPath D t ω) :=
  (xCont hN hρ ω).comp continuous_projIcc

theorem realPath_measurable (D : Trial) :
    Measurable (Function.uncurry (realPath D)) := by
  have h : Measurable (fun ω : Point D => (show Sample D from ω)) :=
    fun _ h => h.nullMeasurableSet
  have hv : Measurable (fun z : ℝ × Point D =>
      (projIcc 0 1 zero_le_one z.1,(show Sample D from z.2).1)) :=
    (continuous_projIcc.measurable.comp measurable_fst).prodMk
      (measurable_fst.comp (h.comp measurable_snd))
  have hm := (measurable_uncurry_vectorMeasureSpinMean (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D)).comp hv
  exact (measurable_const (a := (Real.sqrt (D.N:ℝ))⁻¹)).smul hm

theorem realPath_norm (D : Trial) (t : ℝ) (ω : Point D) :
    ‖realPath D t ω‖ ≤ 1 := meanNorm D _ ω

theorem elapsedClock_linear_lower (D : Trial) (hρ : 0 ≤ D.ρ)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hc : ∀ z ∈ Icc (0:ℝ) 1, κ*z ≤ cdf D z) {a b : Level} (hab : a ≤ b) :
    clockMass D.N D.β D.ρ * (κ*(a:ℝ))^2 * ((b:ℝ)-a) ≤ elapsedClock D a b := by
  have hm : Monotone (fun r : ℝ => cdf D r ^ 2) :=
    fun x _ hxy => pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (Paper.parisiCDF_monotone _ hxy) 2
  have hd : (a:ℝ) ≤ b := hab
  have h := intervalIntegral.integral_mono_on (μ := volume) hd
    (intervalIntegrable_const (c := (κ*(a:ℝ))^2)) hm.intervalIntegrable (by
      intro z hz
      apply pow_le_pow_left₀ (mul_nonneg hκ a.property.1)
      exact (mul_le_mul_of_nonneg_left hz.1 hκ).trans (hc z
        ⟨a.property.1.trans hz.1,hz.2.trans b.property.2⟩))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  have hM : 0 ≤ clockMass D.N D.β D.ρ := by unfold clockMass fieldSpeed; positivity
  exact le_trans (le_of_eq (by ring : clockMass D.N D.β D.ρ * (κ*(a:ℝ))^2 * ((b:ℝ)-a) =
    clockMass D.N D.β D.ρ * (((b:ℝ)-a)*(κ*(a:ℝ))^2))) (mul_le_mul_of_nonneg_left h hM)

end
end SKSharp.Path
