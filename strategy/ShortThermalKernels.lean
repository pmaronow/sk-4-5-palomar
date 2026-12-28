module
public import ShortThermalPath
public import ShortThermalMass

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper
open scoped ENNReal

namespace SKSharp.Thermal
noncomputable section

variable {D : Trial} {p q u : Level} {v A G : ℝ}

def resolutionPrice (D : Trial) (A G : ℝ) : ℝ :=
  34560*G/(clockMass D.N D.β D.ρ*A^2)

private theorem clockMass_pos (D : Trial) (ht : 0 < D.ρ) :
    0 < clockMass D.N D.β D.ρ := by
  change 0 < (D.N : ℝ) * (D.β^2 * D.ρ)
  exact mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) ht)

theorem residualCovariance_resolution (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hv : 0 < v) (hqu : q ≤ u) (hpu : p < u) (hvu : v ≤ (u : ℝ))
    (hA : 0 < A) (hG : 0 ≤ G) (hmean : expectedSelfOverlap D p ≤ G * max (p : ℝ) v)
    (hCDF : ∀ z ∈ Icc (v/2) 1, A*z ≤ cdf D z) :
    |residualCovariance D p q u| ≤
      Real.sqrt (resolutionPrice D A G) * resolution v p u *
        Real.sqrt (longitudinal D q) := by
  let U := (u : ℝ)
  let P := max (p : ℝ) v
  let Δ := (u : ℝ) - p
  let M := clockMass D.N D.β D.ρ
  let K := resolutionPrice D A G
  have hM : 0 < M := clockMass_pos D ht
  have hU : 0 < U := hv.trans_le hvu
  have hP : 0 < P := hv.trans_le (le_max_right _ _)
  have hΔ : 0 < Δ := sub_pos.mpr hpu
  have hK : 0 ≤ K := div_nonneg (by positivity) (mul_nonneg hM.le (sq_nonneg _))
  have hden : 0 < M * (A*U)^2 * Δ :=
    mul_pos (mul_pos hM (sq_pos_of_pos (mul_pos hA hU))) hΔ
  have hR : 0 ≤ resolution v p u := by
    unfold resolution
    exact div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hU.le (Real.sqrt_nonneg _))
  have he : (34560/(M*(A*U)^2*Δ))*(G*P) = K * (resolution v p u)^2 := by
    change _ = (34560*G/(M*A^2)) * (Real.sqrt P / (U*Real.sqrt Δ))^2
    simp only [div_pow, mul_pow, Real.sq_sqrt hP.le, Real.sq_sqrt hΔ.le]
    field_simp [hM.ne', hU.ne', hA.ne', hΔ.ne']
  have hV := (residualVariance_clock hN ht hpu hA fun z hz hz' =>
    hCDF z ⟨(by linarith : v/2 ≤ U/2).trans hz,hz'.trans u.property.2⟩).trans
      ((mul_le_mul_of_nonneg_left hmean (div_nonneg (by norm_num) hden.le)).trans_eq he)
  refine (residualCovariance_abs_le hN ht hqu).trans ?_
  rw [← longitudinal_eq_native D q]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt hV).trans_eq (by rw [Real.sqrt_mul hK, Real.sqrt_sq hR])

theorem weightDifference_physical (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hv : 0 < v) (hpq : p < q) (hqu : q ≤ u) (hvq : v ≤ (q : ℝ))
    (hA : 0 < A) (hG : 0 ≤ G) (hmean : expectedSelfOverlap D p ≤ G * max (p : ℝ) v)
    (hCDF : ∀ z ∈ Icc (v/2) 1, A*z ≤ cdf D z) :
    |weight v p - weight v q| * max (p : ℝ) v * |residualCovariance D p q u| ≤
      2 * Real.sqrt (resolutionPrice D A G) *
        (taper v q * Real.sqrt (longitudinal D q) / (Real.sqrt (max (p : ℝ) v) * q * Real.sqrt q)) := by
  let K := Real.sqrt (resolutionPrice D A G) * Real.sqrt (longitudinal D q)
  have hres := residualCovariance_resolution hN ht hv hqu (hpq.trans_le hqu)
    (hvq.trans hqu) hA hG hmean hCDF
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ |weight v p - weight v q| * max (p : ℝ) v *
        (Real.sqrt (resolutionPrice D A G) * resolution v p u * Real.sqrt (longitudinal D q)) :=
      mul_le_mul_of_nonneg_left hres (mul_nonneg (abs_nonneg _) (hv.le.trans (le_max_right _ _)))
    _ = (|weight v p - weight v q| * max (p : ℝ) v * resolution v p u) * K := by
      unfold K
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (differenceKernel hv p.property.1 hpq hvq hqu) hK).trans_eq (by unfold K; ring)

theorem commonWeight_physical (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hv : 0 < v) (hpq : p ≤ q) (hqu : q ≤ u) (hpu : p < u) (hvu : v ≤ (u : ℝ))
    (hA : 0 < A) (hG : 0 ≤ G) (hmean : expectedSelfOverlap D p ≤ G * max (p : ℝ) v)
    (hCDF : ∀ z ∈ Icc (v/2) 1, A*z ≤ cdf D z) :
    weight v p * ((u : ℝ)-p) * |residualCovariance D p q u| ≤
      Real.sqrt (resolutionPrice D A G) * (taper v q * Real.sqrt (longitudinal D q) /
        (max (p : ℝ) v * Real.sqrt (max (p : ℝ) v) * Real.sqrt u)) := by
  let K := Real.sqrt (resolutionPrice D A G) * Real.sqrt (longitudinal D q)
  have hres := residualCovariance_resolution hN ht hv hqu hpu hvu hA hG hmean hCDF
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ weight v p * ((u : ℝ)-p) *
        (Real.sqrt (resolutionPrice D A G) * resolution v p u * Real.sqrt (longitudinal D q)) :=
      mul_le_mul_of_nonneg_left hres (mul_nonneg (by unfold weight; positivity) (sub_nonneg.mpr hpu.le))
    _ = (weight v p * ((u : ℝ)-p) * resolution v p u) * K := by
      unfold K
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (commonKernel hv p.property.1 hpq hpu) hK).trans_eq (by unfold K; ring)

theorem missingClock_physical (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hv : 0 < v) (hpq : p ≤ q) (hqu : q ≤ u) :
    weight v p * |residualCovariance D p q u| ≤
      (v^2)⁻¹ * (taper v p * Real.sqrt (longitudinal D p)) *
        (taper v q * Real.sqrt (longitudinal D q)) := by
  have hV := (residualCovariance_abs_le hN ht hqu (p := p)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (residualVariance_le hN ht (hpq.trans hqu)))
      (Real.sqrt_nonneg _))
  rw [longitudinal_eq_native, longitudinal_eq_native] at hV
  obtain ⟨hθp, hθpq, _⟩ := taperBounds hv hpq
  have hω : weight v p ≤ (v^2)⁻¹ * (taper v p * taper v q) := by
    rw [weight, div_eq_mul_inv, mul_comm ((v^2)⁻¹)]
    apply mul_le_mul (by nlinarith only [mul_le_mul_of_nonneg_left hθpq hθp]) _ (by positivity)
      (mul_nonneg hθp (hθp.trans hθpq))
    exact inv_anti₀ (sq_pos_of_pos hv) (pow_le_pow_left₀ hv.le (le_max_right _ _) 2)
  refine (mul_le_mul hω hV (abs_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (mul_nonneg hθp (hθp.trans hθpq)))).trans_eq ?_
  ring

end
end SKSharp.Thermal
