module
public import UTrialRows

@[expose] public section

open MeasureTheory Set SKUpper
open scoped NNReal

namespace SKSharp
noncomputable section

theorem actualExtendedMean_secants (D : Trial) (clock : VarianceClockGeometry D)
    (p q : Level) (hpq : p ≤ q) :
    0 ≤ extendedMean D q - extendedMean D p ∧
      extendedMean D q - extendedMean D p ≤ 16*((q:ℝ)-(p:ℝ)) := by
  obtain ⟨_,hα,hd,_,_,_,_,slope,defn,_,_,hSpeed⟩ := clock
  obtain rfl | hlt := eq_or_lt_of_le hpq
  · simp
  have hq : (p:ℝ) < (q:ℝ) := hlt
  have ⟨hLo,hHi⟩ := slope p q hlt
  have he (t : Level) : scalarSpeed D * (varianceMap D t : ℝ) =
      fieldSpeed D.β D.ρ * (t:ℝ) + incidentVariance D * extendedMean D t := by
    rw [defn t]
    field_simp
  have hcf : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg D.β) D.timeRange.1
  have hLo' := mul_le_mul_of_nonneg_left hLo hd.le
  have hHi' := mul_le_mul_of_nonneg_left hHi hd.le
  rw [mul_sub (scalarSpeed D) (varianceMap D q : ℝ),he,he] at hLo' hHi'
  have hCancel : scalarSpeed D * (fieldSpeed D.β D.ρ / scalarSpeed D) =
      fieldSpeed D.β D.ρ := by field_simp
  rw [← mul_assoc,hCancel] at hLo'
  have hα₀ : 0 ≤ incidentVariance D*(extendedMean D q-extendedMean D p) := by
    linarith only [hLo']
  have hα₄ : 0 ≤ fieldSpeed D.β D.ρ *((q:ℝ)-(p:ℝ)) :=
    mul_nonneg hcf (sub_nonneg.mpr hq.le)
  have hSpeed' : scalarSpeed D ≤ 4*incidentVariance D := (div_le_iff₀ hα).mp hSpeed
  have hD' := mul_le_mul_of_nonneg_right hSpeed' (show 0 ≤ 4*((q:ℝ)-(p:ℝ)) by linarith only [hq])
  have hα₁ : incidentVariance D*(extendedMean D q-extendedMean D p) ≤
      incidentVariance D*(16*((q:ℝ)-(p:ℝ))) := by
    nlinarith only [hHi',hD',hα₄]
  exact ⟨nonneg_of_mul_nonneg_right hα₀ hα,le_of_mul_le_mul_left hα₁ hα⟩

theorem actualExtendedMean_regular (D : Trial) (clock : VarianceClockGeometry D) :
    Monotone (extendedMean D) ∧ LipschitzWith 16 (extendedMean D) := by
  constructor
  · intro p q h
    exact sub_nonneg.mp (actualExtendedMean_secants D clock p q h).1
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    have hBound (a b : Level) (hab : a ≤ b) :
        dist (extendedMean D a) (extendedMean D b) ≤ 16*dist a b := by
      have hh := actualExtendedMean_secants D clock a b hab
      rw [dist_comm (extendedMean D a),dist_comm a b,Real.dist_eq]
      change |extendedMean D b-extendedMean D a| ≤ 16*|(b:ℝ)-(a:ℝ)|
      rw [abs_of_nonneg hh.1,abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ (b:ℝ) from hab))]
      exact hh.2
    change dist (extendedMean D p) (extendedMean D q) ≤ 16*dist p q
    rcases le_total p q with hpq | hqp
    · exact hBound p q hpq
    · rw [dist_comm (extendedMean D p),dist_comm p]
      exact hBound q p hqp

end
end SKSharp
