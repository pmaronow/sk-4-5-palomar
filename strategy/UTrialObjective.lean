module
public import UActualWidth
public import UNativeMiddle
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp
noncomputable section

open private radius_rpow from UFarActual

theorem penalizedTrialObjective_price {n : ℕ} {β ρ P C₀ C₁ : ℝ}
    (O : Trial) (hO : AtTimeSumNode n β ρ O) (hOrd : Ordinary O) (μ : Profile O.s)
    (C : ℝ → ℝ) (hPen : Penalized (atProfile O μ) C)
    (hCenter : ρ*rankDistanceSq O.s (canonicalFreeRank O) C ≤ C₀*P)
    (hThermal : ρ*(∫ q, thermalSquare (atProfile O μ) q ∂freeMeasure (atProfile O μ)) ≤ P)
    (hVariance : ρ*integratedVariance (atProfile O μ) (freeMeasure (atProfile O μ)) ≤
      C₁*P+ρ*defect (atProfile O μ)/2) :
    let D := atProfile O μ
    fieldFunctional D.N D.β D.ρ D.s D.profile.val-timeSumMinimum n β ρ+
      ρ*(β^2/4*defect D) ≤ (β^2/2*(C₀+C₁+1))*P := by
  obtain ⟨hN,hβ,hTime,hFloor⟩ := hO
  let D := atProfile O μ
  have hMin : timeSumMinimum n β ρ = fieldFunctional O.N O.β O.ρ O.s O.profile.val := by
    rw [← ordinary_fieldMinimum_eq O hOrd,hN,hβ,hTime,hFloor]
    rfl
  let obj := fieldFunctional D.N D.β D.ρ D.s D.profile.val-timeSumMinimum n β ρ
  have hObj : 0 ≤ obj := by unfold obj; rw [hMin]; exact sub_nonneg.mpr (hOrd μ)
  have heq := (physicalTraceDecompositionV3 D hPen.1).defect_eq
  rw [mismatch D C hPen] at heq
  have hpen : obj + β^2*ρ/4*rankDistanceSq D.s (canonicalFreeRank D) C ≤
      β^2*ρ/4*rankDistanceSq O.s (canonicalFreeRank O) C := by
    have ht := hPen.2.2 O.profile
    change fieldFunctional D.N D.β D.ρ D.s D.profile.val +
        fieldSpeed D.β D.ρ/4*rankDistanceSq D.s (canonicalFreeRank D) C ≤
      fieldFunctional O.N O.β O.ρ O.s O.profile.val +
        fieldSpeed D.β D.ρ/4*rankDistanceSq O.s (canonicalFreeRank O) C at ht
    have hfs : fieldSpeed D.β D.ρ = β^2*ρ := by change O.β^2*O.ρ = _; rw [hβ,hTime]
    rw [hfs] at ht
    unfold obj
    rw [hMin]
    linarith only [ht]
  have hSum : ρ*(rankDistanceSq O.s (canonicalFreeRank O) C+integratedVariance D (freeMeasure D)) ≤
      (C₀+C₁)*P+ρ*defect D/2 := by
    linarith only [hCenter,hVariance]
  exact middleAlgebra (sq_nonneg β) hObj heq hpen hThermal hSum

theorem eventually_middleStart_le_of_late {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ,
      (radius n)^(-(7/20:ℝ)) < ρ/hardStart n → middleStart n c ≤ ρ := by
  filter_upwards [eventually_ge_atTop 1, eventuallyConst hc] with n hn hC
  intro ρ hLate
  have hn0 : 0 < n := by omega
  have hr := radius_pos hn0
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnR : 0 < (n:ℝ) := zero_lt_one.trans_le hN
  have hρ : (radius n)^(-(7/20:ℝ))*hardStart n < ρ :=
    (lt_div_iff₀ (pow_pos hr 2)).mp hLate
  have he : (radius n)^(-(7/20:ℝ))*hardStart n = (n:ℝ)^(-(33/100:ℝ)) := by
    change (radius n)^(-(7/20:ℝ))*(radius n)^2 = _
    rw [← Real.rpow_natCast,← Real.rpow_add hr,radius_rpow hn0]
    norm_num
  refine (le_trans ?_ (he ▸ hρ).le : middleStart n c ≤ ρ)
  unfold middleStart
  calc
    _ ≤ (n:ℝ)^(1/300:ℝ)*(n:ℝ)^(-(1/3:ℝ)) :=
      mul_le_mul_of_nonneg_right (hC.trans (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))) (by positivity)
    _ = _ := by rw [← Real.rpow_add hnR]; norm_num

end
end SKSharp
