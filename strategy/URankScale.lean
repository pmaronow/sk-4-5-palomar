module
public import URankSchedule

@[expose] public section

open Filter
namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

theorem polylog_negligible {C γ : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(ell n)^p ≤ (radius n)^(-γ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),large_power_negligible hC
    (by norm_num : (0:ℝ) ≤ 1) hγ p] with n hn h
  have hp : ((1:ℕ):ℝ) ≤ (1:ℝ)*(ell n)^(1/3:ℝ) := by
    rw [Nat.cast_one,one_mul]
    exact Real.one_le_rpow (ell_ge_one hn) (by norm_num)
  simpa only [pow_one] using h 1 hp

set_option maxHeartbeats 1600000 in
theorem upper_schedule_small {D J : ℝ} (hJ : 0 ≤ J) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d j : ℕ, (d:ℝ)+1 ≤ D*(ell n)^(1/3:ℝ) →
      (j:ℝ) ≤ J*ell n →
      ∀ A v : ℝ, 1 ≤ A → A ≤ (ell n)^B → A^(-(501/500:ℝ)) ≤ v →
        (∀ i ≤ d, 16*upperGrowth A j*(2:ℝ)^i*upperRankShift (radius n) A i ≤
          (radius n)^(499/500:ℝ)) ∧
        2*upperRankShift (radius n) A d ≤ v/upperGrowth A j := by
  let C := (1+J)^6
  have hC : 1 ≤ C := one_le_pow₀ (by linarith only [hJ])
  have hC' : 1 ≤ 16*C := by linarith only [hC]
  filter_upwards [eventually_gt_atTop (0:ℕ),
    polylog_negligible hC' (by norm_num : (0:ℝ) < 1/1000) (B*(upperShiftExponent+51)+6),
    polylog_negligible hC (by norm_num : (0:ℝ) < 1/1000) (B*52+6),
    quadratic_power_negligible (D:=D) (by norm_num : (0:ℝ) < 1/1000) 33]
    with n hn hPoly hPoly' hQuad d j hd hj A v hA hAb hv
  let r := radius n
  let ℓ := ell n
  let P := upperGrowth A j
  have hr := radius_pos hn
  have hℓ := ell_ge_one hn
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hJlog : (j:ℝ)+1 ≤ (1+J)*ℓ := by linarith only [hj,hℓ]
  have hJpow : ((j:ℝ)+1)^6 ≤ C*ℓ^6 := by
    exact (pow_le_pow_left₀ (by positivity) hJlog 6).trans_eq (by unfold C; rw [mul_pow])
  have hApow (k : ℕ) : A^k ≤ ℓ^(B*k) := by rw [pow_mul]; exact pow_le_pow_left₀ hA₀.le hAb _
  have hScale : ∀ i ≤ d, 16*P*(2:ℝ)^i*upperRankShift r A i ≤ r^(499/500:ℝ) := by
    intro i hi
    have he : 32*(i+1)^2+i ≤ 33*(d+1)^2 := by
      have hh : (i+1)^2 ≤ (d+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ hi) _
      have hi' : i ≤ (i+1)^2 := by
        have hm := Nat.le_mul_of_pos_left (i+1) (by omega : 0 < i+1)
        rw [pow_two]
        omega
      nlinarith only [hh,hi']
    have h2 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he).trans (hQuad d hd)
    have hPol : 16*A^(upperShiftExponent+51)*((j:ℝ)+1)^6 ≤ r^(-(1/1000:ℝ)) := by
      calc
        _ ≤ 16*ℓ^(B*(upperShiftExponent+51))*(C*ℓ^6) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hApow _) (by norm_num)) hJpow
            (by positivity) (by positivity [(zero_le_one.trans hℓ)])
        _ = (16*C)*ℓ^(B*(upperShiftExponent+51)+6) := by rw [pow_add]; ring
        _ ≤ _ := hPoly
    calc
      _ = r*(16*A^(upperShiftExponent+51)*((j:ℝ)+1)^6)*(2:ℝ)^(32*(i+1)^2+i) := by
        unfold P upperGrowth upperRankShift upperShift
        rw [pow_add A upperShiftExponent 51,show (51:ℕ)=50+1 by decide,pow_add A 50 1,pow_one,pow_add]
        ring
      _ ≤ r*r^(-(1/1000:ℝ))*r^(-(1/1000:ℝ)) := mul_le_mul
        (mul_le_mul_of_nonneg_left hPol hr.le) h2 (by positivity) (by positivity)
      _ = _ := by
        nth_rw 1 [← Real.rpow_one r]
        rw [← Real.rpow_add hr,← Real.rpow_add hr]
        norm_num
        rfl
  refine ⟨hScale,?_⟩
  have hP₁ : 1 ≤ P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA)
    (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) j]))
  have hP₀ := zero_lt_one.trans_le hP₁
  have hEnd : 2*upperRankShift r A d ≤ r^(499/500:ℝ) := by
    have h : (2:ℝ) ≤ 16*P*(2:ℝ)^d := by
      have h1 : 1 ≤ P*(2:ℝ)^d := one_le_mul_of_one_le_of_one_le hP₁ (one_le_pow₀ (by norm_num))
      linarith only [h1]
    exact (mul_le_mul_of_nonneg_right h (upperRankShift_pos hr hA₀ d).le).trans (hScale d le_rfl)
  have hV : v⁻¹ ≤ A^2 := by
    refine (inv_anti₀ (Real.rpow_pos_of_pos hA₀ _) hv).trans ?_
    rw [← Real.rpow_neg hA₀.le,neg_neg,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hV' : P/v ≤ r^(-(1/1000:ℝ)) := by
    calc
      _ = (A^50*v⁻¹)*((j:ℝ)+1)^6 := by unfold P upperGrowth; ring
      _ ≤ A^52*(C*ℓ^6) := by
        have h : A^50*v⁻¹ ≤ A^52 := by
          rw [show (52:ℕ)=50+2 by decide,pow_add]
          exact mul_le_mul_of_nonneg_left hV (pow_nonneg hA₀.le _)
        exact mul_le_mul h hJpow (by positivity) (pow_nonneg hA₀.le _)
      _ ≤ ℓ^(B*52)*(C*ℓ^6) :=
        mul_le_mul_of_nonneg_right (hApow _) (mul_nonneg (zero_le_one.trans hC)
          (pow_nonneg (zero_le_one.trans hℓ) _))
      _ = C*ℓ^(B*52+6) := by rw [pow_add]; ring
      _ ≤ _ := hPoly'
  have hProd : (2*upperRankShift r A d)*(P/v) ≤ 1 := by
    calc
      _ ≤ r^(499/500:ℝ)*r^(-(1/1000:ℝ)) := mul_le_mul hEnd hV' (div_nonneg hP₀.le hv₀.le) (Real.rpow_nonneg hr.le _)
      _ = r^(997/1000:ℝ) := by rw [← Real.rpow_add hr]; norm_num; rfl
      _ ≤ 1 := Real.rpow_le_one hr.le (radius_le hn) (by norm_num)
  exact (le_div_iff₀ hP₀).mpr ((div_le_one hv₀).mp (by
    simpa only [mul_div_assoc] using hProd))

end
end SKSharp.UpperFlank
