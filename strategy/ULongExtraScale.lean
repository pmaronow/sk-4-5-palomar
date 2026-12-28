module
public import ULongRecoveryScale
public import UNativeNearData
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

open private radius_rpow from UFarActual

theorem clipDepth_count {n : ℕ} (hn : 0 < n) {H : ℝ} (hH : radius n ≤ H) :
    (⌈Real.logb 2 (2/H)⌉₊:ℝ) ≤ 5*logSize n := by
  have hr := radius_pos hn
  have hHp := hr.trans_le hH
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnr := zero_lt_one.trans_le hn1
  have hOne : (n:ℝ)^(1:ℝ) = n := Real.rpow_one _
  have hInv : 1/H ≤ n := calc
    _ ≤ 1/radius n := one_div_le_one_div_of_le hr hH
    _ = (n:ℝ)^(1/5:ℝ) := by rw [one_div,show radius n = (n:ℝ)^(-(1/5:ℝ)) from rfl,
      ← Real.rpow_neg hnr.le,neg_neg]
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq hOne
  have hArg : 2/H ≤ ((n:ℝ)+2)^2 := by
    rw [show 2/H = 2*(1/H) by ring]
    nlinarith only [hInv,sq_nonneg ((n:ℝ)+1)]
  have hR : 1 ≤ ((n:ℝ)+2)^2 := by nlinarith only [sq_nonneg ((n:ℝ)+1),hn1]
  have hlog₂ : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  have hMon : Real.logb 2 (2/H) ≤ Real.logb 2 (((n:ℝ)+2)^2) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos (by norm_num) hHp) hArg
  have hCount := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ)<2) hR)
  have hCount' := (Nat.cast_le.mpr (Nat.ceil_mono hMon) : (_:ℝ) ≤ _).trans hCount.le
  have hL : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith only [hn1])
  have hB : Real.logb 2 (((n:ℝ)+2)^2) ≤ 4*Real.log ((n:ℝ)+2) := by
    unfold Real.logb
    rw [Real.log_pow]
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ (2:ℝ)*Real.log ((n:ℝ)+2))
      (by norm_num : (0:ℝ)<1/2) hlog₂).trans_eq ?_
    ring
  unfold logSize
  rw [add_comm (2:ℝ)]
  linarith only [hCount',hB,hL]

theorem long_clock_floor_price {n : ℕ} (hn : 0 < n) {β ρ A v : ℝ}
    (hβ : 1 ≤ β) (hρ : 0 < ρ) (hA : 0 < A) (hN : A ≤ n)
    (hv : scheduledFloor n β ≤ v) :
    ρ/(clockMass n β ρ*v) ≤ pressureBudget n*A^(-(1/25:ℝ)) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hTilt : 0 < scheduledTilt n := Real.rpow_pos_of_pos hn0 _
  have hFloor : 0 < scheduledFloor n β := div_pos hTilt hβ0
  have hM : 0 < clockMass n β ρ := mul_pos hn0 (mul_pos (sq_pos_of_pos hβ0) hρ)
  have hEq : ρ/(clockMass n β ρ*scheduledFloor n β) = 1/((n:ℝ)*scheduledTilt n)/β := by
    unfold clockMass fieldSpeed scheduledFloor
    field_simp
  have hNtilt : (n:ℝ)*scheduledTilt n = (n:ℝ)^(21/25:ℝ) := by
    unfold scheduledTilt
    conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hn0]
    norm_num
  calc
    _ ≤ ρ/(clockMass n β ρ*scheduledFloor n β) :=
      div_le_div_of_nonneg_left hρ.le (mul_pos hM hFloor) (mul_le_mul_of_nonneg_left hv hM.le)
    _ = _ := hEq
    _ ≤ 1/((n:ℝ)*scheduledTilt n) := div_le_self (by positivity) hβ
    _ = pressureBudget n*(n:ℝ)^(-(1/25:ℝ)) := by
      change 1/((n:ℝ)*scheduledTilt n) = (radius n)^4*(n:ℝ)^(-(1/25:ℝ))
      rw [hNtilt,one_div,← Real.rpow_neg hn0.le,radius_four,← Real.rpow_add hn0]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hA hN (by norm_num))
      (show 0 ≤ (radius n)^4 from pow_nonneg (radius_pos hn).le _)

theorem long_clock_span_price {r A ρ M e : ℝ} (hr : 0 < r) (hA : 0 < A)
    (hρ : ρ = r^2*A) (hM : r^(-(3:ℝ))*A ≤ M) :
    ρ/(M*(r*A^e)) ≤ r^4*A^(-e) := by
  have he := Real.rpow_pos_of_pos hA e
  have hBase : 0 < r^(-(3:ℝ))*A := mul_pos (Real.rpow_pos_of_pos hr _) hA
  rw [hρ]
  calc
    _ ≤ (r^2*A)/((r^(-(3:ℝ))*A)*(r*A^e)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hBase (mul_pos hr he))
        (mul_le_mul_of_nonneg_right hM (by positivity))
    _ = _ := by
      rw [Real.rpow_neg hr.le,show r^(3:ℝ)=r^3 by norm_num,Real.rpow_neg hA.le]
      field_simp

theorem long_relativeLogs {C k : ℝ} (hk : 0 ≤ k) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ A : ℝ,
      logSize n^B ≤ A → C*logSize n^k ≤ A^(1/1000:ℝ) ∧ 4 ≤ A^(3/200:ℝ) := by
  let B := 1000*(k+1)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  let n₀ := ⌈Real.exp (max C 4)⌉₊
  filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
  intro A hA
  have hn₀ : 0 < n := by omega
  have hN₀ : n₀ ≤ n := by omega
  have hLarge : Real.exp (max C 4) ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN₀)
  have hLg := Real.log_le_log (Real.exp_pos _) hLarge
  rw [Real.log_exp] at hLg
  have hLn := Real.log_le_log (Nat.cast_pos.mpr hn₀ : 0 < (n:ℝ))
    (by linarith : (n:ℝ) ≤ 2+(n:ℝ))
  have hL₁ := upperLogSize_ge_one n
  have hLp : 0 < logSize n := zero_lt_one.trans_le hL₁
  have hC' : C ≤ logSize n := by unfold logSize; linarith only [le_max_left C 4,hLg,hLn]
  have h4 : 4 ≤ logSize n := by unfold logSize; linarith only [le_max_right C 4,hLg,hLn]
  have hA₁ : 1 ≤ A := (Real.one_le_rpow hL₁ hB.le).trans hA
  have hPow : logSize n^(k+1) ≤ A^(1/1000:ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hLp.le _) hA (by norm_num : 0 ≤ (1/1000:ℝ))
    rwa [← Real.rpow_mul hLp.le,show B*(1/1000:ℝ) = k+1 by unfold B; ring] at h
  refine ⟨?_,h4.trans ?_⟩
  · have he := Real.rpow_one (logSize n)
    have hp := mul_le_mul_of_nonneg_right (hC'.trans_eq he.symm) (Real.rpow_nonneg hLp.le k)
    rw [← Real.rpow_add hLp,show (1:ℝ)+k=k+1 by ring] at hp
    exact hp.trans hPow
  · calc
      _ ≤ logSize n^(k+1) := le_of_eq_of_le (Real.rpow_one _).symm
        (Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith))
      _ ≤ _ := hPow
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hA₁ (by norm_num)

end
end SKSharp.UpperFlank
