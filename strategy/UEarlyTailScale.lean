module
public import URankScale
public import UShortTail

@[expose] public section

open Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

theorem logSize_le_ell {n : ℕ} (hn : 0 < n) : logSize n ≤ 5*ell n := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := Real.log_le_log (by positivity : 0 < 2+(n:ℝ)) (show 2+(n:ℝ)≤3*n by linarith only [hN₁])
  rw [Real.log_mul (by norm_num) hN.ne'] at h
  have h3 := Real.log_le_sub_one_of_pos (show 0 < (3:ℝ) by norm_num)
  unfold logSize ell radius
  rw [Real.log_rpow hN]
  linarith only [h,h3]

theorem early_logSize_power {C p γ : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ)
    (B a : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → A ≤ (ell n)^B →
      C*logSize n^p*A^a ≤ (radius n)^(-γ) := by
  let k := ⌈p⌉₊
  let K := C*5^k
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))
  filter_upwards [eventually_gt_atTop (0:ℕ),polylog_negligible hK hγ (k+B*a)] with n hn h nA hA hAb
  have hL : 1 ≤ logSize n := le_add_of_nonneg_right (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n]))
  have hLog : logSize n^p ≤ (5*ell n)^k := by
    refine (Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil p)).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans hL) (logSize_le_ell hn) _
  have hAp : nA^a ≤ (ell n)^(B*a) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans hA) hAb _
  have hstep : C*logSize n^p*nA^a ≤ (C*(5*ell n)^k)*(ell n)^(B*a) := mul_le_mul
    (mul_le_mul_of_nonneg_left hLog (zero_le_one.trans hC)) hAp (by positivity [zero_le_one.trans hA])
    (by positivity [zero_le_one.trans hC,zero_le_one.trans (ell_ge_one hn)])
  calc
    _ ≤ _ := hstep
    _ = K*(ell n)^(k+B*a) := by unfold K; rw [mul_pow,pow_add]; ring
    _ ≤ _ := h

theorem early_tail_scale {β C F : ℝ} (hβ : 1 ≤ β) (hC : 1 ≤ C) (hF : 1 ≤ F) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A v : ℝ, 1 ≤ A → A ≤ (ell n)^B → A^(-(501/500:ℝ)) ≤ v →
      let r := radius n
      let M := β^2*A/r^3
      rankWidth r A ≤ v ∧
      C*logSize n^(2:ℝ)/(M*scheduledFloor n β) ≤ r^2*A^(-(1001/1000:ℝ)) ∧
      (F*logSize n^F/M)/v^2 ≤ r^2*A^(-(1001/1000:ℝ)) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),early_logSize_power (p:=2) hC
    (by norm_num : (0:ℝ)<1/5) B 2,early_logSize_power (p:=F) hF
    (by norm_num : (0:ℝ)<1/5) B 5,polylog_negligible (by norm_num : (1:ℝ)≤1)
    (by norm_num : (0:ℝ)<1/5) (B*3)] with n hn hCLog hFLog hWLog A v hA hAb hv
  let r := radius n
  let M := β^2*A/r^3
  have hr : 0 < r := radius_pos hn
  have hr₁ : r ≤ 1 := radius_le hn
  have hLog : 0 ≤ logSize n := zero_le_one.trans (le_add_of_nonneg_right
    (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])))
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hβ₀ := zero_lt_one.trans_le hβ
  have hPow : (A^2)⁻¹ ≤ v := by
    refine le_trans ?_ hv
    rw [← Real.rpow_natCast,← Real.rpow_neg hA₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hVInv : v⁻¹ ≤ A^2 := (inv_anti₀ (inv_pos.mpr (pow_pos hA₀ _)) hPow).trans_eq (inv_inv _)
  have hFloor : scheduledFloor n β = r^(4/5:ℝ)/β := by
    unfold scheduledFloor scheduledTilt r radius
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hRadius : r*r^(-(1/5:ℝ)) = r^(4/5:ℝ) := by
    rw [mul_comm,← Real.rpow_add_one hr.ne']; norm_num
  have hWidth : rankWidth r A ≤ v := by
    refine le_trans ?_ hPow
    rw [← one_div]
    apply (le_div_iff₀ (pow_pos hA₀ 2)).mpr
    have hA3 : A^3 ≤ r^(-(1/5:ℝ)) := by
      refine (show A^3 ≤ (ell n)^(B*3) by rw [pow_mul]; exact pow_le_pow_left₀ hA₀.le hAb _).trans ?_
      simpa only [one_mul] using hWLog
    calc
      rankWidth r A * A^2 ≤ r*A^3 := by
        unfold rankWidth
        rw [show A^3 = (A*A)*A by ring]
        have hP := (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (1/250:ℝ) ≤ 1)).trans_eq (Real.rpow_one A)
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hr.le) (sq_nonneg A)).trans_eq (by ring)
      _ ≤ r*r^(-(1/5:ℝ)) := mul_le_mul_of_nonneg_left hA3 hr.le
      _ = r^(4/5:ℝ) := hRadius
      _ ≤ 1 := Real.rpow_le_one hr.le hr₁ (by norm_num)
  have hR : r^2/(A^2) ≤ r^2*A^(-(1001/1000:ℝ)) := by
    rw [div_eq_mul_inv,← Real.rpow_natCast A 2,← Real.rpow_neg hA₀.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (sq_nonneg r)
  refine ⟨hWidth,?_,?_⟩
  · change C*logSize n^(2:ℝ)/(M*scheduledFloor n β) ≤ _
    apply le_trans _ hR
    apply (le_div_iff₀ (pow_pos hA₀ 2)).mpr
    have hβA : 1 ≤ β*A := one_le_mul_of_one_le_of_one_le hβ hA
    calc
      _ = (β*A)⁻¹*(r^(11/5:ℝ)*(C*logSize n^(2:ℝ)*A^2)) := by
        rw [hFloor]
        unfold M
        have he : r^(11/5:ℝ)*r^(4/5:ℝ) = r^3 := by rw [← Real.rpow_add hr]; norm_num
        field_simp
        rw [← he]
        ring
      _ ≤ r^(11/5:ℝ)*(C*logSize n^(2:ℝ)*A^2) := mul_le_of_le_one_left
        (by positivity [zero_le_one.trans hC]) (inv_le_one_of_one_le₀ hβA)
      _ ≤ r^(11/5:ℝ)*r^(-(1/5:ℝ)) := mul_le_mul_of_nonneg_left (hCLog A hA hAb) (by positivity)
      _ = r^2 := by rw [← Real.rpow_add hr]; norm_num
  · change (F*logSize n^F/M)/v^2 ≤ _
    apply le_trans _ hR
    apply (le_div_iff₀ (pow_pos hA₀ 2)).mpr
    have hβ2 : (β^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hβ)
    have hV : v⁻¹^2 ≤ A^4 := (pow_le_pow_left₀ (inv_nonneg.mpr hv₀.le) hVInv 2).trans_eq (by ring)
    have hG : 0 ≤ F*logSize n^F := by positivity [zero_le_one.trans hF]
    calc
      _ = (β^2)⁻¹*((r^3*(F*logSize n^F*A))*v⁻¹^2) := by unfold M; field_simp
      _ ≤ (r^3*(F*logSize n^F*A))*v⁻¹^2 := mul_le_of_le_one_left (by positivity) hβ2
      _ ≤ (r^3*(F*logSize n^F*A))*A^4 := mul_le_mul_of_nonneg_left hV (by positivity)
      _ = r^3*(F*logSize n^F*A^5) := by ring
      _ ≤ r^3*r^(-(1/5:ℝ)) := mul_le_mul_of_nonneg_left (hFLog A hA hAb) (by positivity)
      _ ≤ r^2 := by
        rw [← Real.rpow_natCast r 3,← Real.rpow_add hr,← Real.rpow_natCast r 2]
        exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num)

end
end SKSharp.UpperFlank
