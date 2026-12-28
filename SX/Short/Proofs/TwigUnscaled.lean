module
public import SX.Short.Statements.TwigShift

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open SKSharp.Twig

noncomputable section

private theorem rpow_pow_aux {A : ℝ} (hA : 0 < A) (t : ℝ) (n : ℕ) :
    (A ^ t) ^ n = A ^ (t * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]

private theorem rate_eq_pow (k m : ℕ) : rate k m = ((2 : ℝ) ^ ((m + 1) ^ 2)) ^ k := by
  unfold rate
  rw [← pow_mul, mul_comm]

private theorem two_le_x (m : ℕ) : (2 : ℝ) ≤ (2 : ℝ) ^ ((m + 1) ^ 2) := by
  have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
  calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ ((m + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) h1

private theorem two_pow_le_x (m : ℕ) : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ ((m + 1) ^ 2) :=
  pow_le_pow_right₀ (by norm_num) (by nlinarith)

private theorem one_le_cube_sq {A v : ℝ} (hA : 1 ≤ A) (hv : A ^ (-(501/500:ℝ)) ≤ v) :
    1 ≤ A ^ 3 * v ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hp : 0 < A ^ (-(501/500:ℝ)) := Real.rpow_pos_of_pos hA0 _
  have h2 : (A ^ (-(501/500:ℝ))) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hp.le hv 2
  have h3 : A ^ 3 * (A ^ (-(501/500:ℝ))) ^ 2 = A ^ (249/250:ℝ) := by
    rw [rpow_pow_aux hA0, ← Real.rpow_natCast A 3, ← Real.rpow_add hA0]
    congr 1
    norm_num
  calc (1:ℝ) ≤ A ^ (249/250:ℝ) := Real.one_le_rpow hA (by norm_num)
    _ = A ^ 3 * (A ^ (-(501/500:ℝ))) ^ 2 := h3.symm
    _ ≤ A ^ 3 * v ^ 2 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hA0.le 3)

private theorem one_le_four_quartic {A v : ℝ} (hA : 1 ≤ A) (hv : A ^ (-(501/500:ℝ)) ≤ v) :
    1 ≤ A ^ 4 * v ^ 3 := by
  have hA0 : 0 < A := by linarith
  have hp : 0 < A ^ (-(501/500:ℝ)) := Real.rpow_pos_of_pos hA0 _
  have h2 : (A ^ (-(501/500:ℝ))) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hp.le hv 3
  have h3 : A ^ 4 * (A ^ (-(501/500:ℝ))) ^ 3 = A ^ (497/500:ℝ) := by
    rw [rpow_pow_aux hA0, ← Real.rpow_natCast A 4, ← Real.rpow_add hA0]
    congr 1
    norm_num
  calc (1:ℝ) ≤ A ^ (497/500:ℝ) := Real.one_le_rpow hA (by norm_num)
    _ = A ^ 4 * (A ^ (-(501/500:ℝ))) ^ 3 := h3.symm
    _ ≤ A ^ 4 * v ^ 3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hA0.le 4)

private theorem fine_bounds {A v : ℝ} (hA : 1 ≤ A) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 < 4 * A ^ (51/50:ℝ) * Real.sqrt v ∧ 4 * A ^ (51/50:ℝ) * Real.sqrt v ≤ 4 * A ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hsq : Real.sqrt v ≤ 1 := by
    have := Real.sqrt_le_sqrt hv1
    rwa [Real.sqrt_one] at this
  have hsqpos : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
  have hpow : A ^ (51/50:ℝ) ≤ A ^ 2 := by
    calc A ^ (51/50:ℝ) ≤ A ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      _ = A ^ 2 := Real.rpow_two A
  have hpowpos : 0 < A ^ (51/50:ℝ) := Real.rpow_pos_of_pos hA0 _
  refine ⟨mul_pos (mul_pos (by norm_num) hpowpos) hsqpos, ?_⟩
  calc 4 * A ^ (51/50:ℝ) * Real.sqrt v ≤ 4 * A ^ (51/50:ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) hpowpos.le)
    _ = 4 * A ^ (51/50:ℝ) := mul_one _
    _ ≤ 4 * A ^ 2 := by linarith

private theorem upperShift_bounds {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (m : ℕ) :
    r * A ^ (89/100:ℝ) ≤ SKSharp.UpperFlank.upperShift r A m ∧
      r ≤ SKSharp.UpperFlank.upperShift r A m := by
  have hA0 : 0 < A := by linarith
  have h1 : A ^ (89/100:ℝ) ≤ A ^ SKSharp.UpperFlank.upperShiftExponent := by
    calc A ^ (89/100:ℝ) ≤ A ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      _ = A ^ 1 := by rw [Real.rpow_one, pow_one]
      _ ≤ A ^ SKSharp.UpperFlank.upperShiftExponent :=
          pow_le_pow_right₀ hA (by unfold SKSharp.UpperFlank.upperShiftExponent; norm_num)
  have h2 : 1 ≤ A ^ SKSharp.UpperFlank.upperShiftExponent := one_le_pow₀ hA
  have h3 : (1:ℝ) ≤ (2:ℝ) ^ (32 * (m + 1) ^ 2) := one_le_pow₀ (by norm_num)
  have hE : 0 ≤ A ^ SKSharp.UpperFlank.upperShiftExponent := pow_nonneg hA0.le _
  unfold SKSharp.UpperFlank.upperShift
  constructor
  · calc r * A ^ (89/100:ℝ) ≤ r * A ^ SKSharp.UpperFlank.upperShiftExponent :=
          mul_le_mul_of_nonneg_left h1 hr.le
      _ = r * A ^ SKSharp.UpperFlank.upperShiftExponent * 1 := (mul_one _).symm
      _ ≤ r * A ^ SKSharp.UpperFlank.upperShiftExponent * (2:ℝ) ^ (32 * (m + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hr.le hE)
  · calc r = r * 1 * 1 := by ring
      _ ≤ r * A ^ SKSharp.UpperFlank.upperShiftExponent * (2:ℝ) ^ (32 * (m + 1) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hr.le) h3 zero_le_one (mul_nonneg hr.le hE)

private theorem radius_five {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * ((N : ℝ) ^ (-(1/5:ℝ))) ^ 5 = 1 := by
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNp.ne'
  have h5 : (-(1/5:ℝ)) * ((5:ℕ):ℝ) = -1 := by norm_num
  rw [rpow_pow_aux hNp, h5, Real.rpow_neg_one, mul_inv_cancel₀ hN0]

private theorem MhW_ge_one {N : ℕ} (hN : 0 < N) {β ρ h W : ℝ} (hβ : 1 ≤ β ^ 2)
    (hρ : ((N : ℝ) ^ (-(1/5:ℝ))) ^ 2 ≤ ρ) (hρ0 : 0 ≤ ρ)
    (hh : (N : ℝ) ^ (-(1/5:ℝ)) ≤ h) (hW : (N : ℝ) ^ (-(1/5:ℝ)) ≤ W)
    (hr0 : 0 ≤ (N : ℝ) ^ (-(1/5:ℝ))) :
    1 ≤ (N : ℝ) * (β ^ 2 * ρ) * h * W ^ 2 := by
  have h5 := radius_five hN
  set r := (N : ℝ) ^ (-(1/5:ℝ)) with hr_def
  have hβρ : ρ ≤ β ^ 2 * ρ := le_mul_of_one_le_left hρ0 hβ
  have hβρ0 : 0 ≤ β ^ 2 * ρ := le_trans hρ0 hβρ
  have a1 : r ^ 2 * r ≤ (β ^ 2 * ρ) * h :=
    mul_le_mul (hρ.trans hβρ) hh hr0 hβρ0
  have a2 : r ^ 2 * r * r ^ 2 ≤ (β ^ 2 * ρ) * h * W ^ 2 :=
    mul_le_mul a1 (pow_le_pow_left₀ hr0 hW 2) (sq_nonneg r) (mul_nonneg hβρ0 (le_trans hr0 hh))
  have hNn : (0:ℝ) ≤ N := Nat.cast_nonneg N
  calc (1:ℝ) = (N : ℝ) * r ^ 5 := h5.symm
    _ = (N : ℝ) * (r ^ 2 * r * r ^ 2) := by ring
    _ ≤ (N : ℝ) * ((β ^ 2 * ρ) * h * W ^ 2) := mul_le_mul_of_nonneg_left a2 hNn
    _ = (N : ℝ) * (β ^ 2 * ρ) * h * W ^ 2 := by ring

private theorem key_mul {c F W h A v : ℝ} (hc : 0 ≤ c) (hF0 : 0 ≤ F) (hFA : F ≤ 4 * A ^ 2)
    (hWh : W ≤ h) (hh : 0 ≤ h) (hv3 : 1 ≤ A ^ 3 * v ^ 2) :
    c * (F * W) ≤ 4 * c * A ^ 5 * v ^ 2 * h := by
  have hA2 : A ^ 2 ≤ A ^ 5 * v ^ 2 := by
    calc A ^ 2 = A ^ 2 * 1 := (mul_one _).symm
      _ ≤ A ^ 2 * (A ^ 3 * v ^ 2) := mul_le_mul_of_nonneg_left hv3 (sq_nonneg _)
      _ = A ^ 5 * v ^ 2 := by ring
  calc c * (F * W) ≤ c * (F * h) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWh hF0) hc
    _ ≤ c * ((4 * A ^ 2) * h) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFA hh) hc
    _ ≤ c * ((4 * (A ^ 5 * v ^ 2)) * h) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA2 (by norm_num)) hh) hc
    _ = 4 * c * A ^ 5 * v ^ 2 * h := by ring

private theorem drift_bound {F W h M v A y t : ℝ} (hF0 : 0 ≤ F) (hFA : F ≤ 4 * A ^ 2)
    (hW0 : 0 ≤ W) (hM : 0 < M) (hv : 0 < v) (hh : 0 < h) (hWh : W ≤ h) (hA : 0 ≤ A)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (hv3 : 1 ≤ A ^ 3 * v ^ 2) :
    0 ≤ F * (W + 16 * A ^ 52 * y ^ 6 * t * h) / (M * v ^ 2 * h) ∧
    F * (W + 16 * A ^ 52 * y ^ 6 * t * h) / (M * v ^ 2 * h)
      ≤ (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) / M := by
  have hX0 : 0 ≤ 16 * A ^ 52 * y ^ 6 * t :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hA _)) (pow_nonneg hy _)) ht
  have hD : 0 < M * v ^ 2 * h := mul_pos (mul_pos hM (pow_pos hv 2)) hh
  have hNum : 0 ≤ F * (W + 16 * A ^ 52 * y ^ 6 * t * h) :=
    mul_nonneg hF0 (add_nonneg hW0 (mul_nonneg hX0 hh.le))
  refine ⟨div_nonneg hNum hD.le, ?_⟩
  have k1 : F * W ≤ 4 * A ^ 5 * v ^ 2 * h := by
    have := key_mul (c := 1) zero_le_one hF0 hFA hWh hh.le hv3
    linarith
  have k2 : (16 * A ^ 52 * y ^ 6 * t) * (F * h) ≤
      4 * (16 * A ^ 52 * y ^ 6 * t) * A ^ 5 * v ^ 2 * h :=
    key_mul hX0 hF0 hFA le_rfl hh.le hv3
  have hs : F * (W + 16 * A ^ 52 * y ^ 6 * t * h) ≤
      (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) * (v ^ 2 * h) := by
    calc F * (W + 16 * A ^ 52 * y ^ 6 * t * h)
        = F * W + (16 * A ^ 52 * y ^ 6 * t) * (F * h) := by ring
      _ ≤ 4 * A ^ 5 * v ^ 2 * h + 4 * (16 * A ^ 52 * y ^ 6 * t) * A ^ 5 * v ^ 2 * h :=
          add_le_add k1 k2
      _ = (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) * (v ^ 2 * h) := by ring
  rw [div_le_div_iff₀ hD hM]
  calc F * (W + 16 * A ^ 52 * y ^ 6 * t * h) * M
      = M * (F * (W + 16 * A ^ 52 * y ^ 6 * t * h)) := by ring
    _ ≤ M * ((4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) * (v ^ 2 * h)) :=
        mul_le_mul_of_nonneg_left hs hM.le
    _ = (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) * (M * v ^ 2 * h) := by ring

private theorem cs_bound {F M v h W A C L : ℝ} (hF0 : 0 ≤ F) (hFA : F ≤ 4 * A ^ 2)
    (hM : 0 < M) (hv : 0 < v) (hh : 0 < h) (hW : 0 < W) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hL0 : 0 ≤ L) (hLA : L ≤ A) (hMhW : 1 ≤ M * h * W ^ 2) (hv4 : 1 ≤ A ^ 4 * v ^ 3) :
    F / (M * v ^ 2 * h * W ^ 2) * (C * L / (M * v)) ≤ 4 * C * A ^ 7 / M := by
  have hA0 : 0 < A := by linarith
  have hMhWpos : 0 < M * h * W ^ 2 := lt_of_lt_of_le one_pos hMhW
  have hid : F / (M * v ^ 2 * h * W ^ 2) * (C * L / (M * v)) =
      (F * C * L / M) * (1 / v ^ 3) * (1 / (M * h * W ^ 2)) := by
    field_simp
  have hY0 : 0 ≤ 1 / (M * h * W ^ 2) := one_div_nonneg.2 hMhWpos.le
  have hY1 : 1 / (M * h * W ^ 2) ≤ 1 := (div_le_one hMhWpos).2 hMhW
  have hFCL : F * C * L ≤ 4 * C * A ^ 3 := by
    calc F * C * L ≤ (4 * A ^ 2) * C * A :=
          mul_le_mul (mul_le_mul_of_nonneg_right hFA hC) hLA hL0
            (mul_nonneg (by positivity) hC)
      _ = 4 * C * A ^ 3 := by ring
  have hX0 : 0 ≤ (F * C * L / M) * (1 / v ^ 3) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hF0 hC) hL0) hM.le)
      (one_div_nonneg.2 (pow_pos hv 3).le)
  have hX1 : (F * C * L / M) * (1 / v ^ 3) ≤ 4 * C * A ^ 7 / M := by
    have hq : F * C * L / M ≤ 4 * C * A ^ 3 / M := div_le_div_of_nonneg_right hFCL hM.le
    have hr : 1 / v ^ 3 ≤ A ^ 4 := by
      rw [div_le_iff₀ (pow_pos hv 3)]
      linarith
    have hnn : 0 ≤ 4 * C * A ^ 3 / M :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (pow_nonneg hA0.le 3)) hM.le
    calc (F * C * L / M) * (1 / v ^ 3) ≤ (4 * C * A ^ 3 / M) * A ^ 4 :=
          mul_le_mul hq hr (one_div_nonneg.2 (pow_pos hv 3).le) hnn
      _ = 4 * C * A ^ 7 / M := by ring
  rw [hid]
  calc (F * C * L / M) * (1 / v ^ 3) * (1 / (M * h * W ^ 2))
      ≤ (F * C * L / M) * (1 / v ^ 3) := mul_le_of_le_one_right hX0 hY1
    _ ≤ 4 * C * A ^ 7 / M := hX1

private theorem final_ineq {x A M C t y : ℝ} {j k c : ℕ} (hx : 2 ≤ x) (hA : 1 ≤ A) (hM : 0 < M)
    (hC : 0 ≤ C) (hy : 1 ≤ y) (ht : 0 ≤ t) (htx : t ≤ x) (hc : 4 + 4 * C ≤ (c : ℝ)) :
    x ^ j * (x ^ k * A ^ 14 / M + (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) / M + 4 * C * A ^ 7 / M)
      ≤ x ^ (j + k + c + 9) * y ^ 200 * A ^ 100 / M := by
  have hA0 : 0 < A := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hA100 : 0 ≤ A ^ 100 := pow_nonneg hA0.le 100
  have hyy : 1 ≤ y ^ 200 := one_le_pow₀ hy
  have hy6 : y ^ 6 ≤ y ^ 200 := pow_le_pow_right₀ hy (by norm_num)
  have hxk0 : 0 ≤ x ^ k := pow_nonneg hx0.le k
  have hy6t : 0 ≤ y ^ 6 * t := mul_nonneg (pow_nonneg hy0 6) ht
  have hnum : x ^ k * A ^ 14 + (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) + 4 * C * A ^ 7
      ≤ A ^ 100 * (x ^ k + 4 + 4 * C + 64 * y ^ 6 * t) := by
    have h14 : A ^ 14 ≤ A ^ 100 := pow_le_pow_right₀ hA (by norm_num)
    have h5 : A ^ 5 ≤ A ^ 100 := pow_le_pow_right₀ hA (by norm_num)
    have h57 : A ^ 57 ≤ A ^ 100 := pow_le_pow_right₀ hA (by norm_num)
    have h7 : A ^ 7 ≤ A ^ 100 := pow_le_pow_right₀ hA (by norm_num)
    have e1 : x ^ k * A ^ 14 ≤ x ^ k * A ^ 100 := mul_le_mul_of_nonneg_left h14 hxk0
    have e2 : 4 * A ^ 5 ≤ 4 * A ^ 100 := mul_le_mul_of_nonneg_left h5 (by norm_num)
    have e3 : 64 * A ^ 57 * y ^ 6 * t ≤ 64 * A ^ 100 * y ^ 6 * t := by
      calc 64 * A ^ 57 * y ^ 6 * t = (64 * (y ^ 6 * t)) * A ^ 57 := by ring
        _ ≤ (64 * (y ^ 6 * t)) * A ^ 100 :=
            mul_le_mul_of_nonneg_left h57 (mul_nonneg (by norm_num) hy6t)
        _ = 64 * A ^ 100 * y ^ 6 * t := by ring
    have e4 : 4 * C * A ^ 7 ≤ 4 * C * A ^ 100 :=
      mul_le_mul_of_nonneg_left h7 (by linarith)
    nlinarith [e1, e2, e3, e4]
  have hxk : x ^ k ≤ x ^ (k + c + 7) := pow_le_pow_right₀ (by linarith) (by omega)
  have hxc' : x ^ c ≤ x ^ (k + c + 7) := pow_le_pow_right₀ (by linarith) (by omega)
  have hx7 : x ^ 7 ≤ x ^ (k + c + 7) := pow_le_pow_right₀ (by linarith) (by omega)
  have hcx : (c : ℝ) ≤ x ^ c := by
    have h1 : (c : ℝ) < (2 : ℝ) ^ c := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ c ≤ x ^ c := pow_le_pow_left₀ (by norm_num) hx c
    linarith
  have hx6 : (64 : ℝ) ≤ x ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 6
    norm_num at this
    linarith
  have h64x : 64 * x ≤ x ^ 7 := by
    calc 64 * x ≤ x ^ 6 * x := mul_le_mul_of_nonneg_right hx6 hx0.le
      _ = x ^ 7 := by ring
  have hZ1 : x ^ (k + c + 7) ≤ x ^ (k + c + 7) * y ^ 200 :=
    le_mul_of_one_le_right (pow_nonneg hx0.le _) hyy
  have hyt : y ^ 6 * t ≤ y ^ 200 * x := by
    calc y ^ 6 * t ≤ y ^ 6 * x := mul_le_mul_of_nonneg_left htx (pow_nonneg hy0 6)
      _ ≤ y ^ 200 * x := mul_le_mul_of_nonneg_right hy6 hx0.le
  have h64y : 64 * y ^ 6 * t ≤ x ^ (k + c + 7) * y ^ 200 := by
    calc 64 * y ^ 6 * t = 64 * (y ^ 6 * t) := by ring
      _ ≤ 64 * (y ^ 200 * x) := mul_le_mul_of_nonneg_left hyt (by norm_num)
      _ = (64 * x) * y ^ 200 := by ring
      _ ≤ x ^ 7 * y ^ 200 := mul_le_mul_of_nonneg_right h64x (pow_nonneg hy0 200)
      _ ≤ x ^ (k + c + 7) * y ^ 200 := mul_le_mul_of_nonneg_right hx7 (pow_nonneg hy0 200)
  have hS : x ^ k + 4 + 4 * C + 64 * y ^ 6 * t ≤ 3 * (x ^ (k + c + 7) * y ^ 200) := by
    linarith
  have hx2 : (3 : ℝ) ≤ x ^ 2 := by nlinarith
  have hW0' : 0 ≤ x ^ j * (x ^ (k + c + 7) * y ^ 200) :=
    mul_nonneg (pow_nonneg hx0.le _) (mul_nonneg (pow_nonneg hx0.le _) (pow_nonneg hy0 200))
  have hL : x ^ j * (x ^ k * A ^ 14 / M + (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) / M
      + 4 * C * A ^ 7 / M)
      = x ^ j * (x ^ k * A ^ 14 + (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) + 4 * C * A ^ 7) / M := by
    ring
  rw [hL]
  apply div_le_div_of_nonneg_right _ hM.le
  calc x ^ j * (x ^ k * A ^ 14 + (4 * A ^ 5 + 64 * A ^ 57 * y ^ 6 * t) + 4 * C * A ^ 7)
      ≤ x ^ j * (A ^ 100 * (x ^ k + 4 + 4 * C + 64 * y ^ 6 * t)) :=
        mul_le_mul_of_nonneg_left hnum (pow_nonneg hx0.le j)
    _ = A ^ 100 * (x ^ j * (x ^ k + 4 + 4 * C + 64 * y ^ 6 * t)) := by ring
    _ ≤ A ^ 100 * (x ^ j * (3 * (x ^ (k + c + 7) * y ^ 200))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (pow_nonneg hx0.le j)) hA100
    _ = A ^ 100 * (3 * (x ^ j * (x ^ (k + c + 7) * y ^ 200))) := by ring
    _ ≤ A ^ 100 * (x ^ 2 * (x ^ j * (x ^ (k + c + 7) * y ^ 200))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx2 hW0') hA100
    _ = x ^ (j + k + c + 9) * y ^ 200 * A ^ 100 := by ring

private theorem span_eq {f : Fixed} (b : Band f) {Z : Type} [MeasurableSpace Z] {a : ℕ}
    (s : Shift b Z a) :
    s.spanMax = 16 * b.A ^ 52 * ((s.j : ℝ) + 1) ^ 6 * 2 ^ s.m * s.h := by
  show SKSharp.UpperFlank.upperTotalSpan b.r b.A s.j s.m
    = 16 * b.A ^ 52 * ((s.j : ℝ) + 1) ^ 6 * 2 ^ s.m * SKSharp.UpperFlank.upperShift b.r b.A s.m
  unfold SKSharp.UpperFlank.upperTotalSpan SKSharp.UpperFlank.upperGrowth
    SKSharp.UpperFlank.upperRankShift
  ring

private theorem band_N {f : Fixed} (b : Band f) : b.D.N = b.n := b.node.1

private theorem band_β {f : Fixed} (b : Band f) : b.D.β = f.β := b.node.2.1

private theorem band_ρ {f : Fixed} (b : Band f) : b.D.ρ = b.ρ := b.node.2.2.1

private theorem band_hardStart_pos {f : Fixed} (b : Band f) :
    0 < SKUpper.hardStart b.D.N := by
  have hN : 0 < b.D.N := b.D.positiveSize
  unfold SKUpper.hardStart SKUpper.endpointWidth
  exact pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _) 2

private theorem band_A_one {f : Fixed} (b : Band f) : 1 ≤ b.A := by
  have hpos := band_hardStart_pos b
  show 1 ≤ b.D.ρ / SKUpper.hardStart b.D.N
  rw [le_div_iff₀ hpos, one_mul, band_ρ b, band_N b]
  exact b.hρ

private theorem band_r_pos {f : Fixed} (b : Band f) : 0 < b.r :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr b.D.positiveSize) _

private theorem band_M_eq {f : Fixed} (b : Band f) :
    b.M = (b.D.N : ℝ) * (b.D.β ^ 2 * b.D.ρ) := rfl

private theorem band_MhW {f : Fixed} (b : Band f) {Z : Type} [MeasurableSpace Z] {a : ℕ}
    (s : Shift b Z a) : 1 ≤ b.M * s.h * b.W ^ 2 := by
  have hN : 0 < b.D.N := b.D.positiveSize
  have hA1 := band_A_one b
  have hr0 : 0 < b.r := band_r_pos b
  have hβ : 1 ≤ b.D.β ^ 2 := by
    rw [band_β b]
    nlinarith [f.β₁]
  have hρ : ((b.D.N : ℝ) ^ (-(1/5:ℝ))) ^ 2 ≤ b.D.ρ := by
    rw [band_ρ b, band_N b]
    exact b.hρ
  have hρ0 : 0 ≤ b.D.ρ := le_trans (sq_nonneg _) hρ
  have hh : (b.D.N : ℝ) ^ (-(1/5:ℝ)) ≤ s.h := (upperShift_bounds hr0 hA1 s.m).2
  have hW : (b.D.N : ℝ) ^ (-(1/5:ℝ)) ≤ b.W :=
    le_mul_of_one_le_right hr0.le (Real.one_le_rpow hA1 (by norm_num))
  rw [band_M_eq b]
  exact MhW_ge_one hN hβ hρ hρ0 hh hW hr0.le

private theorem thermal_transfer {Z L : Type} [MeasurableSpace Z] [MeasurableSpace L]
    (χ : Measure Z) (o : Z → L) (Ψ : L → ℝ) (c0 : ℝ) (ho : Measurable o)
    (hT : Integrable Ψ (χ.map o) ∧ SKSharp.UpperFlank.listAbs (χ.map o) Ψ ≤ c0) :
    Integrable (fun z => Ψ (o z)) χ ∧ ∫ z, Ψ (o z) ∂χ ≤ c0 := by
  obtain ⟨hi, hl⟩ := hT
  have hi' : Integrable (fun z => Ψ (o z)) χ :=
    (integrable_map_measure hi.aestronglyMeasurable ho.aemeasurable).1 hi
  refine ⟨hi', ?_⟩
  have hab : Integrable (fun q => |Ψ q|) (χ.map o) := hi.abs
  have hlist : ∫ z, |Ψ (o z)| ∂χ = SKSharp.UpperFlank.listAbs (χ.map o) Ψ := by
    unfold SKSharp.UpperFlank.listAbs
    rw [integral_map ho.aemeasurable hab.aestronglyMeasurable]
  calc ∫ z, Ψ (o z) ∂χ ≤ ∫ z, |Ψ (o z)| ∂χ :=
        integral_mono hi' hi'.abs (fun z => le_abs_self _)
    _ = SKSharp.UpperFlank.listAbs (χ.map o) Ψ := hlist
    _ ≤ c0 := hl

private theorem abs_integral_le {Z : Type} [MeasurableSpace Z] (χ : Measure Z) [IsFiniteMeasure χ]
    (E g Φ : Z → ℝ) (P dB cs G0 Φ0 : ℝ)
    (hP : 0 ≤ P) (hdB : 0 ≤ dB) (hcs : 0 ≤ cs) (hmass : χ.real univ ≤ 1)
    (hg : Integrable g χ) (hΦ : Integrable Φ χ) (hEm : AEStronglyMeasurable E χ)
    (hgC : ∫ z, g z ∂χ ≤ G0) (hΦC : ∫ z, Φ z ∂χ ≤ Φ0)
    (hbd : ∀ᵐ z ∂χ, |E z| ≤ P * (g z + dB + cs * Φ z)) :
    Integrable E χ ∧ ∫ z, |E z| ∂χ ≤ P * (G0 + dB + cs * Φ0) := by
  have hGi : Integrable (fun z => P * (g z + dB + cs * Φ z)) χ :=
    ((hg.add (integrable_const dB)).add (hΦ.const_mul cs)).const_mul P
  have hEi : Integrable E χ := by
    refine Integrable.mono' hGi hEm ?_
    filter_upwards [hbd] with z hz
    rw [Real.norm_eq_abs]
    exact hz
  refine ⟨hEi, ?_⟩
  have h1 : ∫ z, |E z| ∂χ ≤ ∫ z, P * (g z + dB + cs * Φ z) ∂χ :=
    integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) hGi hbd
  have h2 : ∫ z, P * (g z + dB + cs * Φ z) ∂χ
      = P * ((∫ z, g z ∂χ) + dB * χ.real univ + cs * ∫ z, Φ z ∂χ) := by
    have i1 : Integrable (fun z => g z + dB) χ := hg.add (integrable_const dB)
    have i2 : Integrable (fun z => cs * Φ z) χ := hΦ.const_mul cs
    have i3 : Integrable (fun z => g z) χ := hg
    rw [integral_const_mul, integral_add i1 i2, integral_add i3 (integrable_const dB),
      integral_const, integral_const_mul]
    simp only [smul_eq_mul]
    ring
  have a1 : dB * χ.real univ ≤ dB := mul_le_of_le_one_right hdB hmass
  have a2 : cs * ∫ z, Φ z ∂χ ≤ cs * Φ0 := mul_le_mul_of_nonneg_left hΦC hcs
  have a3 : (∫ z, g z ∂χ) + dB * χ.real univ + cs * ∫ z, Φ z ∂χ ≤ G0 + dB + cs * Φ0 := by
    linarith
  calc ∫ z, |E z| ∂χ ≤ ∫ z, P * (g z + dB + cs * Φ z) ∂χ := h1
    _ = P * ((∫ z, g z ∂χ) + dB * χ.real univ + cs * ∫ z, Φ z ∂χ) := h2
    _ ≤ P * (G0 + dB + cs * Φ0) := mul_le_mul_of_nonneg_left a3 hP

private theorem span_monotone {f : Fixed} {b : Band f} {Z : Type} [MeasurableSpace Z] {a : ℕ}
    (s : Shift b Z a) (hF : 0 < b.F) (hh : 0 < s.h) :
    ∀ᵐ z ∂s.χ, Monotone (s.τ z) ∧ ∀ i, s.τ z i ≤ s.p z := by
  have hsp : ∀ᵐ z ∂s.χ, Monotone (s.τ z) ∧ ∀ i,
      s.h ≤ b.F * ((s.p z : ℝ) - (s.τ z i : ℝ)) ∧
        (s.p' z : ℝ) - (s.τ z i : ℝ) ≤ SKSharp.UpperFlank.upperTotalSpan b.r b.A s.j s.m := s.span
  filter_upwards [hsp] with z hz
  refine ⟨hz.1, fun i => ?_⟩
  have hd : 0 < (s.p z : ℝ) - (s.τ z i : ℝ) := by
    by_contra hneg
    have hneg' := not_lt.mp hneg
    nlinarith [(hz.2 i).1, hneg']
  have hlt : (s.τ z i : ℝ) ≤ (s.p z : ℝ) := by linarith
  exact Subtype.coe_le_coe.mp hlt

private theorem unscaled_core {f : Fixed} (C : ℝ) (k j c : ℕ) (hC : 1 ≤ C)
    (hc : 4 + 4 * C ≤ (c : ℝ))
    (b : Band f) (Z : Type) [MeasurableSpace Z] (a : ℕ) (s : Shift b Z a)
    (hB : SKSharp.Twig.Borel b) (hT : Therm b C) (hR : Ready s) (hE : EnergyCost s k)
    (hP : Physical s j) :
    Unscaled s (j + k + c + 9) := by
  unfold SKSharp.Twig.Borel at hB
  unfold Therm at hT
  unfold Ready at hR
  obtain ⟨hmass, hmp, hmp', -, -, hτ, hae⟩ := hR
  have hlt : ∀ᵐ z ∂s.χ, s.p z < s.p' z := hae.mono fun z hz => hz.2.1
  obtain ⟨g, hgi, hgC, hgle⟩ := hE
  have := s.finiteχ
  have hPb : ∀ᵐ z ∂s.χ, |s.E z| ≤ rate j s.m *
      (allEnergy s z + driftBase s + restBase s z) := hP

  have hA1 : 1 ≤ b.A := band_A_one b
  have hA0 : 0 < b.A := by linarith
  have hv1 : b.v ≤ 1 := b.cap
  have hvfl : b.A ^ (-(501/500:ℝ)) ≤ b.v := b.floor
  have hv0 : 0 < b.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) hvfl
  have hr0 : 0 < b.r := band_r_pos b
  have hh0 : 0 < s.h := lt_of_lt_of_le hr0 (upperShift_bounds hr0 hA1 s.m).2
  have hWh : b.W ≤ s.h := (upperShift_bounds hr0 hA1 s.m).1
  have hW0 : 0 < b.W := mul_pos hr0 (Real.rpow_pos_of_pos hA0 _)
  have hM0 : 0 < b.M := by
    rw [band_M_eq b]
    have hβ : 0 < b.D.β := by
      rw [band_β b]
      linarith [f.β₁]
    have hρ : 0 < b.D.ρ := by
      have := band_hardStart_pos b
      rw [band_N b] at this
      rw [band_ρ b]
      exact lt_of_lt_of_le this b.hρ
    exact mul_pos (by exact_mod_cast b.D.positiveSize) (mul_pos (pow_pos hβ 2) hρ)
  have hFpos : 0 < b.F := (fine_bounds hA1 hv0 hv1).1
  have hF0 : 0 ≤ b.F := hFpos.le
  have hFA : b.F ≤ 4 * b.A ^ 2 := (fine_bounds hA1 hv0 hv1).2
  have hLA : b.L ≤ b.A := by
    show 1 + Real.log b.A ≤ b.A
    linarith [Real.log_le_sub_one_of_pos hA0]
  have hL0 : 0 ≤ b.L := by
    show 0 ≤ 1 + Real.log b.A
    linarith [Real.log_nonneg hA1]
  have hv3 : 1 ≤ b.A ^ 3 * b.v ^ 2 := one_le_cube_sq hA1 hvfl
  have hv4 : 1 ≤ b.A ^ 4 * b.v ^ 3 := one_le_four_quartic hA1 hvfl
  have hMhW : 1 ≤ b.M * s.h * b.W ^ 2 := band_MhW b s
  have hC0 : 0 ≤ C := by linarith
  have hP0 : 0 ≤ rate j s.m := by
    unfold rate
    positivity

  have hτm : ∀ i, Measurable (fun z => s.τ z i) := fun i => (hτ i).1
  have hmono := span_monotone s hFpos hh0
  have hmono' : ∀ᵐ z ∂s.χ, Monotone (s.τ z) ∧ ∀ i, s.τ z i ≤ s.p' z ∧ s.τ z i ≤ s.p z := by
    filter_upwards [hmono, hlt] with z hz hzl
    exact ⟨hz.1, fun i => ⟨(hz.2 i).trans hzl.le, hz.2 i⟩⟩
  have hAE1 : AEStronglyMeasurable (fun z => s.V z (s.p' z) (s.p' z)) s.χ :=
    hB Z s.l s.e s.τ s.G s.p' s.p' hτm s.mG hmp' hmp' s.χ
      (hmono'.mono fun z hz => ⟨hz.1, fun i => ⟨(hz.2 i).1, (hz.2 i).1⟩⟩)
  have hAE2 : AEStronglyMeasurable (fun z => s.V z (s.p' z) (s.p z)) s.χ :=
    hB Z s.l s.e s.τ s.G s.p' s.p hτm s.mG hmp' hmp s.χ hmono'
  have aesmE : AEStronglyMeasurable s.E s.χ := hAE1.sub hAE2

  have hom : Measurable s.o := (hτ s.e.slot).1
  have hηo : s.χ.map s.o ≤ b.η := (hτ s.e.slot).2
  obtain ⟨hΦi, hΦC⟩ := thermal_transfer s.χ s.o (SKUpper.physicalThermalSquare b.D)
    (C * b.L / (b.M * b.v)) hom (hT (s.χ.map s.o) hηo)

  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = b.F / (b.M * b.v ^ 2 * s.h * b.W ^ 2) := ⟨_, rfl⟩
  have hcs0 : 0 ≤ cs := by
    rw [hcs]
    exact div_nonneg hF0 (mul_nonneg (mul_nonneg (mul_nonneg hM0.le (sq_nonneg _)) hh0.le)
      (sq_nonneg _))
  have hrest : ∀ z, SKSharp.Twig.restBase s z
      = cs * SKUpper.physicalThermalSquare b.D (s.o z) := by
    intro z
    rw [hcs]
    unfold SKSharp.Twig.restBase
    ring
  have hdB_eq : SKSharp.Twig.driftBase s = b.F * (b.W + 16 * b.A ^ 52 * ((s.j : ℝ) + 1) ^ 6
      * 2 ^ s.m * s.h) / (b.M * b.v ^ 2 * s.h) := by
    unfold SKSharp.Twig.driftBase
    rw [span_eq b s]
  obtain ⟨hdB0, hdB1⟩ := drift_bound (W := b.W) (h := s.h) (M := b.M) (v := b.v) (A := b.A)
    (y := (s.j : ℝ) + 1) (t := 2 ^ s.m) hF0 hFA hW0.le hM0 hv0 hh0 hWh hA0.le
    (by positivity) (by positivity) hv3
  have hdB0' : 0 ≤ SKSharp.Twig.driftBase s := by rw [hdB_eq]; exact hdB0
  have hdB1' : SKSharp.Twig.driftBase s ≤
      (4 * b.A ^ 5 + 64 * b.A ^ 57 * ((s.j : ℝ) + 1) ^ 6 * 2 ^ s.m) / b.M := by
    rw [hdB_eq]; exact hdB1
  have hCS : cs * (C * b.L / (b.M * b.v)) ≤ 4 * C * b.A ^ 7 / b.M := by
    rw [hcs]
    exact cs_bound hF0 hFA hM0 hv0 hh0 hW0 hA1 hC0 hL0 hLA hMhW hv4

  have hbd : ∀ᵐ z ∂s.χ, |s.E z| ≤ rate j s.m *
      (g z + SKSharp.Twig.driftBase s + cs * SKUpper.physicalThermalSquare b.D (s.o z)) := by
    filter_upwards [hPb, hgle] with z h1 h2
    have hr := hrest z
    have hle : allEnergy s z + driftBase s + restBase s z
        ≤ g z + driftBase s + cs * SKUpper.physicalThermalSquare b.D (s.o z) := by
      linarith [h2.2]
    exact h1.trans (mul_le_mul_of_nonneg_left hle hP0)
  obtain ⟨hEi, hEb⟩ := abs_integral_le s.χ s.E g
    (fun z => SKUpper.physicalThermalSquare b.D (s.o z))
    (rate j s.m) (driftBase s) cs (rate k s.m * b.A ^ 14 / b.M) (C * b.L / (b.M * b.v))
    hP0 hdB0' hcs0 hmass hgi hΦi aesmE hgC hΦC hbd
  have hmid : rate j s.m * (rate k s.m * b.A ^ 14 / b.M + driftBase s
      + cs * (C * b.L / (b.M * b.v))) ≤ rate j s.m * (rate k s.m * b.A ^ 14 / b.M
        + (4 * b.A ^ 5 + 64 * b.A ^ 57 * ((s.j : ℝ) + 1) ^ 6 * 2 ^ s.m) / b.M
        + 4 * C * b.A ^ 7 / b.M) :=
    mul_le_mul_of_nonneg_left (by linarith [hdB1', hCS]) hP0
  have hfin := final_ineq (x := (2 : ℝ) ^ ((s.m + 1) ^ 2)) (j := j) (k := k) (c := c)
    (A := b.A) (M := b.M) (C := C) (t := (2 : ℝ) ^ s.m) (y := (s.j : ℝ) + 1)
    (two_le_x s.m) hA1 hM0 hC0 (by have : (0:ℝ) ≤ s.j := Nat.cast_nonneg _; linarith)
    (by positivity) (two_pow_le_x s.m) hc
  have hK : SKSharp.Twig.Shift.K s (j + k + c + 9) * b.A ^ 100 / b.M
      = ((2 : ℝ) ^ ((s.m + 1) ^ 2)) ^ (j + k + c + 9) * ((s.j : ℝ) + 1) ^ 200 * b.A ^ 100 / b.M := by
    unfold SKSharp.Twig.Shift.K SKSharp.UpperFlank.shortPolynomial
    rw [rate_eq_pow]
  simp only [rate_eq_pow] at hmid
  have hfinal := hmid.trans hfin
  unfold Unscaled
  refine ⟨hEi, ?_⟩
  unfold SKSharp.UpperFlank.listAbs
  rw [hK]
  refine hEb.trans ?_
  simp only [rate_eq_pow]
  exact hfinal

public theorem TwigUnscaled : SKSharp.Twig.UnscaledStatement := by
  unfold SKSharp.Twig.UnscaledStatement
  intro f C k j hC
  obtain ⟨c, hc⟩ := exists_nat_ge (4 + 4 * C)
  refine ⟨j + k + c + 9, ?_⟩
  intro b Z _ a s hB hT hR hE hP
  exact unscaled_core C k j c hC hc b Z a s hB hT hR hE hP

end

end SKSharp.Short.Proofs
