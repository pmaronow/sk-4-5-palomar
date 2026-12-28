module
public import SX.Short.Statements.Weights

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter

private lemma sc_dens_le (A v : ℝ) (hA : 0 ≤ A) (hv1 : v ≤ 1) :
    A ^ (1/50:ℝ) * Real.sqrt (A * v) ≤ A ^ (13/25:ℝ) := by
  have h1 : Real.sqrt (A * v) ≤ Real.sqrt A := Real.sqrt_le_sqrt (by nlinarith)
  have h2 : Real.sqrt A = A ^ (1/2:ℝ) := Real.sqrt_eq_rpow A
  have h3 : A ^ (1/50:ℝ) * A ^ (1/2:ℝ) = A ^ (13/25:ℝ) := by
    rw [← Real.rpow_add' hA (by norm_num)]; norm_num
  calc A ^ (1/50:ℝ) * Real.sqrt (A * v) ≤ A ^ (1/50:ℝ) * Real.sqrt A :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hA _)
    _ = A ^ (13/25:ℝ) := by rw [h2, h3]

private lemma sc_log_bound (A : ℝ) (hA : (4680:ℝ) ^ 100 ≤ A) :
    360 * (1 + Real.log A) ≤ A ^ (9/50:ℝ) := by
  have h4680 : (1:ℝ) ≤ (4680:ℝ) ^ 100 := one_le_pow₀ (by norm_num)
  have hA1 : (1:ℝ) ≤ A := le_trans h4680 hA
  have hA0 : 0 < A := by linarith
  have hlog : Real.log A ≤ A ^ (9/100:ℝ) / (9/100) :=
    Real.log_le_rpow_div hA0.le (by norm_num)
  have ht1 : (1:ℝ) ≤ A ^ (9/100:ℝ) := Real.one_le_rpow hA1 (by norm_num)
  have ht : (4680:ℝ) ≤ A ^ (9/100:ℝ) := by
    have h1 : ((4680:ℝ) ^ 100) ^ (9/100:ℝ) ≤ A ^ (9/100:ℝ) :=
      Real.rpow_le_rpow (by positivity) hA (by norm_num)
    have h2 : ((4680:ℝ) ^ 100) ^ (9/100:ℝ) = (4680:ℝ) ^ 9 := by
      rw [← Real.rpow_natCast ((4680:ℝ)) 100, ← Real.rpow_mul (by norm_num),
        show ((100:ℕ):ℝ) * (9/100) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    have h3 : (4680:ℝ) ≤ (4680:ℝ) ^ 9 := le_self_pow₀ (by norm_num) (by norm_num)
    linarith
  have hlog' : Real.log A ≤ 12 * A ^ (9/100:ℝ) := by
    have e : A ^ (9/100:ℝ) / (9/100) = (100/9) * A ^ (9/100:ℝ) := by ring
    linarith
  have hsq : A ^ (9/50:ℝ) = A ^ (9/100:ℝ) * A ^ (9/100:ℝ) := by
    rw [← Real.rpow_add hA0]; norm_num
  rw [hsq]
  nlinarith [mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hA0.le (9/100:ℝ))]

private lemma sc_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ]; omega

private lemma sc_depth (len j A : ℝ) (hlen : 0 ≤ len) (hj : 0 ≤ j) (hA : 1 ≤ A) :
    5 + len + 102 * Real.log A + 12 * Real.log (j + 1) ≤
      120 * ((len + 1) * (j + 1) * (1 + Real.log A)) := by
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlj : Real.log (j + 1) ≤ j := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < j + 1 by linarith)
    linarith
  have hq1 : 1 ≤ (j + 1) * (1 + Real.log A) := by nlinarith
  have hp : 1 ≤ (len + 1) * (j + 1) * (1 + Real.log A) := by
    have e : (len + 1) * (j + 1) * (1 + Real.log A) = (len + 1) * ((j + 1) * (1 + Real.log A)) := by
      ring
    rw [e]; nlinarith
  have hX1 : len + 1 ≤ (len + 1) * (j + 1) * (1 + Real.log A) := by
    have e : (len + 1) * (j + 1) * (1 + Real.log A) = (len + 1) * ((j + 1) * (1 + Real.log A)) := by
      ring
    rw [e]; nlinarith
  have hX2 : j + 1 ≤ (len + 1) * (j + 1) * (1 + Real.log A) := by
    have e : (len + 1) * (j + 1) * (1 + Real.log A) = (j + 1) * ((len + 1) * (1 + Real.log A)) := by
      ring
    have hq2 : 1 ≤ (len + 1) * (1 + Real.log A) := by nlinarith
    rw [e]; nlinarith
  have hX3 : 1 + Real.log A ≤ (len + 1) * (j + 1) * (1 + Real.log A) := by
    have e : (len + 1) * (j + 1) * (1 + Real.log A) = (1 + Real.log A) * ((len + 1) * (j + 1)) := by
      ring
    have hq3 : 1 ≤ (len + 1) * (j + 1) := by nlinarith
    rw [e]; nlinarith
  linarith

private lemma sc_pa2 (a k len : ℕ) (hk : 2 * a + 1 ≤ k) :
    ((2:ℝ) ^ (a * (len + 1) ^ 2)) ^ 2 * ((len:ℝ) + 1) ≤ (2:ℝ) ^ (k * (len + 1) ^ 2) := by
  have hm : len + 1 ≤ 2 ^ ((len + 1) ^ 2) :=
    calc len + 1 ≤ (len + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      _ ≤ 2 ^ ((len + 1) ^ 2) := (sc_lt_two_pow _).le
  have hcast : ((len:ℝ) + 1) ≤ (2:ℝ) ^ ((len + 1) ^ 2) := by exact_mod_cast hm
  have hexp : 2 * (a * (len + 1) ^ 2) + (len + 1) ^ 2 ≤ k * (len + 1) ^ 2 := by
    have h := Nat.mul_le_mul_right ((len + 1) ^ 2) hk
    nlinarith [h]
  calc ((2:ℝ) ^ (a * (len + 1) ^ 2)) ^ 2 * ((len:ℝ) + 1)
      ≤ ((2:ℝ) ^ (a * (len + 1) ^ 2)) ^ 2 * (2:ℝ) ^ ((len + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hcast (by positivity)
    _ = (2:ℝ) ^ (2 * (a * (len + 1) ^ 2) + (len + 1) ^ 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ (2:ℝ) ^ (k * (len + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) hexp

private lemma sc_key (a k len j : ℕ) (A : ℝ) (hA : (4680:ℝ) ^ 100 ≤ A) (hk : 2 * a + 1 ≤ k) :
    3 * ((2:ℝ) ^ (a * (len + 1) ^ 2)) ^ 2 *
        (5 + (len:ℝ) + 102 * Real.log A + 12 * Real.log ((j:ℝ) + 1)) ≤
      (2:ℝ) ^ (k * (len + 1) ^ 2) * (((j:ℝ) + 1) ^ 200) * A ^ (9/50:ℝ) := by
  have h4680 : (1:ℝ) ≤ (4680:ℝ) ^ 100 := one_le_pow₀ (by norm_num)
  have hA1 : (1:ℝ) ≤ A := le_trans h4680 hA
  have hD := sc_depth (len:ℝ) (j:ℝ) A (by positivity) (by positivity) hA1
  have hL := sc_log_bound A hA
  have hPa := sc_pa2 a k len hk
  have hj1 : (1:ℝ) ≤ (j:ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hjp : ((j:ℝ) + 1) ≤ ((j:ℝ) + 1) ^ 200 := le_self_pow₀ hj1 (by norm_num)
  have hPk0 : (0:ℝ) ≤ (2:ℝ) ^ (k * (len + 1) ^ 2) := by positivity
  have hAp : (0:ℝ) ≤ A ^ (9/50:ℝ) := Real.rpow_nonneg (by linarith) _
  have hPJ : ((2:ℝ) ^ (a * (len + 1) ^ 2)) ^ 2 * (((len:ℝ) + 1) * ((j:ℝ) + 1)) ≤
      (2:ℝ) ^ (k * (len + 1) ^ 2) * (((j:ℝ) + 1) ^ 200) := by
    calc ((2:ℝ) ^ (a * (len + 1) ^ 2)) ^ 2 * (((len:ℝ) + 1) * ((j:ℝ) + 1))
        = (((2:ℝ) ^ (a * (len + 1) ^ 2)) ^ 2 * ((len:ℝ) + 1)) * ((j:ℝ) + 1) := by ring
      _ ≤ (2:ℝ) ^ (k * (len + 1) ^ 2) * ((j:ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hPa (by linarith)
      _ ≤ (2:ℝ) ^ (k * (len + 1) ^ 2) * (((j:ℝ) + 1) ^ 200) :=
          mul_le_mul_of_nonneg_left hjp hPk0
  calc 3 * ((2:ℝ) ^ (a * (len + 1) ^ 2)) ^ 2 *
        (5 + (len:ℝ) + 102 * Real.log A + 12 * Real.log ((j:ℝ) + 1))
      ≤ 3 * ((2:ℝ) ^ (a * (len + 1) ^ 2)) ^ 2 *
          (120 * (((len:ℝ) + 1) * ((j:ℝ) + 1) * (1 + Real.log A))) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ = (((2:ℝ) ^ (a * (len + 1) ^ 2)) ^ 2 * (((len:ℝ) + 1) * ((j:ℝ) + 1))) *
          (360 * (1 + Real.log A)) := by ring
    _ ≤ (((2:ℝ) ^ (a * (len + 1) ^ 2)) ^ 2 * (((len:ℝ) + 1) * ((j:ℝ) + 1))) * A ^ (9/50:ℝ) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ ≤ ((2:ℝ) ^ (k * (len + 1) ^ 2) * (((j:ℝ) + 1) ^ 200)) * A ^ (9/50:ℝ) :=
        mul_le_mul_of_nonneg_right hPJ hAp
    _ = (2:ℝ) ^ (k * (len + 1) ^ 2) * (((j:ℝ) + 1) ^ 200) * A ^ (9/50:ℝ) := by ring

private lemma sc_cube (A r v : ℝ) (hA : 0 < A) (hv : 0 < v) :
    v * (r * (A * v) ^ (-(1/3:ℝ))) ^ 3 = r ^ 3 / A := by
  have h1 : ((A * v) ^ (-(1/3:ℝ))) ^ 3 = (A * v)⁻¹ := by
    rw [← Real.rpow_natCast ((A * v) ^ (-(1/3:ℝ))) 3, ← Real.rpow_mul (mul_pos hA hv).le,
      ← Real.rpow_neg_one]
    norm_num
  rw [mul_pow, h1]
  have hA' : A ≠ 0 := hA.ne'
  have hv' : v ≠ 0 := hv.ne'
  field_simp

private lemma sc_S3 (A r : ℝ) (hA : 0 < A) : (r * A ^ (-(1/3:ℝ))) ^ 3 = r ^ 3 / A := by
  have h1 : (A ^ (-(1/3:ℝ))) ^ 3 = A⁻¹ := by
    rw [← Real.rpow_natCast (A ^ (-(1/3:ℝ))) 3, ← Real.rpow_mul hA.le, ← Real.rpow_neg_one]
    norm_num
  rw [mul_pow, h1, div_eq_mul_inv]

private lemma sc_S2 (A r : ℝ) (hA : 1 ≤ A) :
    (r * A ^ (-(1/3:ℝ))) ^ 2 ≤ r ^ 2 * A ^ (-(7/15:ℝ)) := by
  have hA0 : 0 < A := by linarith
  have h1 : (A ^ (-(1/3:ℝ))) ^ 2 = A ^ (-(2/3:ℝ)) := by
    rw [← Real.rpow_natCast (A ^ (-(1/3:ℝ))) 2, ← Real.rpow_mul hA0.le]
    norm_num
  rw [mul_pow, h1]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
  exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)

private lemma sc_R2 (A r v : ℝ) (hA : 1 ≤ A) (hv : 0 < v) (hv1 : v ≤ 1) :
    v * (r * (A * v) ^ (-(1/3:ℝ))) ^ 2 * A ^ (1/5:ℝ) ≤ r ^ 2 * A ^ (-(7/15:ℝ)) := by
  have hA0 : 0 < A := by linarith
  have hg2 : ((A * v) ^ (-(1/3:ℝ))) ^ 2 = A ^ (-(2/3:ℝ)) * v ^ (-(2/3:ℝ)) := by
    rw [← Real.rpow_natCast ((A * v) ^ (-(1/3:ℝ))) 2, ← Real.rpow_mul (mul_pos hA0 hv).le,
      show (-(1/3:ℝ)) * ((2:ℕ):ℝ) = -(2/3:ℝ) by norm_num, Real.mul_rpow hA0.le hv.le]
  have hvv : v * v ^ (-(2/3:ℝ)) = v ^ (1/3:ℝ) := by
    have h := Real.rpow_add hv (1:ℝ) (-(2/3:ℝ))
    rw [Real.rpow_one] at h
    rw [← h]; norm_num
  have hv3 : v ^ (1/3:ℝ) ≤ 1 := Real.rpow_le_one hv.le hv1 (by norm_num)
  have hpow : A ^ (-(2/3:ℝ)) * A ^ (1/5:ℝ) = A ^ (-(7/15:ℝ)) := by
    rw [← Real.rpow_add hA0]; norm_num
  have e : v * (r * (A * v) ^ (-(1/3:ℝ))) ^ 2 * A ^ (1/5:ℝ)
      = r ^ 2 * A ^ (-(7/15:ℝ)) * v ^ (1/3:ℝ) := by
    rw [mul_pow, hg2, ← hpow, ← hvv]
    ring
  rw [e]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg r) (Real.rpow_nonneg hA0.le _)) hv3

private lemma sc_r8 (A r : ℝ) (hA : 1 ≤ A) (hr : 0 ≤ r) (hrA : r * A ^ 2 ≤ 1) :
    r ^ 8 * A ^ (17/15:ℝ) ≤ 1 := by
  have h1 : A ^ (17/15:ℝ) ≤ A ^ ((16:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  rw [Real.rpow_natCast] at h1
  have h4 : (r * A ^ 2) ^ 8 ≤ 1 := pow_le_one₀ (mul_nonneg hr (by positivity)) hrA
  calc r ^ 8 * A ^ (17/15:ℝ) ≤ r ^ 8 * A ^ 16 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (r * A ^ 2) ^ 8 := by ring
    _ ≤ 1 := h4

private lemma sc_r10 (A r : ℝ) (hA : 1 ≤ A) (hr : 0 ≤ r) (hrA : r * A ^ 2 ≤ 1) :
    r ^ 10 * A ^ (7/15:ℝ) ≤ 1 := by
  have h1 : A ^ (7/15:ℝ) ≤ A ^ ((20:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  rw [Real.rpow_natCast] at h1
  have h4 : (r * A ^ 2) ^ 10 ≤ 1 := pow_le_one₀ (mul_nonneg hr (by positivity)) hrA
  calc r ^ 10 * A ^ (7/15:ℝ) ≤ r ^ 10 * A ^ 20 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (r * A ^ 2) ^ 10 := by ring
    _ ≤ 1 := h4

private lemma sc_rA2 (A r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hA0 : 0 < A)
    (hcap : A ≤ r ^ (-(7/20:ℝ))) : r * A ^ 2 ≤ 1 := by
  have h2 : (r ^ (-(7/20:ℝ))) ^ 2 = r ^ (-(7/10:ℝ)) := by
    rw [← Real.rpow_natCast (r ^ (-(7/20:ℝ))) 2, ← Real.rpow_mul hr0.le]
    norm_num
  have h1 : A ^ 2 ≤ r ^ (-(7/10:ℝ)) :=
    calc A ^ 2 ≤ (r ^ (-(7/20:ℝ))) ^ 2 := pow_le_pow_left₀ hA0.le hcap 2
      _ = r ^ (-(7/10:ℝ)) := h2
  have e : r * r ^ (-(7/10:ℝ)) = r ^ (3/10:ℝ) := by
    have h := Real.rpow_add hr0 (1:ℝ) (-(7/10:ℝ))
    rw [Real.rpow_one] at h
    rw [← h]; norm_num
  have h3 : r * r ^ (-(7/10:ℝ)) ≤ 1 := by
    rw [e]; exact Real.rpow_le_one hr0.le hr1 (by norm_num)
  calc r * A ^ 2 ≤ r * r ^ (-(7/10:ℝ)) := mul_le_mul_of_nonneg_left h1 hr0.le
    _ ≤ 1 := h3

private lemma sc_bracket0 (A r v : ℝ) (hA : 1 ≤ A) (hr : 0 < r) (hrA : r * A ^ 2 ≤ 1) (hv : 0 < v) :
    v * (r * (A * v) ^ (-(1/3:ℝ))) ^ 3 * A ^ (1/5:ℝ) +
      ((r * A ^ (-(1/3:ℝ))) ^ 3 + r ^ 12 / (r * A ^ (-(1/3:ℝ)))) ≤ 3 * (r ^ 3 * A ^ (-(4/5:ℝ))) := by
  have hA0 : 0 < A := by linarith
  have hA45 : A ^ (-(4/5:ℝ)) = A⁻¹ * A ^ (1/5:ℝ) := by
    rw [← Real.rpow_neg_one A, ← Real.rpow_add hA0]; norm_num
  have hA5 : (1:ℝ) ≤ A ^ (1/5:ℝ) := Real.one_le_rpow hA (by norm_num)
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr.le 3
  have hpos4 : 0 ≤ r ^ 3 * A ^ (-(4/5:ℝ)) := mul_nonneg hr3 (Real.rpow_nonneg hA0.le _)
  have c1 : v * (r * (A * v) ^ (-(1/3:ℝ))) ^ 3 * A ^ (1/5:ℝ) = r ^ 3 * A ^ (-(4/5:ℝ)) := by
    rw [sc_cube A r v hA0 hv, hA45]
    ring
  have c2 : (r * A ^ (-(1/3:ℝ))) ^ 3 ≤ r ^ 3 * A ^ (-(4/5:ℝ)) := by
    rw [sc_S3 A r hA0, hA45, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (inv_nonneg.2 hA0.le) hA5) hr3
  have c3 : r ^ 12 / (r * A ^ (-(1/3:ℝ))) ≤ r ^ 3 * A ^ (-(4/5:ℝ)) := by
    have hinv : A ^ (-(1/3:ℝ)) = (A ^ (1/3:ℝ))⁻¹ := Real.rpow_neg hA0.le _
    have hA3 : A ^ (1/3:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA0 _).ne'
    have hr' : r ≠ 0 := hr.ne'
    have e3 : r ^ 12 / (r * A ^ (-(1/3:ℝ))) = r ^ 11 * A ^ (1/3:ℝ) := by
      rw [hinv]
      field_simp
    have hw : A ^ (-(4/5:ℝ)) * A ^ (17/15:ℝ) = A ^ (1/3:ℝ) := by
      rw [← Real.rpow_add hA0]; norm_num
    rw [e3]
    calc r ^ 11 * A ^ (1/3:ℝ) = r ^ 3 * A ^ (-(4/5:ℝ)) * (r ^ 8 * A ^ (17/15:ℝ)) := by
          rw [← hw]; ring
      _ ≤ r ^ 3 * A ^ (-(4/5:ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (sc_r8 A r hA hr.le hrA) hpos4
      _ = r ^ 3 * A ^ (-(4/5:ℝ)) := mul_one _
  linarith [c1, c2, c3]

private lemma sc_core0 (A r v K Pa Pk sp Dn DL : ℝ) (hA : 1 ≤ A) (hr : 0 < r)
    (hrA : r * A ^ 2 ≤ 1) (hv : 0 < v) (hK : 0 ≤ K)
    (hDn : Dn ≤ A ^ (13/25:ℝ)) (hDn0 : 0 ≤ Dn) (hDL : 0 ≤ DL)
    (hkey : 3 * Pa ^ 2 * DL ≤ Pk * sp * A ^ (9/50:ℝ)) :
    Pa * (Pa * Dn * DL * v * (r * (A * v) ^ (-(1/3:ℝ))) ^ 2 * A ^ (1/5:ℝ) *
        (K * (r * (A * v) ^ (-(1/3:ℝ))))
      + Pa * Dn * DL * (K * ((r * A ^ (-(1/3:ℝ))) ^ 3 + r ^ 12 / (r * A ^ (-(1/3:ℝ)))))) ≤
      Pk * sp * K * r ^ 3 * A ^ (-(1/10:ℝ)) := by
  have hA0 : 0 < A := by linarith
  have hbr := sc_bracket0 A r v hA hr hrA hv
  have hPaK : 0 ≤ Pa ^ 2 * Dn * DL * K :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hDn0) hDL) hK
  have hpos : 0 ≤ 3 * (r ^ 3 * A ^ (-(4/5:ℝ))) :=
    mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hr.le 3) (Real.rpow_nonneg hA0.le _))
  have hA1 : A ^ (13/25:ℝ) * A ^ (-(4/5:ℝ)) = A ^ (-(7/25:ℝ)) := by
    rw [← Real.rpow_add hA0]; norm_num
  have hA2 : A ^ (9/50:ℝ) * A ^ (-(7/25:ℝ)) = A ^ (-(1/10:ℝ)) := by
    rw [← Real.rpow_add hA0]; norm_num
  have hD2 : Pa ^ 2 * Dn * DL * K ≤ Pa ^ 2 * A ^ (13/25:ℝ) * DL * K := by
    have h := mul_le_mul_of_nonneg_left hDn (mul_nonneg (mul_nonneg (sq_nonneg Pa) hDL) hK)
    calc Pa ^ 2 * Dn * DL * K = Pa ^ 2 * DL * K * Dn := by ring
      _ ≤ Pa ^ 2 * DL * K * A ^ (13/25:ℝ) := h
      _ = Pa ^ 2 * A ^ (13/25:ℝ) * DL * K := by ring
  calc Pa * (Pa * Dn * DL * v * (r * (A * v) ^ (-(1/3:ℝ))) ^ 2 * A ^ (1/5:ℝ) *
        (K * (r * (A * v) ^ (-(1/3:ℝ))))
      + Pa * Dn * DL * (K * ((r * A ^ (-(1/3:ℝ))) ^ 3 + r ^ 12 / (r * A ^ (-(1/3:ℝ))))))
      = Pa ^ 2 * Dn * DL * K * (v * (r * (A * v) ^ (-(1/3:ℝ))) ^ 3 * A ^ (1/5:ℝ)
          + ((r * A ^ (-(1/3:ℝ))) ^ 3 + r ^ 12 / (r * A ^ (-(1/3:ℝ))))) := by ring
    _ ≤ Pa ^ 2 * Dn * DL * K * (3 * (r ^ 3 * A ^ (-(4/5:ℝ)))) :=
        mul_le_mul_of_nonneg_left hbr hPaK
    _ ≤ Pa ^ 2 * A ^ (13/25:ℝ) * DL * K * (3 * (r ^ 3 * A ^ (-(4/5:ℝ)))) :=
        mul_le_mul_of_nonneg_right hD2 hpos
    _ = K * r ^ 3 * (3 * Pa ^ 2 * DL) * (A ^ (13/25:ℝ) * A ^ (-(4/5:ℝ))) := by ring
    _ = K * r ^ 3 * (3 * Pa ^ 2 * DL) * A ^ (-(7/25:ℝ)) := by rw [hA1]
    _ ≤ K * r ^ 3 * (Pk * sp * A ^ (9/50:ℝ)) * A ^ (-(7/25:ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkey (mul_nonneg hK (pow_nonneg hr.le 3)))
          (Real.rpow_nonneg hA0.le _)
    _ = Pk * sp * K * r ^ 3 * (A ^ (9/50:ℝ) * A ^ (-(7/25:ℝ))) := by ring
    _ = Pk * sp * K * r ^ 3 * A ^ (-(1/10:ℝ)) := by rw [hA2]

private lemma sc_corepos (A r v Pa Pk sp Dn DL : ℝ) (hA : 1 ≤ A) (hr : 0 < r)
    (hrA : r * A ^ 2 ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1)
    (hDn : Dn ≤ A ^ (13/25:ℝ)) (hDn0 : 0 ≤ Dn) (hDL : 0 ≤ DL)
    (hkey : 3 * Pa ^ 2 * DL ≤ Pk * sp * A ^ (9/50:ℝ)) (hPk : 0 ≤ Pk * sp) :
    Pa * (Pa * Dn * DL * v * (r * (A * v) ^ (-(1/3:ℝ))) ^ 2 * A ^ (1/5:ℝ) +
        Pa * Dn * DL * ((r * A ^ (-(1/3:ℝ))) ^ 2 + r ^ 12)) ≤
      Pk * sp * r ^ 2 * A ^ (100:ℕ) := by
  have hA0 : 0 < A := by linarith
  have h1 := sc_R2 A r v hA hv hv1
  have h2 := sc_S2 A r hA
  have hinv : A ^ (-(7/15:ℝ)) * A ^ (7/15:ℝ) = 1 := by
    rw [← Real.rpow_add hA0]; norm_num
  have hr10 := sc_r10 A r hA hr.le hrA
  have h3 : r ^ 12 ≤ r ^ 2 * A ^ (-(7/15:ℝ)) := by
    calc r ^ 12 = r ^ 2 * (A ^ (-(7/15:ℝ)) * A ^ (7/15:ℝ)) * r ^ 10 := by rw [hinv]; ring
      _ = r ^ 2 * A ^ (-(7/15:ℝ)) * (r ^ 10 * A ^ (7/15:ℝ)) := by ring
      _ ≤ r ^ 2 * A ^ (-(7/15:ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hr10 (mul_nonneg (sq_nonneg r) (Real.rpow_nonneg hA0.le _))
      _ = r ^ 2 * A ^ (-(7/15:ℝ)) := mul_one _
  have hbr : v * (r * (A * v) ^ (-(1/3:ℝ))) ^ 2 * A ^ (1/5:ℝ) +
      ((r * A ^ (-(1/3:ℝ))) ^ 2 + r ^ 12) ≤ 3 * (r ^ 2 * A ^ (-(7/15:ℝ))) := by linarith
  have hB1 : A ^ (13/25:ℝ) * A ^ (-(7/15:ℝ)) = A ^ (4/75:ℝ) := by
    rw [← Real.rpow_add hA0]; norm_num
  have hB2 : A ^ (9/50:ℝ) * A ^ (4/75:ℝ) ≤ A ^ (100:ℕ) := by
    rw [← Real.rpow_add hA0, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hpos3 : 0 ≤ 3 * (r ^ 2 * A ^ (-(7/15:ℝ))) :=
    mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg r) (Real.rpow_nonneg hA0.le _))
  have hD2 : Pa ^ 2 * Dn * DL ≤ Pa ^ 2 * A ^ (13/25:ℝ) * DL := by
    have h := mul_le_mul_of_nonneg_left hDn (mul_nonneg (sq_nonneg Pa) hDL)
    calc Pa ^ 2 * Dn * DL = Pa ^ 2 * DL * Dn := by ring
      _ ≤ Pa ^ 2 * DL * A ^ (13/25:ℝ) := h
      _ = Pa ^ 2 * A ^ (13/25:ℝ) * DL := by ring
  calc Pa * (Pa * Dn * DL * v * (r * (A * v) ^ (-(1/3:ℝ))) ^ 2 * A ^ (1/5:ℝ) +
        Pa * Dn * DL * ((r * A ^ (-(1/3:ℝ))) ^ 2 + r ^ 12))
      = Pa ^ 2 * Dn * DL * (v * (r * (A * v) ^ (-(1/3:ℝ))) ^ 2 * A ^ (1/5:ℝ) +
          ((r * A ^ (-(1/3:ℝ))) ^ 2 + r ^ 12)) := by ring
    _ ≤ Pa ^ 2 * Dn * DL * (3 * (r ^ 2 * A ^ (-(7/15:ℝ)))) :=
        mul_le_mul_of_nonneg_left hbr (mul_nonneg (mul_nonneg (sq_nonneg _) hDn0) hDL)
    _ ≤ Pa ^ 2 * A ^ (13/25:ℝ) * DL * (3 * (r ^ 2 * A ^ (-(7/15:ℝ)))) :=
        mul_le_mul_of_nonneg_right hD2 hpos3
    _ = r ^ 2 * (3 * Pa ^ 2 * DL) * (A ^ (13/25:ℝ) * A ^ (-(7/15:ℝ))) := by ring
    _ = r ^ 2 * (3 * Pa ^ 2 * DL) * A ^ (4/75:ℝ) := by rw [hB1]
    _ ≤ r ^ 2 * (Pk * sp * A ^ (9/50:ℝ)) * A ^ (4/75:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey (sq_nonneg r))
          (Real.rpow_nonneg hA0.le _)
    _ = r ^ 2 * (Pk * sp) * (A ^ (9/50:ℝ) * A ^ (4/75:ℝ)) := by ring
    _ ≤ r ^ 2 * (Pk * sp) * A ^ (100:ℕ) :=
        mul_le_mul_of_nonneg_left hB2 (mul_nonneg (sq_nonneg r) hPk)
    _ = Pk * sp * r ^ 2 * A ^ (100:ℕ) := by ring

public theorem ShortChangesPay : SKSharp.ShortChangesPayStatement := by
  unfold SKSharp.ShortChangesPayStatement SKSharp.ShortThen
  intro Z _ s a
  filter_upwards [eventually_ge_atTop (max (2 * a + 1) (4680 ^ 100))] with k hk
  refine Filter.Eventually.of_forall (fun n x hkA u _ f w _ hP => ?_)
  have hk1 : 2 * a + 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 4680 ^ 100 ≤ k := le_trans (le_max_right _ _) hk
  have hTA : (4680:ℝ) ^ 100 ≤ x.A := by
    have h1 : ((4680 ^ 100 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    push_cast at h1
    linarith
  have h4680 : (1:ℝ) ≤ (4680:ℝ) ^ 100 := one_le_pow₀ (by norm_num)
  have hA1 : 1 ≤ x.A := by linarith
  have hA0 : 0 < x.A := by linarith
  have hDN : x.D.N = n := x.time.1
  have hr0 : 0 < x.r := SKSharp.radius_pos (by have := x.size; omega)
  have hr1 : x.r ≤ 1 := by
    show ((x.D.N : ℕ) : ℝ) ^ (-(1/5:ℝ)) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (show 1 ≤ x.D.N by have := x.size; omega)) (by norm_num)
  have hv0 : 0 < x.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) x.high
  have hv1 : x.v ≤ 1 := x.band
  have hrn : x.r = SKSharp.radius n := by
    show SKSharp.radius x.D.N = SKSharp.radius n
    rw [hDN]
  have hcap : x.A ≤ x.r ^ (-(7/20:ℝ)) := by
    rw [hrn]; exact x.cap
  have hrA : x.r * x.A ^ 2 ≤ 1 := sc_rA2 x.A x.r hr0 hr1 hA0 hcap
  have hHn : 0 ≤ x.H := by
    show 0 ≤ x.r * x.A ^ (1/250:ℝ)
    exact mul_nonneg hr0.le (Real.rpow_nonneg hA0.le _)
  have hWn : 0 ≤ x.W := by
    show 0 ≤ x.r * x.A ^ (89/100:ℝ)
    exact mul_nonneg hr0.le (Real.rpow_nonneg hA0.le _)
  have hK : 0 ≤ u.Θ / u.S := by
    apply div_nonneg
    · show 0 ≤ (if u.mixed then x.H else 1)
      split_ifs
      · exact hHn
      · exact zero_le_one
    · show 0 ≤ (if u.mixed then x.H * x.W else if u.clip then x.H else x.W)
      split_ifs
      · exact mul_nonneg hHn hWn
      · exact hHn
      · exact hWn
  have hDn : x.density ≤ x.A ^ (13/25:ℝ) := by
    show x.A ^ (1/50:ℝ) * Real.sqrt (x.A * x.v) ≤ x.A ^ (13/25:ℝ)
    exact sc_dens_le x.A x.v hA0.le hv1
  have hDn0 : 0 ≤ x.density := by
    show 0 ≤ x.A ^ (1/50:ℝ) * Real.sqrt (x.A * x.v)
    exact mul_nonneg (Real.rpow_nonneg hA0.le _) (Real.sqrt_nonneg _)
  have hDL : 0 ≤ u.depthLoss w := by
    have hl1 := Real.log_nonneg hA1
    have hl2 := Real.log_nonneg (show (1:ℝ) ≤ (u.j:ℝ) + 1 by linarith [(Nat.cast_nonneg u.j : (0:ℝ) ≤ u.j)])
    have hw0 : (0:ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
    show 0 ≤ 5 + (w.length:ℝ) + 102 * Real.log x.A + 12 * Real.log ((u.j:ℝ) + 1)
    linarith
  have hPa0 : 0 ≤ Sides.price w.length a := by
    unfold SKSharp.Sides.price; positivity
  have hPk : 0 ≤ Sides.price w.length k * SKSharp.UpperFlank.shortPolynomial u.j := by
    apply mul_nonneg
    · unfold SKSharp.Sides.price; positivity
    · unfold SKSharp.UpperFlank.shortPolynomial; positivity
  have hkey0 : 3 * (Sides.price w.length a) ^ 2 * u.depthLoss w ≤
      Sides.price w.length k * SKSharp.UpperFlank.shortPolynomial u.j * x.A ^ (9/50:ℝ) :=
    sc_key a k w.length u.j x.A hTA hk1
  have hC : u.Changes f w a := hP
  unfold SKSharp.shortSweepRule SKSharp.ShortRun.Sweep
  intro d T hT hO
  have hoff : u.off w d T := by
    unfold SKSharp.ShortRun.off
    exact ⟨hT, hO⟩
  obtain ⟨c1, c2⟩ := hC d T hoff
  obtain ⟨c1i, c1l⟩ := c1
  obtain ⟨c2i, c2l⟩ := c2
  have hB : Sides.price w.length a * (u.localRate w a + u.otherRate w a) ≤ u.sweepRate w k := by
    by_cases h0 : w.length = 0
    · have h0' : (w.length = 0) = True := eq_true h0
      have key := sc_core0 x.A x.r x.v (u.Θ / u.S) (Sides.price w.length a)
        (Sides.price w.length k) (SKSharp.UpperFlank.shortPolynomial u.j) x.density (u.depthLoss w)
        hA1 hr0 hrA hv0 hK hDn hDn0 hDL hkey0
      refine Eq.trans_le ?_ (LE.le.trans_eq key ?_)
      · simp only [SKSharp.ShortRun.localRate, SKSharp.ShortRun.otherRate,
          SKSharp.ShortRun.rateBase, SKSharp.ShortCase.radiusV, SKSharp.ShortCase.star,
          h0', ↓reduceIte]
        try ring
      · simp only [SKSharp.ShortRun.sweepRate, h0', ↓reduceIte]
        try ring
    · have h0' : (w.length = 0) = False := eq_false h0
      have key := sc_corepos x.A x.r x.v (Sides.price w.length a)
        (Sides.price w.length k) (SKSharp.UpperFlank.shortPolynomial u.j) x.density (u.depthLoss w)
        hA1 hr0 hrA hv0 hv1 hDn hDn0 hDL hkey0 hPk
      refine Eq.trans_le ?_ (LE.le.trans_eq key ?_)
      · simp only [SKSharp.ShortRun.localRate, SKSharp.ShortRun.otherRate,
          SKSharp.ShortRun.rateBase, SKSharp.ShortCase.radiusV, SKSharp.ShortCase.star,
          h0', ↓reduceIte, mul_one]
        try ring
      · simp only [SKSharp.ShortRun.sweepRate, h0', ↓reduceIte]
        try ring
  refine ⟨?_, ?_⟩
  · unfold SKSharp.ShortRun.Cost
    exact ⟨c1i, c1l.trans hB⟩
  · unfold SKSharp.ShortRun.Cost
    exact ⟨c2i, c2l.trans hB⟩

end SKSharp.Short.Proofs
