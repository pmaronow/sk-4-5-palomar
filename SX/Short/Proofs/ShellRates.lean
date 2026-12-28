module
public import SX.Short.Statements.ShellBounds
public import LowerBudgetScale

namespace SKSharp.Short.Proofs

private theorem log_sq_le {A : ℝ} (hA : (101:ℝ)^100 ≤ A) :
    (1 + Real.log A)^2 ≤ A^(1/25:ℝ) := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ (by norm_num)) hA
  have hlog : Real.log A ≤ A^(1/100:ℝ) / (1/100:ℝ) :=
    Real.log_le_rpow_div hA0.le (by norm_num)
  have hp1 : 1 ≤ A^(1/100:ℝ) := Real.one_le_rpow hA1 (by norm_num)
  have hdiv : A^(1/100:ℝ) / (1/100:ℝ) = 100 * A^(1/100:ℝ) := by ring
  have hnn : 0 ≤ 1 + Real.log A := by linarith [Real.log_nonneg hA1]
  have h1 : 1 + Real.log A ≤ 101 * A^(1/100:ℝ) := by linarith
  have h2 : (1 + Real.log A)^2 ≤ (101 * A^(1/100:ℝ))^2 := pow_le_pow_left₀ hnn h1 2
  have h3 : (101 * A^(1/100:ℝ))^2 = 10201 * A^(1/50:ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (A^(1/100:ℝ)) 2, ← Real.rpow_mul hA0.le]
    norm_num
  have h10 : (10201:ℝ)^50 = (101:ℝ)^100 := by norm_num
  have h4 : (10201:ℝ) ≤ A^(1/50:ℝ) := by
    refine le_of_pow_le_pow_left₀ (show (50:ℕ) ≠ 0 by norm_num) (Real.rpow_nonneg hA0.le _) ?_
    rw [← Real.rpow_natCast (A^(1/50:ℝ)) 50, ← Real.rpow_mul hA0.le,
      show (1/50:ℝ) * ((50:ℕ):ℝ) = 1 by norm_num, Real.rpow_one, h10]
    exact hA
  have h5 : A^(1/25:ℝ) = A^(1/50:ℝ) * A^(1/50:ℝ) := by
    rw [← Real.rpow_add hA0]; norm_num
  calc (1 + Real.log A)^2 ≤ (101 * A^(1/100:ℝ))^2 := h2
    _ = 10201 * A^(1/50:ℝ) := h3
    _ ≤ A^(1/50:ℝ) * A^(1/50:ℝ) := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hA0.le _)
    _ = A^(1/25:ℝ) := h5.symm

private theorem depth_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ((⌈Real.logb 2 (1/a)⌉₊ : ℕ) : ℝ) ≤ 2 * (-Real.log a) + 1 := by
  have hnn : 0 ≤ -Real.log a := by
    have := Real.log_nonpos ha0.le ha1
    linarith
  have hl2 : (1/2:ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h
    linarith
  have hlogb : Real.logb 2 (1/a) = (-Real.log a) / Real.log 2 := by
    rw [Real.logb, one_div, Real.log_inv]
  have hdiv : (-Real.log a) / Real.log 2 ≤ 2 * (-Real.log a) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hnn (show (0:ℝ) ≤ 2 * Real.log 2 - 1 by linarith)]
  have hpos : 0 ≤ Real.logb 2 (1/a) := by
    rw [hlogb]; exact div_nonneg hnn (by linarith)
  have hc := Nat.ceil_lt_add_one hpos
  linarith

private theorem neg_log_bound {r A v ℓ : ℝ} {B : ℕ} (hr0 : 0 < r) (hA : 1 ≤ A)
    (hv0 : 0 < v) (hv1 : v ≤ 1) (hℓr : ℓ = 1 - Real.log r) (hAl : A ≤ ℓ ^ B) (hℓ : 1 ≤ ℓ) :
    -Real.log (r * (A*v)^(-(1/3:ℝ))) ≤ (1 + (B:ℝ)) * ℓ := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have ht : 0 < A*v := mul_pos hA0 hv0
  have hB0 : (0:ℝ) ≤ (B:ℝ) := Nat.cast_nonneg B
  have hlogt : Real.log ((A*v)^(-(1/3:ℝ))) = (-(1/3:ℝ)) * Real.log (A*v) :=
    Real.log_rpow ht _
  have hlogv : Real.log v ≤ 0 := Real.log_nonpos hv0.le hv1
  have hlogA : Real.log (A*v) ≤ Real.log A := by
    rw [Real.log_mul hA0.ne' hv0.ne']; linarith
  have hlogA' : Real.log A ≤ (B:ℝ) * Real.log ℓ := by
    have h := Real.log_le_log hA0 hAl
    rw [Real.log_pow] at h
    exact h
  have hlogℓ : Real.log ℓ ≤ ℓ - 1 := Real.log_le_sub_one_of_pos hℓ0
  have hBl : (B:ℝ) * Real.log ℓ ≤ (B:ℝ) * (ℓ - 1) := mul_le_mul_of_nonneg_left hlogℓ hB0
  have hBℓ : 0 ≤ (B:ℝ) * ℓ := mul_nonneg hB0 hℓ0.le
  have hlogr : -Real.log r = ℓ - 1 := by linarith
  rw [Real.log_mul hr0.ne' (Real.rpow_pos_of_pos ht _).ne', hlogt]
  nlinarith [hlogA, hlogA', hBl, hBℓ, hlogr]

private theorem logSize_le {N : ℕ} (hN : 0 < N) :
    SKUpper.logSize N ≤ 5 * (1 - Real.log (SKSharp.radius N)) := by
  have hN0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hN
  have hr : Real.log (SKSharp.radius N) = (-(1/5:ℝ)) * Real.log N := by
    unfold SKSharp.radius
    exact Real.log_rpow hN0 _
  have hlog : Real.log (2 + (N:ℝ)) ≤ Real.log 3 + Real.log N := by
    rw [← Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hN0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    linarith
  unfold SKUpper.logSize
  rw [hr]
  linarith

private theorem core_ratio (B : ℕ) {r A v ℓ e : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hA : 1 ≤ A) (hv0 : 0 < v) (hhigh : A ^ (-(501/500:ℝ)) ≤ v)
    (hAl : A ≤ ℓ ^ B) (hℓ : 1 ≤ ℓ) (he1 : 1/100 ≤ e) (he2 : e ≤ 1)
    (hpoly : (9 + 2 * (B:ℝ))^2 * ℓ^(2 + 3 * B) * r^(1/100:ℝ) ≤ 1) :
    (9 + 2 * (B:ℝ))^2 * ℓ^2 * (r * (A*v)^(-(1/3:ℝ)))^e ≤ v := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have ht : 0 < A*v := mul_pos hA0 hv0
  have hM0 : 0 < ℓ ^ B := pow_pos hℓ0 B
  have hC2 : 0 ≤ (9 + 2 * (B:ℝ))^2 * ℓ^2 := by positivity
  have hA2v : 1 ≤ A^2 * v := by
    have hsplit : A ^ (499/500:ℝ) = A^2 * A ^ (-(501/500:ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_add hA0]; norm_num
    have h1 : A ^ (499/500:ℝ) ≤ A^2 * v := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left hhigh (by positivity)
    exact (Real.one_le_rpow hA (by norm_num)).trans h1
  have hAM : A^2 ≤ (ℓ^B)^2 := pow_le_pow_left₀ hA0.le hAl 2
  have hvM : 1 ≤ v * (ℓ^B)^2 := by
    calc (1:ℝ) ≤ A^2 * v := hA2v
      _ ≤ (ℓ^B)^2 * v := mul_le_mul_of_nonneg_right hAM hv0.le
      _ = v * (ℓ^B)^2 := by ring
  have hpolyM : (9 + 2 * (B:ℝ))^2 * ℓ^2 * (ℓ^B)^3 * r^(1/100:ℝ) ≤ 1 := by
    have e1 : (9 + 2 * (B:ℝ))^2 * ℓ^2 * (ℓ^B)^3 * r^(1/100:ℝ)
        = (9 + 2 * (B:ℝ))^2 * ℓ^(2 + 3 * B) * r^(1/100:ℝ) := by
      ring
    rw [e1]; exact hpoly
  have hae : (r * (A*v)^(-(1/3:ℝ)))^e ≤ r^e * A := by
    rw [Real.mul_rpow hr0.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr0.le _)
    rw [show (-(1/3:ℝ)) * e = -(e/3) by ring, Real.rpow_neg ht.le, inv_eq_one_div,
      div_le_iff₀ (Real.rpow_pos_of_pos ht _)]
    have h1 : (1:ℝ) ≤ (A^2 * v)^(e/3) := Real.one_le_rpow hA2v (by linarith)
    have h2 : (A^2 * v)^(e/3) = A^(e/3) * (A*v)^(e/3) := by
      rw [show A^2 * v = A * (A*v) by ring, Real.mul_rpow hA0.le ht.le]
    have h3 : A^(e/3) ≤ A := by
      calc A^(e/3) ≤ A^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by linarith)
        _ = A := Real.rpow_one A
    have h4 : A^(e/3) * (A*v)^(e/3) ≤ A * (A*v)^(e/3) :=
      mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht.le _)
    linarith
  have hY : (9 + 2 * (B:ℝ))^2 * ℓ^2 * r^e * ℓ^B ≤ v := by
    have hre : r^e ≤ r^(1/100:ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 he1
    have hC3 : 0 ≤ (9 + 2 * (B:ℝ))^2 * ℓ^2 * (ℓ^B)^3 := mul_nonneg hC2 (pow_nonneg hM0.le 3)
    have hkey : ((9 + 2 * (B:ℝ))^2 * ℓ^2 * r^e * ℓ^B) * (ℓ^B)^2 ≤ 1 := by
      calc ((9 + 2 * (B:ℝ))^2 * ℓ^2 * r^e * ℓ^B) * (ℓ^B)^2
          = ((9 + 2 * (B:ℝ))^2 * ℓ^2 * (ℓ^B)^3) * r^e := by ring
        _ ≤ ((9 + 2 * (B:ℝ))^2 * ℓ^2 * (ℓ^B)^3) * r^(1/100:ℝ) :=
            mul_le_mul_of_nonneg_left hre hC3
        _ ≤ 1 := hpolyM
    exact le_of_mul_le_mul_right (hkey.trans hvM) (pow_pos hM0 2)
  calc (9 + 2 * (B:ℝ))^2 * ℓ^2 * (r * (A*v)^(-(1/3:ℝ)))^e
      ≤ (9 + 2 * (B:ℝ))^2 * ℓ^2 * (r^e * A) := mul_le_mul_of_nonneg_left hae hC2
    _ ≤ (9 + 2 * (B:ℝ))^2 * ℓ^2 * (r^e * ℓ^B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAl (Real.rpow_nonneg hr0.le _)) hC2
    _ = (9 + 2 * (B:ℝ))^2 * ℓ^2 * r^e * ℓ^B := by ring
    _ ≤ v := hY

private theorem width_part {r A v : ℝ} (hr : 0 ≤ r) (hA : 1 ≤ A) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    r * A^(89/100:ℝ) ≤ r * (A*v)^(-(1/3:ℝ)) * A^(37/30:ℝ) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have h1 : A^(89/100:ℝ) ≤ A^(9/10:ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have h2 : A^(9/10:ℝ) = A^(-(1/3:ℝ)) * A^(37/30:ℝ) := by
    rw [← Real.rpow_add hA0]; norm_num
  have h3 : A^(-(1/3:ℝ)) ≤ (A*v)^(-(1/3:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hA0 hv0) (mul_le_of_le_one_right hA0.le hv1) (by norm_num)
  have h4 : A^(89/100:ℝ) ≤ (A*v)^(-(1/3:ℝ)) * A^(37/30:ℝ) := by
    calc A^(89/100:ℝ) ≤ A^(9/10:ℝ) := h1
      _ = A^(-(1/3:ℝ)) * A^(37/30:ℝ) := h2
      _ ≤ (A*v)^(-(1/3:ℝ)) * A^(37/30:ℝ) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hA0.le _)
  calc r * A^(89/100:ℝ) ≤ r * ((A*v)^(-(1/3:ℝ)) * A^(37/30:ℝ)) := mul_le_mul_of_nonneg_left h4 hr
    _ = r * (A*v)^(-(1/3:ℝ)) * A^(37/30:ℝ) := by ring

public theorem ShellRates : SKSharp.Shell.ShellRatesStatement := by
  unfold SKSharp.Shell.ShellRatesStatement SKSharp.Shell.Step
  intro s j
  have hC1 : (1:ℝ) ≤ (9 + 2 * (s.B:ℝ))^2 := by
    have : (0:ℝ) ≤ (s.B:ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpoly := SKSharp.BudgetScale.polylog_to_root hC1 (2 + 3 * s.B)
  filter_upwards [Filter.eventually_ge_atTop (101 ^ 100 : ℕ)] with k hk
  filter_upwards [hpoly, Filter.eventually_gt_atTop 0] with n hn hn0
  intro x hkA _ hx
  have hrp : 0 < SKSharp.BudgetScale.root n := SKSharp.BudgetScale.root_pos hn0
  have hpolyN : (9 + 2 * (s.B:ℝ))^2 * (SKSharp.BudgetScale.ell n)^(2 + 3 * s.B)
      * (SKSharp.radius n)^(1/100:ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hn hrp.le
    rw [inv_mul_cancel₀ hrp.ne'] at h
    exact h
  have hB : SKSharp.Shell.Base x := hx
  have hN : x.D.N = n := x.time.1
  have hN1 : 0 < x.D.N := by rw [hN]; exact hn0
  have hN1' : (1:ℝ) ≤ (x.D.N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN1
  have hA0 : (101:ℝ)^100 ≤ x.A := by
    have h1 : ((101 ^ 100 : ℕ) : ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have h2 := h1.trans hkA
    exact_mod_cast h2
  have hA : 1 ≤ x.A := le_trans (one_le_pow₀ (by norm_num)) hA0
  have hv0 : 0 < x.v := hB.pos
  have hv1 : x.v ≤ 1 := x.band
  have hhigh : x.A ^ (-(501/500:ℝ)) ≤ x.v := x.high
  have hr0 : 0 < x.r := SKSharp.radius_pos hN1
  have hr1 : x.r ≤ 1 := SKSharp.radius_le hN1
  have hAl : x.A ≤ (SKSharp.BudgetScale.ell x.D.N)^s.B := by
    rw [hN]; exact x.poly
  have hpolyX : (9 + 2 * (s.B:ℝ))^2 * (SKSharp.BudgetScale.ell x.D.N)^(2 + 3 * s.B)
      * (SKSharp.radius x.D.N)^(1/100:ℝ) ≤ 1 := by
    rw [hN]; exact hpolyN
  have hℓ : 1 ≤ SKSharp.BudgetScale.ell x.D.N := SKSharp.BudgetScale.ell_ge_one hN1
  have hrad := hB.rad
  unfold SKSharp.Shell.rates
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hp' : 1/100 ≤ 3 - p ∧ 3 - p ≤ 1 := by
      have hm := hp
      unfold SKSharp.Shell.low at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h <;> rw [h] <;> norm_num
    have hK := core_ratio s.B hr0 hr1 hA hv0 hhigh hAl hℓ hp'.1 hp'.2 hpolyX
    have hD : ((SKSharp.Shell.depth x : ℕ) : ℝ) ≤ 2 * (-Real.log x.radiusV) + 1 :=
      depth_bound hrad.1 hrad.2
    have hL : -Real.log x.radiusV ≤ (1 + (s.B:ℝ)) * SKSharp.BudgetScale.ell x.D.N :=
      neg_log_bound (ℓ := SKSharp.BudgetScale.ell x.D.N) (B := s.B) hr0 hA hv0 hv1 rfl hAl hℓ
    have hS : SKUpper.logSize x.D.N ≤ 5 * SKSharp.BudgetScale.ell x.D.N := logSize_le hN1
    have hX0 : 0 ≤ ((SKSharp.Shell.depth x : ℕ) : ℝ) + SKUpper.logSize x.D.N + 1 := by
      have h1 : (0:ℝ) ≤ SKUpper.logSize x.D.N := by
        unfold SKUpper.logSize
        have := Real.log_nonneg (show (1:ℝ) ≤ 2 + (x.D.N:ℝ) by linarith)
        linarith
      have h2 : (0:ℝ) ≤ ((SKSharp.Shell.depth x : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hX1 : ((SKSharp.Shell.depth x : ℕ) : ℝ) + SKUpper.logSize x.D.N + 1
        ≤ (9 + 2 * (s.B:ℝ)) * SKSharp.BudgetScale.ell x.D.N := by
      nlinarith [hD, hL, hS, hℓ]
    have hsq : (((SKSharp.Shell.depth x : ℕ) : ℝ) + SKUpper.logSize x.D.N + 1)^2
        ≤ (9 + 2 * (s.B:ℝ))^2 * (SKSharp.BudgetScale.ell x.D.N)^2 := by
      have h := pow_le_pow_left₀ hX0 hX1 2
      rw [mul_pow] at h
      exact h
    have hxa : x.radiusV^3 = x.radiusV^(3-p) * x.radiusV^p := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hrad.1]
      norm_num
    have hpa : 0 ≤ x.radiusV^p := Real.rpow_nonneg hrad.1.le _
    have hpe : 0 ≤ x.radiusV^(3-p) := Real.rpow_nonneg hrad.1.le _
    calc (((SKSharp.Shell.depth x : ℕ) : ℝ) + SKUpper.logSize x.D.N + 1)^2 * x.radiusV^3
        = (((SKSharp.Shell.depth x : ℕ) : ℝ) + SKUpper.logSize x.D.N + 1)^2
            * (x.radiusV^(3-p) * x.radiusV^p) := by rw [hxa]
      _ = ((((SKSharp.Shell.depth x : ℕ) : ℝ) + SKUpper.logSize x.D.N + 1)^2 * x.radiusV^(3-p))
            * x.radiusV^p := by ring
      _ ≤ (((9 + 2 * (s.B:ℝ))^2 * (SKSharp.BudgetScale.ell x.D.N)^2) * x.radiusV^(3-p))
            * x.radiusV^p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hpe) hpa
      _ ≤ x.v * x.radiusV^p := mul_le_mul_of_nonneg_right hK hpa
  · show (1 + Real.log x.A)^2 ≤ x.A^(1/25:ℝ)
    exact log_sq_le hA0
  · exact width_part hr0.le hA hv0 hv1

end SKSharp.Short.Proofs
