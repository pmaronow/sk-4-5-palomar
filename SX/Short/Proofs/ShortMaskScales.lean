module
public import SX.Short.Statements.Mask

namespace SKSharp.Short.Proofs

private theorem hardStart_eq_radius_sq (N : ℕ) :
    SKUpper.hardStart N = SKSharp.radius N ^ 2 := by
  unfold SKUpper.hardStart SKUpper.endpointWidth SKSharp.radius
  rfl

private theorem rpow_sq_gen {A : ℝ} (hA : 0 < A) (p : ℝ) :
    (A ^ p) ^ 2 = A ^ (p * 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
  norm_num

private theorem split_sq {A v a b : ℝ} (hA : 0 ≤ A) (hv : 0 < v) :
    2*A*(a+b)^2/v ≤ 4*A*a^2/v + 4*A*b^2/v := by
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hv.le
  nlinarith [mul_nonneg hA (sq_nonneg (a-b))]

private theorem u_le_v {r A v : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hcap : A ≤ r ^ (-(7/20:ℝ))) (hvA : A ^ (-(501/500:ℝ)) ≤ v) :
    r * A ^ (1/2:ℝ) ≤ v := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have h1 : A ^ (20/7:ℝ) ≤ (r ^ (-(7/20:ℝ))) ^ (20/7:ℝ) :=
    Real.rpow_le_rpow hA0.le hcap (by norm_num)
  have h2 : (r ^ (-(7/20:ℝ))) ^ (20/7:ℝ) = r⁻¹ := by
    rw [← Real.rpow_mul hr.le, show -(7/20:ℝ) * (20/7) = -1 by norm_num, Real.rpow_neg_one]
  rw [h2] at h1
  have hpos : 0 < A ^ (20/7:ℝ) := Real.rpow_pos_of_pos hA0 _
  have h3 : r * A ^ (20/7:ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 hr.le
    rwa [mul_inv_cancel₀ hr.ne'] at this
  have hneg : A ^ (-(20/7:ℝ)) = (A ^ (20/7:ℝ))⁻¹ := Real.rpow_neg hA0.le _
  have h4 : r ≤ A ^ (-(20/7:ℝ)) := by
    rw [hneg]
    calc r = (r * A ^ (20/7:ℝ)) * (A ^ (20/7:ℝ))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
      _ ≤ 1 * (A ^ (20/7:ℝ))⁻¹ := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hpos.le)
      _ = (A ^ (20/7:ℝ))⁻¹ := one_mul _
  have h5 : A ^ (-(20/7:ℝ) + 1/2) = A ^ (-(20/7:ℝ)) * A ^ (1/2:ℝ) :=
    Real.rpow_add hA0 _ _
  have h6 : A ^ (-(20/7:ℝ) + 1/2) ≤ A ^ (-(501/500:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  calc r * A ^ (1/2:ℝ) ≤ A ^ (-(20/7:ℝ)) * A ^ (1/2:ℝ) :=
        mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hA0.le _)
    _ = A ^ (-(20/7:ℝ) + 1/2) := h5.symm
    _ ≤ A ^ (-(501/500:ℝ)) := h6
    _ ≤ v := hvA

private theorem count_bounds {u b v Y Z V c : ℝ} (hu : 0 < u) (hub : u ≤ b) (hv : 0 < v)
    (hV : 0 < V) (hZ : 0 < Z) (hYZ : Y ≤ Z) (hY : 0 < Y)
    (hYdef : Y = min Z (v / u)) (hb : 0 < b)
    (hc : c = (25+40*V)*(1+v/(b*Z)+v/(u*Z))) :
    v/(u*Y) ≤ c ∧ c ≤ 3*(25+40*V)*v/(u*Y) := by
  have hu0 : u ≠ 0 := hu.ne'
  have hv0 : v ≠ 0 := hv.ne'
  have hq' : 0 ≤ v/(b*Z) := div_nonneg hv.le (mul_nonneg hb.le hZ.le)
  have hq : 0 ≤ v/(u*Z) := div_nonneg hv.le (mul_nonneg hu.le hZ.le)
  have hq'q : v/(b*Z) ≤ v/(u*Z) :=
    div_le_div_of_nonneg_left hv.le (mul_pos hu hZ) (mul_le_mul_of_nonneg_right hub hZ.le)
  have hqp : v/(u*Z) ≤ v/(u*Y) :=
    div_le_div_of_nonneg_left hv.le (mul_pos hu hY) (mul_le_mul_of_nonneg_left hYZ hu.le)
  have hp1 : 1 ≤ v/(u*Y) := by
    have hYv : Y ≤ v/u := by rw [hYdef]; exact min_le_right _ _
    have hYu : Y * u ≤ v := (le_div_iff₀ hu).mp hYv
    rw [le_div_iff₀ (mul_pos hu hY), one_mul]
    linarith
  have hp_bound : v/(u*Y) ≤ 1 + v/(u*Z) := by
    rcases le_total Z (v/u) with h | h
    · have hYe : Y = Z := by rw [hYdef, min_eq_left h]
      rw [hYe]; linarith
    · have hYe : Y = v/u := by rw [hYdef, min_eq_right h]
      have h1 : v/(u*(v/u)) = 1 := by field_simp
      rw [hYe, h1]; linarith
  constructor
  · rw [hc]
    have h1 : v/(u*Y) ≤ 1 + v/(b*Z) + v/(u*Z) := by linarith
    calc v/(u*Y) ≤ 1 + v/(b*Z) + v/(u*Z) := h1
      _ ≤ (25+40*V)*(1+v/(b*Z)+v/(u*Z)) :=
          le_mul_of_one_le_left (by linarith) (by linarith)
  · calc c = (25+40*V)*(1+v/(b*Z)+v/(u*Z)) := hc
      _ ≤ (25+40*V)*(3*(v/(u*Y))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 3*(25+40*V)*v/(u*Y) := by ring

set_option maxHeartbeats 1000000 in

private theorem hull_bound {r A ρ v V F K Y Z c L : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hρ : ρ = r^2*A) (hv : 0 < v) (hv1 : v ≤ 1)
    (hvA : A^(-(501/500:ℝ)) ≤ v) (hV : 0 < V) (hF : 1 ≤ F)
    (hY : 1 ≤ Y) (hYZ : Y ≤ Z) (hZ : 0 < Z)
    (hc0 : 0 ≤ c) (hcc : c ≤ 3*(25+40*V)*v/(r*A^(1/2:ℝ)*Y))
    (hK : 0 ≤ K) (hKF : K ≤ F*r^2*A^(-(2/3:ℝ)))
    (hL : L = 8/(ρ*Z^2)*(2*(r^3*A^(499/500:ℝ)*Y^(5/2:ℝ)*(Z/Y)^2)*c+K)) :
    2*A*L^2/v ≤ 1280*(3*(25+40*V)+1)^2*F^2*(A^(-(1/250:ℝ))*Y^(-(1/3:ℝ))) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hr0 : r ≠ 0 := hr.ne'
  have hA0' : A ≠ 0 := hA0.ne'
  have hY0' : Y ≠ 0 := hY0.ne'
  have hZ0' : Z ≠ 0 := hZ.ne'
  have hv0 : v ≠ 0 := hv.ne'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = A^(-(1/250:ℝ)) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Y^(-(1/3:ℝ)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = A^(-(2/3:ℝ)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = A^(501/500:ℝ) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = r^3*A^(499/500:ℝ)*Y^(1/2:ℝ) := ⟨_, rfl⟩
  rw [← ht, ← hp]
  have ht0 : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos hA0 _
  have hp0 : 0 < p := by rw [hp]; exact Real.rpow_pos_of_pos hY0 _
  have hw0 : 0 ≤ w := by rw [hw]; exact (Real.rpow_pos_of_pos hA0 _).le
  have hsqY : (Y ^ (1/2:ℝ)) ^ 2 = Y := by
    rw [rpow_sq_gen hY0, show (1/2:ℝ)*2 = 1 by norm_num, Real.rpow_one]
  have hsqA : (A ^ (1/2:ℝ)) ^ 2 = A := by
    rw [rpow_sq_gen hA0, show (1/2:ℝ)*2 = 1 by norm_num, Real.rpow_one]
  have hg2 : (A ^ (499/500:ℝ)) ^ 2 = A^2 * t := by
    rw [rpow_sq_gen hA0, ht, show (499/500:ℝ)*2 = 2 + (-(1/250:ℝ)) by norm_num,
      Real.rpow_add hA0, Real.rpow_two]
  have hG2 : G^2 = r^6*(A^2*t)*Y := by
    rw [hG, mul_pow, mul_pow, hg2, hsqY]; ring
  have hYinv : Y⁻¹ ≤ p := by
    rw [hp, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hvY : v/Y ≤ p := by
    have h1 : v/Y ≤ Y⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hY0.le) hv1
    linarith
  have hτ : r^3*A^(499/500:ℝ)*Y^(5/2:ℝ)*(Z/Y)^2 = Z^2*G := by
    have h52 : Y^(5/2:ℝ) = Y^2 * Y^(1/2:ℝ) := by
      rw [show (5/2:ℝ) = 2 + 1/2 by norm_num, Real.rpow_add hY0, Real.rpow_two]
    rw [hG, h52]
    field_simp
  have hLsplit : L = 16*G*c/(r^2*A) + 8*K/(r^2*A*Z^2) := by
    rw [hL, hτ, hρ]
    field_simp
    ring

  have hTa : 4*A*(16*G*c/(r^2*A))^2/v ≤ 1024*(3*(25+40*V))^2*t*p := by
    have hc2 : c^2 ≤ (3*(25+40*V))^2*v^2/(r^2*A*Y^2) := by
      have h := pow_le_pow_left₀ hc0 hcc 2
      have hden : (r*A^(1/2:ℝ)*Y)^2 = r^2*A*Y^2 := by rw [mul_pow, mul_pow, hsqA]
      calc c^2 ≤ (3*(25+40*V)*v/(r*A^(1/2:ℝ)*Y))^2 := h
        _ = (3*(25+40*V))^2*v^2/(r^2*A*Y^2) := by rw [div_pow, hden]; ring
    have hid : 4*A*(16*G*c/(r^2*A))^2/v = 1024*A*G^2*c^2/((r^2*A)^2*v) := by
      field_simp
      ring
    have hnn : 0 ≤ 1024*A*(r^6*(A^2*t)*Y) := by
      apply mul_nonneg
      · exact mul_nonneg (by norm_num) hA0.le
      · exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg A) ht0.le)) hY0.le
    rw [hid, hG2]
    calc 1024*A*(r^6*(A^2*t)*Y)*c^2/((r^2*A)^2*v)
        ≤ 1024*A*(r^6*(A^2*t)*Y)*((3*(25+40*V))^2*v^2/(r^2*A*Y^2))/((r^2*A)^2*v) := by
          refine div_le_div_of_nonneg_right ?_ ?_
          · exact mul_le_mul_of_nonneg_left hc2 hnn
          · exact mul_nonneg (pow_nonneg (mul_nonneg (sq_nonneg r) hA0.le) 2) hv.le
      _ = 1024*(3*(25+40*V))^2*t*(v/Y) := by
          field_simp
      _ ≤ 1024*(3*(25+40*V))^2*t*p :=
          mul_le_mul_of_nonneg_left hvY (mul_nonneg (by positivity) ht0.le)

  have hTb : 4*A*(8*K/(r^2*A*Z^2))^2/v ≤ 256*F^2*t*p := by
    have hKs : K ≤ F*r^2*s := by rw [hs]; exact hKF
    have hK2 : K^2 ≤ (F*r^2*s)^2 := pow_le_pow_left₀ hK hKs 2
    have hid1 : 4*A*(8*K/(r^2*A*Z^2))^2/v = 256*K^2/(r^4*A*Z^4*v) := by
      field_simp
      ring
    have hden0 : 0 ≤ r^4*A*Z^4*v :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA0.le) (by positivity)) hv.le
    have hstep2 : 256*K^2/(r^4*A*Z^4*v) ≤ 256*(F*r^2*s)^2/(r^4*A*Z^4*v) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK2 (by norm_num)) hden0
    have hQ0 : 0 ≤ 256*F^2*s^2/(A*Z^4) :=
      div_nonneg (mul_nonneg (by positivity) (sq_nonneg s)) (mul_nonneg hA0.le (by positivity))
    have hid3 : 256*(F*r^2*s)^2/(r^4*A*Z^4*v) = (256*F^2*s^2/(A*Z^4))*(1/v) := by
      field_simp
    have hw1 : 1 ≤ v*w := by
      have h1 : A^(-(501/500:ℝ))*w = 1 := by
        rw [hw, ← Real.rpow_add hA0]
        norm_num
      have h2 := mul_le_mul_of_nonneg_right hvA hw0
      rw [h1] at h2
      exact h2
    have h1v : 1/v ≤ w := by
      rw [div_le_iff₀ hv]
      linarith [hw1]
    have hstep5 : (256*F^2*s^2/(A*Z^4))*(1/v) ≤ (256*F^2*s^2/(A*Z^4))*w :=
      mul_le_mul_of_nonneg_left h1v hQ0
    have hsw : s^2*w ≤ 1 := by
      have e : s^2*w = A^(-(2/3:ℝ)*2 + 501/500) := by
        rw [hs, hw, Real.rpow_add hA0, rpow_sq_gen hA0]
      rw [e]
      exact Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num)
    have hinvA : 1/A ≤ t := by
      rw [ht, one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    have hsA : s^2*w/A ≤ t :=
      le_trans (div_le_div_of_nonneg_right hsw hA0.le) hinvA
    have hZ4 : Y ≤ Z^4 := by
      have hZ3 : 1 ≤ Z^3 := one_le_pow₀ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hZ3 hZ.le]
    have h1Z4 : 1/Z^4 ≤ p := by
      calc 1/Z^4 ≤ 1/Y := one_div_le_one_div_of_le hY0 hZ4
        _ = Y⁻¹ := one_div Y
        _ ≤ p := hYinv
    calc 4*A*(8*K/(r^2*A*Z^2))^2/v = 256*K^2/(r^4*A*Z^4*v) := hid1
      _ ≤ 256*(F*r^2*s)^2/(r^4*A*Z^4*v) := hstep2
      _ = (256*F^2*s^2/(A*Z^4))*(1/v) := hid3
      _ ≤ (256*F^2*s^2/(A*Z^4))*w := hstep5
      _ = (256*F^2)*(s^2*w/A)*(1/Z^4) := by ring
      _ ≤ (256*F^2)*t*p :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsA (by positivity)) h1Z4
            (by positivity) (mul_nonneg (by positivity) ht0.le)
  have hfinal : 1024*(3*(25+40*V))^2*t*p + 256*F^2*t*p
      ≤ 1280*(3*(25+40*V)+1)^2*F^2*(t*p) := by
    have hc1 : 0 ≤ 3*(25+40*V) := by linarith
    have h1 : (3*(25+40*V))^2 ≤ (3*(25+40*V)+1)^2 :=
      pow_le_pow_left₀ hc1 (by linarith) 2
    have h2 : (3*(25+40*V)+1)^2 ≤ (3*(25+40*V)+1)^2*F^2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hF)
    have h3 : F^2 ≤ (3*(25+40*V)+1)^2*F^2 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
    have htp : 0 ≤ t*p := mul_nonneg ht0.le hp0.le
    have key : 1024*(3*(25+40*V))^2 + 256*F^2 ≤ 1280*(3*(25+40*V)+1)^2*F^2 := by
      nlinarith
    calc 1024*(3*(25+40*V))^2*t*p + 256*F^2*t*p
        = (1024*(3*(25+40*V))^2 + 256*F^2)*(t*p) := by ring
      _ ≤ 1280*(3*(25+40*V)+1)^2*F^2*(t*p) := mul_le_mul_of_nonneg_right key htp
  rw [hLsplit]
  exact le_trans (split_sq hA0.le hv) (le_trans (add_le_add hTa hTb) hfinal)

private theorem err_bound {r A F X E Y Z : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hF : 1 ≤ F)
    (hY : 1 ≤ Y) (hYZ : Y ≤ Z) (hX : 0 ≤ X)
    (hE : E ≤ F*r^3*(A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Z*X+A^(-(10:ℝ))*Z^2)) :
    E/(Z/Y)^2 ≤ F*r^3*(A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Y*X+A^(-(10:ℝ))*Y^2) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hZ0 : 0 < Z := lt_of_lt_of_le hY0 hYZ
  have hZne : Z ≠ 0 := hZ0.ne'
  have hY0' : Y ≠ 0 := hY0.ne'
  have hF0 : 0 ≤ F*r^3 := mul_nonneg (zero_le_one.trans hF) (pow_nonneg hr.le 3)
  have he1 : 0 ≤ A^(-(7/1000:ℝ)) := Real.rpow_nonneg hA0.le _
  have he2 : 0 ≤ A^(-(1/50:ℝ)) := Real.rpow_nonneg hA0.le _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Y/Z := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg hY0.le hZ0.le
  have hq1 : q ≤ 1 := by rw [hq]; exact (div_le_one hZ0).mpr hYZ
  have hZq : Z*q = Y := by rw [hq]; field_simp
  have hEq : E/(Z/Y)^2 = E*q^2 := by
    rw [hq]
    field_simp
  have h1 : E*q^2 ≤ F*r^3*(A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Z*X+A^(-(10:ℝ))*Z^2)*q^2 :=
    mul_le_mul_of_nonneg_right hE (sq_nonneg q)
  have h2 : F*r^3*(A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Z*X+A^(-(10:ℝ))*Z^2)*q^2
      = F*r^3*(A^(-(7/1000:ℝ))*q^2+A^(-(1/50:ℝ))*X*Y*q+A^(-(10:ℝ))*Y^2) := by
    linear_combination (F*r^3*(A^(-(1/50:ℝ))*X*q + A^(-(10:ℝ))*(Z*q+Y))) * hZq
  have hq2 : q^2 ≤ 1 := pow_le_one₀ hq0 hq1
  have h3 : A^(-(7/1000:ℝ))*q^2 ≤ A^(-(7/1000:ℝ)) := mul_le_of_le_one_right he1 hq2
  have h4 : A^(-(1/50:ℝ))*X*Y*q ≤ A^(-(1/50:ℝ))*X*Y :=
    mul_le_of_le_one_right (mul_nonneg (mul_nonneg he2 hX) hY0.le) hq1
  have h5 : F*r^3*(A^(-(7/1000:ℝ))*q^2+A^(-(1/50:ℝ))*X*Y*q+A^(-(10:ℝ))*Y^2)
      ≤ F*r^3*(A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Y*X+A^(-(10:ℝ))*Y^2) := by
    apply mul_le_mul_of_nonneg_left _ hF0
    linarith
  rw [hEq]
  exact h1.trans (h2.le.trans h5)

private theorem scales_core {r A ρ v V F K X E Y Z c L : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hρ : ρ = r^2*A) (hv : 0 < v) (hv1 : v ≤ 1)
    (hvA : A^(-(501/500:ℝ)) ≤ v) (hcap : A ≤ r^(-(7/20:ℝ))) (hV : 0 < V)
    (hZ1 : 1 ≤ Z) (hZ2 : Z ≤ 2/r) (hYdef : Y = min Z (v/(r*A^(1/2:ℝ))))
    (hF : 1 ≤ F) (hK : 0 ≤ K) (hKF : K ≤ F*r^2*A^(-(2/3:ℝ)))
    (hX : 0 ≤ X)
    (hE : E ≤ F*r^3*(A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Z*X+A^(-(10:ℝ))*Z^2))
    (hc : c = (25+40*V)*(1+v/(r*A^(49/50:ℝ)*Z)+v/(r*A^(1/2:ℝ)*Z)))
    (hL : L = 8/(ρ*Z^2)*(2*(r^3*A^(499/500:ℝ)*Y^(5/2:ℝ)*(Z/Y)^2)*c+K)) :
    1 ≤ Y ∧ Y ≤ 2/r ∧ 1 ≤ Z/Y ∧ v/(r*A^(1/2:ℝ)*Y) ≤ c ∧
      c ≤ 3*(25+40*V)*v/(r*A^(1/2:ℝ)*Y) ∧ 0 ≤ L ∧
      2*A*L^2/v ≤ 1280*(3*(25+40*V)+1)^2*F^2*(A^(-(1/250:ℝ))*Y^(-(1/3:ℝ))) ∧
      E/(Z/Y)^2 ≤ F*r^3*(A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Y*X+A^(-(10:ℝ))*Y^2) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hu : 0 < r*A^(1/2:ℝ) := mul_pos hr (Real.rpow_pos_of_pos hA0 _)
  have huv : r*A^(1/2:ℝ) ≤ v := u_le_v hr hA hcap hvA
  have hY1 : 1 ≤ Y := by
    rw [hYdef]; exact le_min hZ1 ((one_le_div hu).mpr huv)
  have hYZ : Y ≤ Z := by rw [hYdef]; exact min_le_left _ _
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ1
  have hbpos : 0 < r*A^(49/50:ℝ) := mul_pos hr (Real.rpow_pos_of_pos hA0 _)
  have hub : r*A^(1/2:ℝ) ≤ r*A^(49/50:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le
  obtain ⟨hc1, hc2⟩ := count_bounds hu hub hv hV hZ0 hYZ hY0 hYdef hbpos hc
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ v/(r*A^(49/50:ℝ)*Z) := div_nonneg hv.le (mul_nonneg hbpos.le hZ0.le)
    have h2 : 0 ≤ v/(r*A^(1/2:ℝ)*Z) := div_nonneg hv.le (mul_nonneg hu.le hZ0.le)
    rw [hc]
    exact mul_nonneg (by linarith) (by linarith)
  have hτ0 : 0 ≤ r^3*A^(499/500:ℝ)*Y^(5/2:ℝ)*(Z/Y)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr.le 3) (Real.rpow_nonneg hA0.le _))
      (Real.rpow_nonneg hY0.le _)) (sq_nonneg _)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact mul_nonneg (sq_nonneg r) hA0.le
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hρ0 (sq_nonneg Z)))
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hτ0) hc0) hK)
  refine ⟨hY1, hYZ.trans hZ2, (one_le_div hY0).mpr hYZ, hc1, hc2, hL0, ?_, ?_⟩
  · exact hull_bound hr hA hρ hv hv1 hvA hV hF hY1 hYZ hZ0 hc0 hc2 hK hKF hL
  · exact err_bound hr hA hF hY1 hYZ hX hE

public theorem ShortMaskScales : SKSharp.ShortMaskScalesStatement := by
  unfold SKSharp.ShortMaskScalesStatement
  intro s n x P V C k hV hC hk m hm hCut
  have hm' := hm
  unfold SKSharp.ShortCase.shells at hm'
  obtain ⟨-, hmle⟩ := Finset.mem_filter.mp hm'
  have hZ1 : (1:ℝ) ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hON : x.O.N = n := by
    have h := x.time
    unfold SKUpper.AtTimeSumNode at h
    exact h.1
  have hrn : x.r = SKSharp.radius n := by
    show SKSharp.radius x.O.N = SKSharp.radius n
    rw [hON]
  have hcap : x.A ≤ x.r^(-(7/20:ℝ)) := by
    rw [hrn]; exact x.cap
  have hvA : x.A^(-(501/500:ℝ)) ≤ x.v := x.high
  have hv1 : x.v ≤ 1 := x.band
  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := zero_lt_one.trans_le hA1
  have hv : 0 < x.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) hvA
  have hρ : x.D.ρ = x.r^2*x.A := by
    have hh : SKUpper.hardStart x.D.N = x.r^2 := hardStart_eq_radius_sq x.D.N
    have hr0 : x.r ≠ 0 := hr.ne'
    show x.D.ρ = x.r^2 * (x.D.ρ / SKUpper.hardStart x.D.N)
    rw [hh]
    field_simp
  have hρ0 : 0 ≤ x.D.ρ := by rw [hρ]; exact mul_nonneg (sq_nonneg _) hA0.le
  have hsq : Real.sqrt x.D.ρ = x.r * x.A^(1/2:ℝ) := by
    rw [hρ, Real.sqrt_mul (sq_nonneg x.r), Real.sqrt_sq hr.le, Real.sqrt_eq_rpow]
  have hsqZ : Real.sqrt (x.D.ρ*((2:ℝ)^m)^2) = x.r*x.A^(1/2:ℝ)*(2:ℝ)^m := by
    rw [Real.sqrt_mul hρ0, Real.sqrt_sq (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m), hsq]
  have hY : x.y m = min ((2:ℝ)^m) (x.v/(x.r*x.A^(1/2:ℝ))) := by
    unfold SKSharp.ShortCase.y
    rw [hsq]
  have hc : x.countH V m = (25+40*V)*(1+x.v/(x.r*x.A^(49/50:ℝ)*(2:ℝ)^m)
      +x.v/(x.r*x.A^(1/2:ℝ)*(2:ℝ)^m)) := by
    unfold SKSharp.ShortCase.countH
    rw [hsqZ]
  have hF : 1 ≤ x.bill C k m :=
    SKSharp.UpperFlank.earlyCutStationarityFactor_ge_one x.D true m hC hk
  obtain ⟨-, hKF, -, hE⟩ := hCut
  have hK : 0 ≤ SKSharp.UpperFlank.cutVariation P Set.univ :=
    SKSharp.UpperFlank.cutVariation_nonneg P Set.univ
  have hX : 0 ≤ x.pv (x.piece m) / SKUpper.pressureBudget x.D.N := by
    apply div_nonneg
    · unfold SKSharp.ShortCase.pv SKUpper.integratedVariance
      exact mul_nonneg hρ0 (MeasureTheory.integral_nonneg fun q =>
        MeasureTheory.integral_nonneg fun z => sq_nonneg _)
    · unfold SKUpper.pressureBudget
      positivity
  exact scales_core hr hA1 hρ hv hv1 hvA hcap hV hZ1 hmle hY hF hK hKF hX hE hc rfl
