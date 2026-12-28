module
public import SX.Short.Statements.Local

namespace SKSharp.Short.Proofs

private theorem radius_pow_five_mul (N : ℕ) (hN : 0 < N) :
    SKSharp.radius N ^ 5 * (N:ℝ) = 1 := by
  unfold SKSharp.radius
  have hN' : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  have e : (-(1/5:ℝ)) * ((5:ℕ):ℝ) = -1 := by norm_num
  rw [e, Real.rpow_neg_one, inv_mul_cancel₀ hN']

private theorem budget_le (d a k j N : ℕ) (β ρ r A : ℝ)
    (hN : 0 < N) (hr0 : 0 < r) (hr1 : r ≤ 1) (hrN : r^5 * (N:ℝ) = 1)
    (hβ : 1 ≤ β) (hρ : r^2 ≤ ρ) (hA : 1 ≤ A) (hk : a + 10 ≤ k) :
    (2:ℝ)^(a*(d+1)^2) * (r^4 + r^(1/50:ℝ)/((N:ℝ)*(β^2*ρ))) ≤
      (2:ℝ)^(k*(d+1)^2) * (A^2000*((j:ℝ)+1)^200) * (r^3*A*((2:ℝ)^j)^2) / 32 / 8 := by
  have hρpos : 0 < ρ := lt_of_lt_of_le (pow_pos hr0 2) hρ
  have hβ2 : 1 ≤ β^2 := by nlinarith
  have hβρ : r^2 ≤ β^2*ρ := le_trans hρ (le_mul_of_one_le_left hρpos.le hβ2)
  have hr3 : 0 ≤ r^3 := pow_nonneg hr0.le 3
  have hMr : 1 ≤ ((N:ℝ)*(β^2*ρ)) * r^3 := by
    calc (1:ℝ) = r^5*(N:ℝ) := hrN.symm
      _ = (N:ℝ)*(r^2*r^3) := by ring
      _ ≤ (N:ℝ)*((β^2*ρ)*r^3) := by gcongr
      _ = ((N:ℝ)*(β^2*ρ))*r^3 := by ring
  have hMpos : 0 < (N:ℝ)*(β^2*ρ) := by
    by_contra h
    have h' : (N:ℝ)*(β^2*ρ) ≤ 0 := not_lt.mp h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h' hr3]
  have hQ1 : r^4 ≤ r^3 := by
    have e : r^4 = r^3 * r := by ring
    rw [e]
    exact mul_le_of_le_one_right hr3 hr1
  have hQ2 : r^(1/50:ℝ)/((N:ℝ)*(β^2*ρ)) ≤ r^3 := by
    rw [div_le_iff₀ hMpos]
    have h1 : r^(1/50:ℝ) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
    linarith
  have hQ : r^4 + r^(1/50:ℝ)/((N:ℝ)*(β^2*ρ)) ≤ 2*r^3 := by linarith
  have hP0 : (0:ℝ) ≤ (2:ℝ)^(a*(d+1)^2) := by positivity
  have hT0 : (0:ℝ) ≤ (2:ℝ)^(k*(d+1)^2) := by positivity
  have hT : (2:ℝ)^(a*(d+1)^2) * 2^10 ≤ (2:ℝ)^(k*(d+1)^2) := by
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have h1 : (a+10)*(d+1)^2 ≤ k*(d+1)^2 := Nat.mul_le_mul_right _ hk
    have h2 : 1 ≤ (d+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos d)
    linarith
  have hG : 1 ≤ A^2000*((j:ℝ)+1)^200 := by
    have hj : (1:ℝ) ≤ (j:ℝ)+1 := by
      have : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
      linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (one_le_pow₀ hj)
  have hE : r^3 ≤ r^3*A*((2:ℝ)^j)^2 := by
    have h2j : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have h2j2 : (1:ℝ) ≤ ((2:ℝ)^j)^2 := one_le_pow₀ h2j
    calc r^3 = r^3*1*1 := by ring
      _ ≤ r^3*A*((2:ℝ)^j)^2 := by gcongr
  have hEnn : 0 ≤ r^3*A*((2:ℝ)^j)^2 :=
    mul_nonneg (mul_nonneg hr3 (zero_le_one.trans hA)) (sq_nonneg _)
  have hGE : r^3 ≤ (A^2000*((j:ℝ)+1)^200) * (r^3*A*((2:ℝ)^j)^2) :=
    hE.trans (le_mul_of_one_le_left hEnn hG)
  have hb : (2:ℝ)^(k*(d+1)^2) * r^3 ≤ (2:ℝ)^(k*(d+1)^2) * ((A^2000*((j:ℝ)+1)^200) * (r^3*A*((2:ℝ)^j)^2)) :=
    mul_le_mul_of_nonneg_left hGE hT0
  have ha : (2:ℝ)^(a*(d+1)^2) * (r^4 + r^(1/50:ℝ)/((N:ℝ)*(β^2*ρ))) ≤
      (2:ℝ)^(a*(d+1)^2) * (2*r^3) := mul_le_mul_of_nonneg_left hQ hP0
  have hc : (2:ℝ)^(a*(d+1)^2) * 2^10 * r^3 ≤ (2:ℝ)^(k*(d+1)^2) * r^3 :=
    mul_le_mul_of_nonneg_right hT hr3
  have hX : 0 ≤ (2:ℝ)^(a*(d+1)^2) * r^3 := mul_nonneg hP0 hr3
  have hfin : (2:ℝ)^(k*(d+1)^2) * (A^2000*((j:ℝ)+1)^200) * (r^3*A*((2:ℝ)^j)^2) / 32 / 8 =
      ((2:ℝ)^(k*(d+1)^2) * ((A^2000*((j:ℝ)+1)^200) * (r^3*A*((2:ℝ)^j)^2))) / 256 := by
    ring
  rw [hfin]
  have hdiv : (2:ℝ)^(a*(d+1)^2) * (2*r^3) ≤ ((2:ℝ)^(k*(d+1)^2) * ((A^2000*((j:ℝ)+1)^200) * (r^3*A*((2:ℝ)^j)^2))) / 256 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  exact ha.trans hdiv

public theorem ShortRestPay : SKSharp.ShortRestPayStatement := by
  unfold SKSharp.ShortRestPayStatement SKSharp.ShortThen
  intro Z _ s a
  filter_upwards [Filter.eventually_ge_atTop (a + 10)] with k hk
  refine Filter.Eventually.of_forall fun n x hkA u _ f w _ hP => ?_
  intro b
  have hPb := hP b
  obtain ⟨h1, h2⟩ := hPb
  unfold SKSharp.ShortRun.Cost
  refine ⟨h1, h2.trans ?_⟩
  have hNpos : 0 < x.D.N := x.D.positiveSize
  have hβ : 1 ≤ x.D.β := by
    obtain ⟨-, hb, -, -⟩ := x.time
    show 1 ≤ x.O.β
    rw [hb]
    exact s.beta.le
  have hh : 0 < SKUpper.hardStart x.D.N := pow_pos (SKSharp.radius_pos hNpos) 2
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hA : 1 ≤ x.A := hk1.trans hkA
  have hρ : x.r^2 ≤ x.D.ρ := by
    have h := (le_div_iff₀ hh).mp hA
    rw [one_mul] at h
    exact h
  exact budget_le w.length a k u.j x.D.N x.D.β x.D.ρ x.r x.A hNpos
    (SKSharp.radius_pos hNpos) (SKSharp.radius_le hNpos) (radius_pow_five_mul _ hNpos)
    hβ hρ hA hk

end SKSharp.Short.Proofs
