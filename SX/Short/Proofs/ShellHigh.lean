module
public import SX.Short.Statements.ShellBounds

namespace SKSharp.Short.Proofs

private lemma split_c (c P Q : ℝ) (hc : 0 ≤ c) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (c * P) ^ (31/32:ℝ) * (c * Q) ^ (1/32:ℝ) = c * (P ^ (31/32:ℝ) * Q ^ (1/32:ℝ)) := by
  have hc' : c ^ (31/32:ℝ) * c ^ (1/32:ℝ) = c := by
    rw [← Real.rpow_add' hc (by norm_num : (31/32:ℝ) + 1/32 ≠ 0)]
    norm_num
  rw [Real.mul_rpow hc hP, Real.mul_rpow hc hQ]
  calc c ^ (31/32:ℝ) * P ^ (31/32:ℝ) * (c ^ (1/32:ℝ) * Q ^ (1/32:ℝ))
      = (c ^ (31/32:ℝ) * c ^ (1/32:ℝ)) * (P ^ (31/32:ℝ) * Q ^ (1/32:ℝ)) := by ring
    _ = c * (P ^ (31/32:ℝ) * Q ^ (1/32:ℝ)) := by rw [hc']

private lemma combine_a (a : ℝ) (ha : 0 < a) :
    (a ^ (3:ℕ)) ^ (31/32:ℝ) * (a ^ (4:ℕ)) ^ (1/32:ℝ) = a ^ (97/32:ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le,
    ← Real.rpow_add ha]
  norm_num

private lemma combine_A (A : ℝ) (hA : 0 < A) :
    (A ^ (1/25:ℝ)) ^ (31/32:ℝ) * (A ^ (74/15:ℝ)) ^ (1/32:ℝ) = A ^ (463/2400:ℝ) := by
  rw [← Real.rpow_mul hA.le, ← Real.rpow_mul hA.le, ← Real.rpow_add hA]
  norm_num

private lemma combine_v (v : ℝ) (hv : 0 < v) :
    v ^ (31/32:ℝ) * v ^ (1/32:ℝ) = v := by
  rw [← Real.rpow_add hv]
  norm_num

private lemma W_pow_le (W a A : ℝ) (hW0 : 0 ≤ W) (hA : 0 ≤ A)
    (h : W ≤ a * A ^ (37/30:ℝ)) : W ^ 4 ≤ a ^ 4 * A ^ (74/15:ℝ) := by
  have e : (A ^ (37/30:ℝ)) ^ (4:ℕ) = A ^ (74/15:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA]
    norm_num
  calc W ^ 4 ≤ (a * A ^ (37/30:ℝ)) ^ 4 := pow_le_pow_left₀ hW0 h 4
    _ = a ^ 4 * (A ^ (37/30:ℝ)) ^ 4 := mul_pow a _ 4
    _ = a ^ 4 * A ^ (74/15:ℝ) := by rw [e]

public theorem ShellHigh : SKSharp.Shell.ShellHighStatement := by
  unfold SKSharp.Shell.ShellHighStatement SKSharp.Shell.Step
  intro s j
  rw [Filter.eventually_atTop]
  refine ⟨j, fun k hk => Filter.Eventually.of_forall fun n x hA f hP => ?_⟩
  rcases hP with ⟨⟨hb, hr⟩, hi⟩
  have hb' : SKSharp.Shell.Base x := hb
  unfold SKSharp.Shell.rates at hr
  unfold SKSharp.Shell.interpolated SKSharp.ShortBill SKSharp.Shell.highCost at hi
  obtain ⟨hint, hlist⟩ := hi
  obtain ⟨-, hL, hW⟩ := hr
  unfold SKSharp.Shell.high SKSharp.ShortBill

  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := by linarith
  have hv : 0 < x.v := hb'.pos
  have ha : 0 < x.radiusV := hb'.rad.1
  have hβ : 1 ≤ s.β := by rw [← hb'.temp]; exact hb'.beta
  have ha3 : x.radiusV ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
  have hMva : x.M * x.v * x.radiusV ^ 3 = s.β ^ 2 := by
    rw [hb'.scale]
    field_simp
  have hge : 1 ≤ x.M * x.v * x.radiusV ^ 3 := by
    rw [hMva]; nlinarith
  have hA25 : 0 ≤ x.A ^ (1/25:ℝ) := Real.rpow_nonneg hA0.le _
  have hva : 0 ≤ x.v * x.radiusV ^ 3 := mul_nonneg hv.le (pow_nonneg ha.le 3)
  have hM : 0 < x.M := by
    by_contra h
    have h' : x.M ≤ 0 := not_lt.mp h
    nlinarith

  have hcub : (SKSharp.Shell.L x) ^ 2 / x.M ≤ x.A ^ (1/25:ℝ) * x.v * x.radiusV ^ 3 := by
    rw [div_le_iff₀ hM]
    nlinarith [mul_le_mul_of_nonneg_left hge hA25]

  have hr0 : 0 < x.r := by
    have hp : 0 < (x.A * x.v) ^ (-(1/3:ℝ)) := Real.rpow_pos_of_pos (mul_pos hA0 hv) _
    have hdef : x.r * (x.A * x.v) ^ (-(1/3:ℝ)) = x.radiusV := rfl
    have h2 : 0 < x.r * (x.A * x.v) ^ (-(1/3:ℝ)) := by rw [hdef]; exact ha
    by_contra h
    have h' : x.r ≤ 0 := not_lt.mp h
    nlinarith
  have hW0 : 0 ≤ x.W := by
    show 0 ≤ x.r * x.A ^ (89/100:ℝ)
    exact mul_nonneg hr0.le (Real.rpow_nonneg hA0.le _)
  have hW4 : x.W ^ 4 ≤ x.radiusV ^ 4 * x.A ^ (74/15:ℝ) :=
    W_pow_le x.W x.radiusV x.A hW0 hA0.le hW
  have hc : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
  have hA74 : 0 ≤ x.A ^ (74/15:ℝ) := Real.rpow_nonneg hA0.le _
  have hQpos : 0 ≤ x.v * (x.radiusV ^ 4 * x.A ^ (74/15:ℝ)) :=
    mul_nonneg hv.le (mul_nonneg (pow_nonneg ha.le 4) hA74)
  have hPpos : 0 ≤ x.A ^ (1/25:ℝ) * x.v * x.radiusV ^ 3 :=
    mul_nonneg (mul_nonneg hA25 hv.le) (pow_nonneg ha.le 3)
  have hL2 : 0 ≤ (SKSharp.Shell.L x) ^ 2 / x.M := div_nonneg (sq_nonneg _) hM.le
  have hp : (j:ℝ) * (SKSharp.Shell.L x) ^ 2 / x.M
      ≤ (j:ℝ) * (x.A ^ (1/25:ℝ) * x.v * x.radiusV ^ 3) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hcub hc
  have hq : (j:ℝ) * x.v * x.W ^ 4 ≤ (j:ℝ) * (x.v * (x.radiusV ^ 4 * x.A ^ (74/15:ℝ))) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW4 hv.le) hc
    linarith
  have hp0 : 0 ≤ (j:ℝ) * (SKSharp.Shell.L x) ^ 2 / x.M := by
    rw [mul_div_assoc]
    exact mul_nonneg hc hL2
  have hq0 : 0 ≤ (j:ℝ) * x.v * x.W ^ 4 :=
    mul_nonneg (mul_nonneg hc hv.le) (pow_nonneg hW0 4)

  have hmono : ((j:ℝ) * (SKSharp.Shell.L x) ^ 2 / x.M) ^ (31/32:ℝ) * ((j:ℝ) * x.v * x.W ^ 4) ^ (1/32:ℝ)
      ≤ ((j:ℝ) * (x.A ^ (1/25:ℝ) * x.v * x.radiusV ^ 3)) ^ (31/32:ℝ) *
        ((j:ℝ) * (x.v * (x.radiusV ^ 4 * x.A ^ (74/15:ℝ)))) ^ (1/32:ℝ) :=
    mul_le_mul (Real.rpow_le_rpow hp0 hp (by norm_num))
      (Real.rpow_le_rpow hq0 hq (by norm_num))
      (Real.rpow_nonneg hq0 _) (Real.rpow_nonneg (mul_nonneg hc hPpos) _)

  have eP : (x.A ^ (1/25:ℝ) * x.v * x.radiusV ^ 3) ^ (31/32:ℝ)
      = (x.A ^ (1/25:ℝ)) ^ (31/32:ℝ) * x.v ^ (31/32:ℝ) * (x.radiusV ^ 3) ^ (31/32:ℝ) := by
    rw [Real.mul_rpow (mul_nonneg hA25 hv.le) (pow_nonneg ha.le 3), Real.mul_rpow hA25 hv.le]
  have eQ : (x.v * (x.radiusV ^ 4 * x.A ^ (74/15:ℝ))) ^ (1/32:ℝ)
      = x.v ^ (1/32:ℝ) * ((x.radiusV ^ 4) ^ (1/32:ℝ) * (x.A ^ (74/15:ℝ)) ^ (1/32:ℝ)) := by
    rw [Real.mul_rpow hv.le (mul_nonneg (pow_nonneg ha.le 4) hA74),
      Real.mul_rpow (pow_nonneg ha.le 4) hA74]
  have hid : ((j:ℝ) * (x.A ^ (1/25:ℝ) * x.v * x.radiusV ^ 3)) ^ (31/32:ℝ) *
      ((j:ℝ) * (x.v * (x.radiusV ^ 4 * x.A ^ (74/15:ℝ)))) ^ (1/32:ℝ)
      = (j:ℝ) * (x.v * x.radiusV ^ (97/32:ℝ) * x.A ^ (463/2400:ℝ)) := by
    rw [split_c _ _ _ hc hPpos hQpos, eP, eQ]
    calc (j:ℝ) * ((x.A ^ (1/25:ℝ)) ^ (31/32:ℝ) * x.v ^ (31/32:ℝ) * (x.radiusV ^ 3) ^ (31/32:ℝ) *
          (x.v ^ (1/32:ℝ) * ((x.radiusV ^ 4) ^ (1/32:ℝ) * (x.A ^ (74/15:ℝ)) ^ (1/32:ℝ))))
        = (j:ℝ) * (((x.A ^ (1/25:ℝ)) ^ (31/32:ℝ) * (x.A ^ (74/15:ℝ)) ^ (1/32:ℝ)) *
            (x.v ^ (31/32:ℝ) * x.v ^ (1/32:ℝ)) *
            ((x.radiusV ^ 3) ^ (31/32:ℝ) * (x.radiusV ^ 4) ^ (1/32:ℝ))) := by ring
      _ = (j:ℝ) * (x.A ^ (463/2400:ℝ) * x.v * x.radiusV ^ (97/32:ℝ)) := by
          rw [combine_A x.A hA0, combine_v x.v hv, combine_a x.radiusV ha]
      _ = (j:ℝ) * (x.v * x.radiusV ^ (97/32:ℝ) * x.A ^ (463/2400:ℝ)) := by ring

  have hfin : (j:ℝ) * (x.v * x.radiusV ^ (97/32:ℝ) * x.A ^ (463/2400:ℝ))
      ≤ (k:ℝ) * x.v * x.radiusV ^ (97/32:ℝ) * x.A ^ (1/5:ℝ) := by
    have hA' : x.A ^ (463/2400:ℝ) ≤ x.A ^ (1/5:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
    have hk' : (j:ℝ) ≤ (k:ℝ) := Nat.cast_le.2 hk
    have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    have hT : 0 ≤ x.v * x.radiusV ^ (97/32:ℝ) := mul_nonneg hv.le (Real.rpow_nonneg ha.le _)
    have h463 : 0 ≤ x.A ^ (463/2400:ℝ) := Real.rpow_nonneg hA0.le _
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' hT) h463
    have h2 := mul_le_mul_of_nonneg_left hA' (mul_nonneg hk0 hT)
    linarith
  have hall := hlist.trans (hmono.trans (hid.le.trans hfin))
  exact ⟨hint, hall⟩

end SKSharp.Short.Proofs
