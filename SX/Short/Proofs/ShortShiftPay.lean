module
public import SX.Short.Statements.ShiftGroups

namespace SKSharp.Short.Proofs

open MeasureTheory Filter

private theorem pay_gap (a k m : ℕ) (h : a + 6 ≤ k) :
    (64:ℝ) * (2:ℝ) ^ (a * (m + 1) ^ 2) ≤ (2:ℝ) ^ (k * (m + 1) ^ 2) := by
  have hq : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hexp : a * (m + 1) ^ 2 + 6 ≤ k * (m + 1) ^ 2 := by
    nlinarith [Nat.mul_le_mul_right ((m + 1) ^ 2) h, hq]
  have h1 : (2:ℝ) ^ (a * (m + 1) ^ 2 + 6) ≤ (2:ℝ) ^ (k * (m + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) hexp
  rw [pow_add] at h1
  norm_num at h1
  linarith

private theorem pay_zero_real (P poly Θ r A S k : ℝ) (hP : 0 ≤ P) (hPk : 2 * P ≤ k)
    (hA : 1 ≤ A) (hpoly : 0 ≤ poly) (hΘ : 0 ≤ Θ) (hr : 0 ≤ r) (hS : 0 ≤ S) :
    P * poly * Θ * r ^ 3 * A ^ (-(1/10:ℝ)) / S ≤
      k * poly * Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S / 2 := by
  have hA0 : 0 ≤ A := by linarith
  have hq : A ^ (-(1/10:ℝ)) ≤ A ^ (-(1/50:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hq0 : 0 ≤ A ^ (-(1/50:ℝ)) := Real.rpow_nonneg hA0 _
  have hc : 0 ≤ poly * Θ * r ^ 3 / S :=
    div_nonneg (mul_nonneg (mul_nonneg hpoly hΘ) (pow_nonneg hr 3)) hS
  have key : P * A ^ (-(1/10:ℝ)) ≤ k / 2 * A ^ (-(1/50:ℝ)) := by
    calc P * A ^ (-(1/10:ℝ)) ≤ P * A ^ (-(1/50:ℝ)) := mul_le_mul_of_nonneg_left hq hP
      _ ≤ k / 2 * A ^ (-(1/50:ℝ)) := mul_le_mul_of_nonneg_right (by linarith) hq0
  calc P * poly * Θ * r ^ 3 * A ^ (-(1/10:ℝ)) / S
      = (P * A ^ (-(1/10:ℝ))) * (poly * Θ * r ^ 3 / S) := by ring
    _ ≤ (k / 2 * A ^ (-(1/50:ℝ))) * (poly * Θ * r ^ 3 / S) :=
        mul_le_mul_of_nonneg_right key hc
    _ = k * poly * Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S / 2 := by ring

private theorem pay_pos_real (P Q poly r A : ℝ) (hP : 0 ≤ P) (hQ : 8 * P ≤ Q)
    (hA : 1 ≤ A) (hpoly : 0 ≤ poly) :
    P * poly * r ^ 2 * A ^ 100 ≤ Q * (A ^ 2000 * poly) * r ^ 2 / 4 / 2 := by
  have hA0 : 0 ≤ A := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hX : 0 ≤ poly * r ^ 2 := mul_nonneg hpoly (sq_nonneg r)
  have h1 : 8 * P * A ^ 100 ≤ Q * A ^ 100 :=
    mul_le_mul_of_nonneg_right hQ (pow_nonneg hA0 _)
  have h2 : A ^ 100 ≤ A ^ 2000 := pow_le_pow_right₀ hA (by norm_num)
  have h3 : Q * A ^ 100 ≤ Q * A ^ 2000 := mul_le_mul_of_nonneg_left h2 hQ0
  have h4 : P * A ^ 100 ≤ Q * A ^ 2000 / 8 := by linarith
  calc P * poly * r ^ 2 * A ^ 100 = (poly * r ^ 2) * (P * A ^ 100) := by ring
    _ ≤ (poly * r ^ 2) * (Q * A ^ 2000 / 8) := mul_le_mul_of_nonneg_left h4 hX
    _ = Q * (A ^ 2000 * poly) * r ^ 2 / 4 / 2 := by ring

private theorem pay_E_real (P Q M β A r poly F : ℝ)
    (hP : 0 ≤ P) (hQ : 64 * P ≤ Q) (hA : 1 ≤ A) (hr : 0 < r) (hpoly : 0 ≤ poly)
    (hF : 1 ≤ F) (hβ : 1 ≤ β ^ 2) (hid : M * r ^ 3 = β ^ 2 * A) :
    P * poly * A ^ 250 / M ≤ Q * (A ^ 2000 * poly) * (r ^ 3 * A * F) / 32 / 2 := by
  have hA0 : 0 ≤ A := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have hMr : 0 < M * r ^ 3 := by
    rw [hid]
    exact mul_pos (by linarith) (by linarith)
  have hMpos : 0 < M := by nlinarith [hMr, hr3]
  rw [div_le_iff₀ hMpos]
  have key : Q * (A ^ 2000 * poly) * (r ^ 3 * A * F) / 32 / 2 * M
      = Q * (A ^ 2000 * poly) * A * F * (M * r ^ 3) / 64 := by ring
  rw [key, hid]
  have h1 : 64 * P * A ^ 250 ≤ Q * A ^ 250 :=
    mul_le_mul_of_nonneg_right hQ (pow_nonneg hA0 _)
  have h2 : A ^ 250 ≤ A ^ 2002 := pow_le_pow_right₀ hA (by norm_num)
  have h3 : Q * A ^ 250 ≤ Q * A ^ 2002 := mul_le_mul_of_nonneg_left h2 hQ0
  have hFβ : 1 ≤ F * β ^ 2 := one_le_mul_of_one_le_of_one_le hF hβ
  have h4 : Q * A ^ 2002 ≤ Q * A ^ 2002 * (F * β ^ 2) :=
    le_mul_of_one_le_right (mul_nonneg hQ0 (pow_nonneg hA0 _)) hFβ
  have h5 : P * A ^ 250 ≤ Q * A ^ 2002 * (F * β ^ 2) / 64 := by linarith
  calc P * poly * A ^ 250 = poly * (P * A ^ 250) := by ring
    _ ≤ poly * (Q * A ^ 2002 * (F * β ^ 2) / 64) := mul_le_mul_of_nonneg_left h5 hpoly
    _ = Q * (A ^ 2000 * poly) * A * F * (β ^ 2 * A) / 64 := by ring

public theorem ShortShiftPay : SKSharp.ShortShiftPayStatement := by
  unfold SKSharp.ShortShiftPayStatement SKSharp.ShortThen
  intro hD Z _ s a
  filter_upwards [eventually_ge_atTop (2 ^ (a + 1) + a + 6)] with k hk
  refine Filter.Eventually.of_forall (fun n x hkA u _ f w _ hP => ?_)
  obtain ⟨hS0, hH0'⟩ := hP
  have hS : u.SplitRows f w := hS0
  have hH : u.Held f w a := hH0'
  obtain ⟨d⟩ := hD (u.len w)
  show u.SplitZero f w k

  have h1' : 2 ^ (a + 1) ≤ 2 ^ (a + 1) + a := Nat.le_add_right _ _
  have h2' : 2 ^ (a + 1) + a ≤ 2 ^ (a + 1) + a + 6 := Nat.le_add_right _ _
  have h2k : 2 ^ (a + 1) ≤ k := h1'.trans (h2'.trans hk)
  have hka : a + 6 ≤ k :=
    (Nat.add_le_add_right (Nat.le_add_left a (2 ^ (a + 1))) 6).trans hk
  have hk2 : (2:ℝ) ^ (a + 1) ≤ (k:ℝ) := by exact_mod_cast h2k

  have hNpos : 0 < x.D.N := x.D.positiveSize
  have hr : 0 < x.r := SKSharp.radius_pos hNpos
  have hr0 : 0 ≤ x.r := hr.le
  have hA1 : 1 ≤ x.A := x.one
  have hβ : 1 < x.D.β := by
    show 1 < x.O.β
    rw [x.time.2.1]
    exact s.beta
  have hβ2 : 1 ≤ x.D.β ^ 2 := one_le_pow₀ hβ.le
  have hρA : x.D.ρ = x.A * x.r ^ 2 := by
    have hne : x.r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    have h1 : x.A * x.r ^ 2 = x.D.ρ := div_mul_cancel₀ _ hne
    exact h1.symm
  have hNr : ((x.D.N : ℕ) : ℝ)⁻¹ = x.r ^ 5 := (SKSharp.radius_five x.D.N).symm
  have hNne : ((x.D.N : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNpos).ne'
  have hN5 : ((x.D.N : ℕ) : ℝ) * x.r ^ 5 = 1 := by
    rw [← hNr]
    exact mul_inv_cancel₀ hNne
  have hid : x.M * x.r ^ 3 = x.D.β ^ 2 * x.A := by
    have hM : x.M = ((x.D.N : ℕ) : ℝ) * (x.D.β ^ 2 * x.D.ρ) := rfl
    rw [hM, hρA]
    linear_combination (x.D.β ^ 2 * x.A) * hN5
  have hpoly : 0 ≤ SKSharp.UpperFlank.shortPolynomial u.j := by
    unfold SKSharp.UpperFlank.shortPolynomial
    positivity
  have hD1 : 1 ≤ SKSharp.UpperFlank.shortDyadic u.j := by
    unfold SKSharp.UpperFlank.shortDyadic
    exact one_le_pow₀ (by norm_num)
  have hF : 1 ≤ SKSharp.UpperFlank.shortDyadic u.j ^ 2 := one_le_pow₀ hD1
  have hP0 : (0:ℝ) ≤ (2:ℝ) ^ (a * (w.length + 1) ^ 2) := by positivity
  have hH0 : 0 ≤ x.H := by
    show 0 ≤ x.r * x.A ^ (1/250:ℝ)
    exact mul_nonneg hr0 (Real.rpow_nonneg (by linarith) _)
  have hW0 : 0 ≤ x.W := by
    show 0 ≤ x.r * x.A ^ (89/100:ℝ)
    exact mul_nonneg hr0 (Real.rpow_nonneg (by linarith) _)
  have hΘ : 0 ≤ u.Θ := by
    unfold SKSharp.ShortRun.Θ
    split_ifs
    · exact hH0
    · exact zero_le_one
  have hSu : 0 ≤ u.S := by
    unfold SKSharp.ShortRun.S
    split_ifs
    · exact mul_nonneg hH0 hW0
    · exact hH0
    · exact hW0
  refine ⟨u.shiftE f w d, u.shiftL f w d, hS d,
    ⟨(hH d).1.1, (hH d).1.2.trans ?_⟩, ⟨(hH d).2.1, (hH d).2.2.trans ?_⟩⟩
  ·
    have hpre := pay_E_real ((2:ℝ) ^ (a * (w.length + 1) ^ 2))
      ((2:ℝ) ^ (k * (w.length + 1) ^ 2)) x.M x.D.β x.A x.r
      (SKSharp.UpperFlank.shortPolynomial u.j) (SKSharp.UpperFlank.shortDyadic u.j ^ 2)
      hP0 (pay_gap a k w.length hka) hA1 hr hpoly hF hβ2 hid
    unfold SKSharp.ShortRun.unscaled SKSharp.ShortRun.Dm SKSharp.ShortRun.E
      SKSharp.UpperFlank.shortEnvelope SKSharp.Sides.price
    exact hpre
  ·
    unfold SKSharp.ShortRun.sweepRate SKSharp.ShortRun.scaled SKSharp.Sides.price
    dsimp only
    split_ifs with hm
    · have e : (2:ℝ) ^ (a * (w.length + 1) ^ 2) = 2 ^ a := by
        rw [hm]
        norm_num
      have hPk : 2 * (2:ℝ) ^ (a * (w.length + 1) ^ 2) ≤ (k:ℝ) := by
        rw [e, ← pow_succ']
        exact hk2
      exact pay_zero_real ((2:ℝ) ^ (a * (w.length + 1) ^ 2))
        (SKSharp.UpperFlank.shortPolynomial u.j) u.Θ x.r x.A u.S (k:ℝ)
        hP0 hPk hA1 hpoly hΘ hr0 hSu
    · exact pay_pos_real ((2:ℝ) ^ (a * (w.length + 1) ^ 2))
        ((2:ℝ) ^ (k * (w.length + 1) ^ 2))
        (SKSharp.UpperFlank.shortPolynomial u.j) x.r x.A hP0
        (by linarith [pay_gap a k w.length hka]) hA1 hpoly

end SKSharp.Short.Proofs
