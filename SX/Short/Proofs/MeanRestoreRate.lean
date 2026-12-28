module
public import SX.Short.Statements.MeanRest

namespace SKSharp.Short.Proofs

private theorem one_le_rpow_mul_twenty (A : ℝ) (hA : 1 ≤ A) :
    1 ≤ A ^ (-(1/20:ℝ)) * A := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have h : A ^ (-(1/20:ℝ)) * A = A ^ (19/20:ℝ) := by
    rw [← Real.rpow_add_one hA0.ne']
    norm_num
  rw [h]
  exact Real.one_le_rpow hA (by norm_num)

private theorem restore_le {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) (a : ℕ) :
    0 ≤ SKSharp.Mean.restoreCap x a ∧
      SKSharp.Mean.restoreCap x a ≤ (2:ℝ)^a * (9000 + s.β^2) * (x.r^3 * x.A^(-(1/20:ℝ))) := by
  have hr0 : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hr1 : x.r ≤ 1 := SKSharp.radius_le x.D.positiveSize
  have hA : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := zero_lt_one.trans_le hA
  have hβ1 : 1 ≤ s.β := s.beta.le
  have hβ2 : 1 ≤ s.β^2 := by nlinarith
  have hβD : x.D.β = s.β := x.time.2.1
  have hNn : x.D.N = n := x.time.1

  have hr_eq : x.r = SKSharp.radius n := congrArg SKSharp.radius hNn
  have hcap : x.A ≤ x.r ^ (-(7/20:ℝ)) := by
    rw [hr_eq]
    exact x.cap
  have hrp : 0 < x.r ^ (7/20:ℝ) := Real.rpow_pos_of_pos hr0 _
  have hprod : x.r ^ (7/20:ℝ) * x.r ^ (-(7/20:ℝ)) = 1 := by
    rw [← Real.rpow_add hr0]
    norm_num
  have hAr : x.A * x.r ^ (7/20:ℝ) ≤ 1 := by
    calc x.A * x.r ^ (7/20:ℝ) ≤ x.r ^ (-(7/20:ℝ)) * x.r ^ (7/20:ℝ) :=
          mul_le_mul_of_nonneg_right hcap hrp.le
      _ = x.r ^ (7/20:ℝ) * x.r ^ (-(7/20:ℝ)) := mul_comm _ _
      _ = 1 := hprod
  have hr2 : x.r ^ (2:ℝ) ≤ x.r ^ (7/20:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num)
  have hr2' : x.r ^ 2 ≤ x.r ^ (7/20:ℝ) := by
    have h := hr2
    rw [Real.rpow_two] at h
    exact h
  have hA2 : x.A * x.r ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hr2' hA0.le).trans hAr
  have hkeyA : x.A * x.r ^ 5 ≤ x.r ^ 3 := by
    calc x.A * x.r ^ 5 = x.r ^ 3 * (x.A * x.r ^ 2) := by ring
      _ ≤ x.r ^ 3 * 1 := mul_le_mul_of_nonneg_left hA2 (pow_nonneg hr0.le 3)
      _ = x.r ^ 3 := mul_one _
  have hr19 : x.r ^ 19 ≤ x.r ^ 5 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
  have hV : x.r ^ 19 * x.A ≤ x.r ^ 3 := by
    calc x.r ^ 19 * x.A ≤ x.r ^ 5 * x.A := mul_le_mul_of_nonneg_right hr19 hA0.le
      _ = x.A * x.r ^ 5 := mul_comm _ _
      _ ≤ x.r ^ 3 := hkeyA

  have hNr : s.β^2 / (x.D.N:ℝ) = s.β^2 * x.r^5 := by
    have h5 : x.r ^ 5 = (x.D.N:ℝ)⁻¹ := SKSharp.radius_five x.D.N
    rw [h5, div_eq_mul_inv]

  have hM : x.M = s.β^2 * x.A / x.r^3 := by
    rw [show x.M = x.D.β^2 * x.A / x.r^3 from
      SKSharp.UpperFlank.physical_clockMass (D := x.D) x.D.positiveSize rfl, hβD]
  have hrne : x.r ≠ 0 := hr0.ne'
  have hMnn : 0 < x.M := by
    rw [hM]
    exact div_pos (mul_pos (pow_pos (zero_lt_one.trans_le hβ1) 2) hA0) (pow_pos hr0 3)
  have hcancel : x.r^3 * (s.β^2 * x.A / x.r^3) = s.β^2 * x.A := by
    field_simp
  have ht0 : 0 ≤ x.r ^ (11/400:ℝ) := Real.rpow_nonneg hr0.le _
  have ht1 : x.r ^ (11/400:ℝ) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
  have hU : x.r ^ (11/400:ℝ) / x.M * x.A ≤ x.r ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hMnn, hM, hcancel]
    nlinarith [mul_le_mul_of_nonneg_right ht1 hA0.le, mul_le_mul_of_nonneg_right hβ2 hA0.le]
  have hUnn : 0 ≤ x.r ^ (11/400:ℝ) / x.M := div_nonneg ht0 hMnn.le
  have hVnn : 0 ≤ x.r ^ 19 := pow_nonneg hr0.le _
  have hWnn : 0 ≤ s.β^2 * x.r^5 := mul_nonneg (sq_nonneg _) (pow_nonneg hr0.le _)
  have hF : SKSharp.Heat.Sites.frameFactor 3 = 900 := by
    unfold SKSharp.Heat.Sites.frameFactor
    norm_num
  have hR : SKSharp.Mean.restoreCap x a = (2:ℝ)^a *
      (5 * (900 * (x.r ^ (11/400:ℝ) / x.M + x.r ^ 19)) + s.β^2 * x.r^5) := by
    unfold SKSharp.Mean.restoreCap SKSharp.Mean.fifthCap
    rw [hF, hNr]
  rw [hR]
  have hP : (0:ℝ) ≤ (2:ℝ)^a := by positivity
  constructor
  · exact mul_nonneg hP (add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (add_nonneg hUnn hVnn))) hWnn)
  · have hin : (5 * (900 * (x.r ^ (11/400:ℝ) / x.M + x.r ^ 19)) + s.β^2 * x.r^5) * x.A
        ≤ (9000 + s.β^2) * x.r^3 := by
      nlinarith [hU, hV, mul_le_mul_of_nonneg_left hkeyA (sq_nonneg s.β)]
    have hRA : (2:ℝ)^a *
        (5 * (900 * (x.r ^ (11/400:ℝ) / x.M + x.r ^ 19)) + s.β^2 * x.r^5) * x.A
        ≤ (2:ℝ)^a * (9000 + s.β^2) * x.r^3 := by
      calc (2:ℝ)^a *
            (5 * (900 * (x.r ^ (11/400:ℝ) / x.M + x.r ^ 19)) + s.β^2 * x.r^5) * x.A
          = (2:ℝ)^a * ((5 * (900 * (x.r ^ (11/400:ℝ) / x.M + x.r ^ 19)) + s.β^2 * x.r^5) * x.A) := by
            ring
        _ ≤ (2:ℝ)^a * ((9000 + s.β^2) * x.r^3) := mul_le_mul_of_nonneg_left hin hP
        _ = (2:ℝ)^a * (9000 + s.β^2) * x.r^3 := by ring
    have hX : 0 ≤ x.r^3 * x.A^(-(1/20:ℝ)) :=
      mul_nonneg (pow_nonneg hr0.le 3) (Real.rpow_nonneg hA0.le _)
    have hK : 0 ≤ (2:ℝ)^a * (9000 + s.β^2) * x.r^3 :=
      mul_nonneg (mul_nonneg hP (by positivity)) (pow_nonneg hr0.le 3)
    have hc := one_le_rpow_mul_twenty x.A hA
    refine le_of_mul_le_mul_right ?_ hA0
    calc (2:ℝ)^a * (5 * (900 * (x.r ^ (11/400:ℝ) / x.M + x.r ^ 19)) + s.β^2 * x.r^5) * x.A
        ≤ (2:ℝ)^a * (9000 + s.β^2) * x.r^3 := hRA
      _ = (2:ℝ)^a * (9000 + s.β^2) * x.r^3 * 1 := (mul_one _).symm
      _ ≤ (2:ℝ)^a * (9000 + s.β^2) * x.r^3 * (x.A^(-(1/20:ℝ)) * x.A) :=
          mul_le_mul_of_nonneg_left hc hK
      _ = (2:ℝ)^a * (9000 + s.β^2) * (x.r^3 * x.A^(-(1/20:ℝ))) * x.A := by ring

public theorem MeanRestoreRate : SKSharp.Mean.RestoreRateStatement := by
  unfold SKSharp.Mean.RestoreRateStatement
  intro s a
  refine Filter.eventually_atTop.2 ⟨⌈(2:ℝ)^a * (9000 + s.β^2)⌉₊, fun k hk => ?_⟩
  intro n x
  obtain ⟨h0, h1⟩ := restore_le x a
  have hK : (2:ℝ)^a * (9000 + s.β^2) ≤ (k:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hX : 0 ≤ x.r^3 * x.A^(-(1/20:ℝ)) :=
    mul_nonneg (pow_nonneg (SKSharp.radius_pos x.D.positiveSize).le 3)
      (Real.rpow_nonneg (zero_lt_one.trans_le x.one).le _)
  refine ⟨h0, h1.trans ?_⟩
  show (2:ℝ)^a * (9000 + s.β^2) * (x.r^3 * x.A^(-(1/20:ℝ)))
      ≤ (k:ℝ) * x.r^3 * x.A^(-(1/20:ℝ))
  calc (2:ℝ)^a * (9000 + s.β^2) * (x.r^3 * x.A^(-(1/20:ℝ)))
      ≤ (k:ℝ) * (x.r^3 * x.A^(-(1/20:ℝ))) := mul_le_mul_of_nonneg_right hK hX
    _ = (k:ℝ) * x.r^3 * x.A^(-(1/20:ℝ)) := by ring

end SKSharp.Short.Proofs
