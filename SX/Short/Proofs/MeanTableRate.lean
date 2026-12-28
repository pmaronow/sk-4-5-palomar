module
public import SX.Short.Statements.MeanHigh
public import UWindowScale

namespace SKSharp.Short.Proofs

private theorem real_bound (β r A M k : ℝ) (hβ : 1 ≤ β^2) (hk : 0 ≤ k)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hA : 1 ≤ A) (hAc : A ≤ r^(-(7/20:ℝ)))
    (hM : M = β^2*A/r^3) :
    8*(k*A^(1/100:ℝ)/M) + 36*k*r^12/(r*A^(-(1/3:ℝ))) +
      (1+9*k)*(r*A^(-(1/3:ℝ)))*(4*(k*(r*A^(-(1/3:ℝ)))^2)) ≤
    (8*k+36*k+4*k*(1+9*k)) * (r^3*A^(-(1/20:ℝ))) := by
  have hA0 : 0 < A := by linarith
  have hβ0 : 0 < β^2 := by linarith
  have hM0 : 0 < M := by
    rw [hM]; exact div_pos (mul_pos hβ0 hA0) (pow_pos hr0 3)
  have hr3 : 0 ≤ r^3 := pow_nonneg hr0.le 3
  have he0 : 0 ≤ A^(-(1/20:ℝ)) := Real.rpow_nonneg hA0.le _
  have hg0 : A^(-(1/3:ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hA0 _).ne'

  have hAe : A^(19/20:ℝ) = A * A^(-(1/20:ℝ)) := by
    have h := Real.rpow_add hA0 (1:ℝ) (-(1/20:ℝ))
    rw [Real.rpow_one] at h
    rw [← h]; norm_num
  have hA1 : A^(1/100:ℝ) ≤ A^(19/20:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hMr : M * r^3 = β^2 * A := by
    rw [hM]; exact div_mul_cancel₀ _ (pow_pos hr0 3).ne'
  have hT1 : A^(1/100:ℝ) ≤ r^3 * A^(-(1/20:ℝ)) * M := by
    have hMe : r^3 * A^(-(1/20:ℝ)) * M = β^2 * (A * A^(-(1/20:ℝ))) := by
      calc r^3 * A^(-(1/20:ℝ)) * M = A^(-(1/20:ℝ)) * (M * r^3) := by ring
        _ = β^2 * (A * A^(-(1/20:ℝ))) := by rw [hMr]; ring
    rw [hMe]
    calc A^(1/100:ℝ) ≤ A^(19/20:ℝ) := hA1
      _ = A * A^(-(1/20:ℝ)) := hAe
      _ ≤ β^2 * (A * A^(-(1/20:ℝ))) := le_mul_of_one_le_left (mul_nonneg hA0.le he0) hβ
  have hB1 : k*A^(1/100:ℝ)/M ≤ k*(r^3*A^(-(1/20:ℝ))) := by
    rw [div_le_iff₀ hM0]
    have := mul_le_mul_of_nonneg_left hT1 hk
    linarith

  have hgu : A^(-(1/3:ℝ)) * A^(1/3:ℝ) = 1 := by
    rw [← Real.rpow_add hA0]; norm_num
  have h36 : 0 ≤ 36*k := by linarith
  have hstar : 36*k*r^12/(r*A^(-(1/3:ℝ))) = 36*k*(r^11*A^(1/3:ℝ)) := by
    rw [div_eq_iff (mul_ne_zero hr0.ne' hg0)]
    linear_combination (-(36*k*r^12)) * hgu
  have hH : r^8 * A^(23/60:ℝ) ≤ 1 := by
    have h1 : A^(23/60:ℝ) ≤ (r^(-(7/20:ℝ)))^(23/60:ℝ) :=
      Real.rpow_le_rpow hA0.le hAc (by norm_num)
    have h2 : (r^(-(7/20:ℝ)))^(23/60:ℝ) = r^(-(161/1200:ℝ)) := by
      rw [← Real.rpow_mul hr0.le]; norm_num
    have h3 : r^8 * r^(-(161/1200:ℝ)) ≤ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
      exact Real.rpow_le_one hr0.le hr1 (by norm_num)
    rw [h2] at h1
    exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0.le 8)).trans h3
  have hK2 : r^11 * A^(1/3:ℝ) ≤ r^3 * A^(-(1/20:ℝ)) := by
    have hE : A^(1/3:ℝ) = A^(23/60:ℝ) * A^(-(1/20:ℝ)) := by
      rw [← Real.rpow_add hA0]; norm_num
    rw [hE]
    have hrw : r^11 * (A^(23/60:ℝ) * A^(-(1/20:ℝ))) =
        (r^3 * A^(-(1/20:ℝ))) * (r^8 * A^(23/60:ℝ)) := by ring
    rw [hrw]
    exact mul_le_of_le_one_right (mul_nonneg hr3 he0) hH

  have hg3 : (A^(-(1/3:ℝ)))^3 ≤ A^(-(1/20:ℝ)) := by
    have h1 : (A^(-(1/3:ℝ)))^3 = A^(-(1:ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; norm_num
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have h19 : 0 ≤ 1 + 9*k := by linarith
  have hT3 : (4*k*(1+9*k)*r^3) * (A^(-(1/3:ℝ)))^3 ≤ (4*k*(1+9*k)*r^3) * A^(-(1/20:ℝ)) :=
    mul_le_mul_of_nonneg_left hg3 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk) h19) hr3)
  have hK2' : 36*k*(r^11*A^(1/3:ℝ)) ≤ 36*k*(r^3*A^(-(1/20:ℝ))) :=
    mul_le_mul_of_nonneg_left hK2 h36
  rw [hstar]
  linarith [hB1, hK2', hT3]

private theorem table_bound {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    (u k : ℕ) :
    SKSharp.Mean.tableCap x u k ≤
      ((1+s.β^2)^4 * (2:ℝ)^u * (2:ℝ)^u * (8*(k:ℝ)+36*k+4*k*(1+9*k))) *
        (x.r^3 * x.A^(-(1/20:ℝ))) := by
  have htime := x.time
  unfold SKUpper.AtTimeSumNode at htime
  obtain ⟨hON, hβO, -, -⟩ := htime
  have hpos : 0 < n := by have := x.size; omega
  have hN : x.D.N = n := hON
  have hβD : x.D.β = s.β := hβO
  have hr0 : 0 < x.r := by
    show 0 < SKSharp.radius x.D.N
    rw [hN]; exact SKSharp.radius_pos hpos
  have hr1 : x.r ≤ 1 := by
    show SKSharp.radius x.D.N ≤ 1
    rw [hN]; exact SKSharp.radius_le hpos
  have hA : 1 ≤ x.A := x.one
  have hAc : x.A ≤ x.r^(-(7/20:ℝ)) := by
    have hc := x.cap
    rw [hON] at hc
    unfold SKSharp.ShortCase.A SKSharp.ShortCase.r
    rw [hN]
    exact hc
  have hM : x.M = x.D.β^2 * x.A / x.r^3 := by
    have h := SKSharp.UpperFlank.physical_clockMass (D := x.D) hpos hN
    unfold SKSharp.ShortCase.M SKSharp.ShortCase.A SKSharp.ShortCase.r
    rw [h, hN]
  have hβ2 : 1 ≤ x.D.β^2 := by
    rw [hβD]; nlinarith [s.beta]
  have key := real_bound x.D.β x.r x.A x.M (k:ℝ) hβ2 (Nat.cast_nonneg k) hr0 hr1 hA hAc hM
  have hbr : 8*((k:ℝ)*x.A^(1/100:ℝ)/x.M) + 36*k*x.r^12/x.star +
      (1+9*k)*x.star*(4*((k:ℝ)*x.star^2)) ≤
      (8*k+36*k+4*k*(1+9*k)) * (x.r^3*x.A^(-(1/20:ℝ))) := key
  have hT : SKSharp.Mean.tableCap x u k =
      (1+s.β^2)^4 * (2:ℝ)^u * ((2:ℝ)^u * (8*((k:ℝ)*x.A^(1/100:ℝ)/x.M) +
        36*k*x.r^12/x.star + (1+9*k)*x.star*(4*((k:ℝ)*x.star^2)))) := rfl
  rw [hT]
  have hpre : 0 ≤ (1+s.β^2)^4 * (2:ℝ)^u := by positivity
  have h2u : 0 ≤ (2:ℝ)^u := by positivity
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr h2u) hpre).trans_eq (by ring)

private theorem Y_nonneg {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    0 ≤ x.r^3 * x.A^(-(1/20:ℝ)) := by
  have hr : 0 ≤ x.r := by
    show 0 ≤ SKSharp.radius x.D.N
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact mul_nonneg (pow_nonneg hr 3) (Real.rpow_nonneg (zero_le_one.trans x.one) _)

public theorem MeanTableRate : SKSharp.Mean.TableRateStatement := by
  unfold SKSharp.Mean.TableRateStatement
  intro s u k
  rw [Filter.eventually_atTop]
  refine ⟨⌈(1+s.β^2)^4 * (2:ℝ)^u * (2:ℝ)^u * (8*(k:ℝ)+36*k+4*k*(1+9*k))⌉₊,
    fun l hl n x => ?_⟩
  have hK : (1+s.β^2)^4 * (2:ℝ)^u * (2:ℝ)^u * (8*(k:ℝ)+36*k+4*k*(1+9*k)) ≤ (l:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 hl)
  have hmul := mul_le_mul_of_nonneg_right hK (Y_nonneg x)
  refine (table_bound x u k).trans ?_
  show _ ≤ (l:ℝ) * x.r^3 * x.A^(-(1/20:ℝ))
  exact hmul.trans_eq (by ring)

end SKSharp.Short.Proofs
