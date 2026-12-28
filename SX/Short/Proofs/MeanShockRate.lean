module
public import SX.Short.Statements.Mean

namespace SKSharp.Short.Proofs

open SKSharp SKSharp.UpperFlank SKUpper MeasureTheory

private lemma shock_algebra (a l v M A P r β : ℝ) (hv : v ≠ 0) (hA : A ≠ 0)
    (hr : r ≠ 0) (hβ : β ≠ 0) (hM : M = β ^ 2 * A / r ^ 3) :
    a * v * (l * (P * A) / (M * v)) = a * l * (P * r ^ 3 / β ^ 2) := by
  subst hM
  field_simp

private lemma rpow_split (A : ℝ) (hA : 0 < A) :
    A ^ (1 / 10 : ℝ) = A ^ (-(9 / 10 : ℝ)) * A := by
  rw [show (1 / 10 : ℝ) = -(9 / 10) + 1 by norm_num, Real.rpow_add hA, Real.rpow_one]

private lemma rpow_drop (A : ℝ) (hA : 1 ≤ A) :
    A ^ (-(9 / 10 : ℝ)) ≤ A ^ (-(7 / 1000 : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le hA (by norm_num)

private lemma shock_bound {s : ShortScope} {n : ℕ} (x : ShortCase s n) (a l : ℕ) :
    (a : ℝ) * x.v * x.shock l ≤ (a : ℝ) * l * (x.r ^ 3 * x.A ^ (-(7 / 1000 : ℝ))) := by
  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := lt_of_lt_of_le one_pos hA1
  have hvpos : 0 < x.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) x.high
  have hv : x.v ≠ 0 := hvpos.ne'
  have hβ1 : 1 ≤ x.D.β := by
    have h1 : x.D.β = s.β := x.time.2.1
    linarith [s.beta]
  have hβ0 : x.D.β ≠ 0 := by
    have : (0 : ℝ) < x.D.β := lt_of_lt_of_le one_pos hβ1
    exact this.ne'
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hM : x.M = x.D.β ^ 2 * x.A / x.r ^ 3 := physical_clockMass x.D.positiveSize rfl
  have hsplit := rpow_split x.A hA0
  have hdrop := rpow_drop x.A hA1
  have hid : (a : ℝ) * x.v * x.shock l
      = (a : ℝ) * l * (x.A ^ (-(9 / 10 : ℝ)) * x.r ^ 3 / x.D.β ^ 2) := by
    unfold ShortCase.shock
    rw [hsplit]
    exact shock_algebra (a : ℝ) (l : ℝ) x.v x.M x.A (x.A ^ (-(9 / 10 : ℝ))) x.r x.D.β
      hv hA0.ne' hr.ne' hβ0 hM
  rw [hid]
  have hb2 : 1 ≤ x.D.β ^ 2 := by nlinarith
  have hPpos : 0 ≤ x.A ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hA0.le _
  have hr3 : 0 ≤ x.r ^ 3 := pow_nonneg hr.le 3
  have ha : (0 : ℝ) ≤ (a : ℝ) * l := by positivity
  apply mul_le_mul_of_nonneg_left _ ha
  have h1 : x.A ^ (-(9 / 10 : ℝ)) * x.r ^ 3 / x.D.β ^ 2 ≤ x.A ^ (-(9 / 10 : ℝ)) * x.r ^ 3 :=
    div_le_self (mul_nonneg hPpos hr3) hb2
  have h2 : x.r ^ 3 * x.A ^ (-(9 / 10 : ℝ)) ≤ x.r ^ 3 * x.A ^ (-(7 / 1000 : ℝ)) :=
    mul_le_mul_of_nonneg_left hdrop hr3
  linarith

public theorem MeanShockRate : SKSharp.Mean.ShockRateStatement := by
  intro s a l
  rw [Filter.eventually_atTop]
  refine ⟨a * l + 1, fun k hk n x y => ?_⟩
  unfold SKSharp.Mean.quadCap
  have hk2 : (a : ℝ) * l + 1 ≤ k := by
    have h := (Nat.cast_le (α := ℝ)).mpr hk
    push_cast at h
    exact h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hal0 : (0 : ℝ) ≤ (a : ℝ) * l := by positivity
  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := lt_of_lt_of_le one_pos hA1
  have hr : 0 < x.r := radius_pos x.D.positiveSize

  have hI : 0 ≤ integratedVariance x.D y.μ := by
    unfold integratedVariance
    exact integral_nonneg fun q => integral_nonneg fun z => sq_nonneg _
  have hX : 0 ≤ y.b * integratedVariance x.D y.μ := mul_nonneg y.caps.lower hI

  have hE1 : 0 ≤ x.r ^ 3 * x.A ^ (-(7 / 1000 : ℝ)) :=
    mul_nonneg (pow_nonneg hr.le 3) (Real.rpow_nonneg hA0.le _)
  have hE2 : 0 ≤ x.r ^ 3 * x.A ^ (-(10 : ℝ)) * ((2 : ℝ) ^ y.j) ^ 2 :=
    mul_nonneg (mul_nonneg (pow_nonneg hr.le 3) (Real.rpow_nonneg hA0.le _)) (sq_nonneg _)
  have hEdef : earlyMeanScale x.D true y.j
      = x.r ^ 3 * x.A ^ (-(7 / 1000 : ℝ)) + x.r ^ 3 * x.A ^ (-(10 : ℝ)) * ((2 : ℝ) ^ y.j) ^ 2 := by
    unfold earlyMeanScale
    rfl
  have hEge : x.r ^ 3 * x.A ^ (-(7 / 1000 : ℝ)) ≤ earlyMeanScale x.D true y.j := by
    rw [hEdef]; linarith
  have hE0 : 0 ≤ earlyMeanScale x.D true y.j := le_trans hE1 hEge

  have hL : 1 ≤ earlyMeanLog x.D true y.j 200 := by
    have : earlyMeanLog x.D true y.j 200 = (1 + (y.j : ℝ)) ^ (200 : ℝ) := rfl
    rw [this]
    exact Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)

  have hS : 0 ≤ shortSeedConstant (4 * k) k := by
    unfold shortSeedConstant
    positivity
  have hCk : (k : ℝ) ≤ shortMeanC k := by
    unfold shortMeanC
    linarith
  have hC0 : 0 ≤ shortMeanC k := le_trans hk0 hCk
  have hC1 : 1 ≤ shortMeanC k := by linarith
  have hS2 : 0 ≤ y.b * integratedVariance x.D y.μ + earlyMeanScale x.D true y.j :=
    add_nonneg hX hE0
  have hsh := shock_bound x a l
  have hal : (a : ℝ) * l * (x.r ^ 3 * x.A ^ (-(7 / 1000 : ℝ)))
      ≤ (k : ℝ) * (x.r ^ 3 * x.A ^ (-(7 / 1000 : ℝ))) :=
    mul_le_mul_of_nonneg_right (by linarith) hE1
  have hkE : (k : ℝ) * (x.r ^ 3 * x.A ^ (-(7 / 1000 : ℝ)))
      ≤ (k : ℝ) * earlyMeanScale x.D true y.j :=
    mul_le_mul_of_nonneg_left hEge hk0
  have hCE : (k : ℝ) * earlyMeanScale x.D true y.j
      ≤ shortMeanC k * earlyMeanScale x.D true y.j :=
    mul_le_mul_of_nonneg_right hCk hE0
  have hsum : y.b * integratedVariance x.D y.μ + shortMeanC k * earlyMeanScale x.D true y.j
      ≤ shortMeanC k * (y.b * integratedVariance x.D y.μ + earlyMeanScale x.D true y.j) := by
    nlinarith [mul_le_mul_of_nonneg_right hC1 hX]
  have hmono : shortMeanC k * (y.b * integratedVariance x.D y.μ + earlyMeanScale x.D true y.j)
      ≤ shortMeanC k * earlyMeanLog x.D true y.j 200 *
        (y.b * integratedVariance x.D y.μ + earlyMeanScale x.D true y.j) := by
    nlinarith [mul_nonneg (mul_nonneg hC0 hS2) (sub_nonneg.2 hL)]
  linarith [hsh, hal, hkE, hCE, hsum, hmono]

end SKSharp.Short.Proofs
