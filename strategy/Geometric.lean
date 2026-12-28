module
public import Mathlib

@[expose] public section

namespace SKSharp
noncomputable section

theorem geometricSteps (f : ℝ → ℝ) {h q P : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1) (hp : 0 ≤ P)
    (step : ∀ j : ℕ, 2^j*h < 1 →
      f (min 1 (2^(j+1)*h)) - f (2^j*h) ≤ P*q^j) :
    f 1 - f h ≤ P / (1-q) := by
  let a (j : ℕ) := min 1 (2^j*h)
  have da (j : ℕ) : f (a (j+1)) - f (a j) ≤ P*q^j := by
    unfold a
    by_cases hj : 2^j*h < 1
    · rw [min_eq_right hj.le]
      exact step j hj
    · have hx := le_of_not_gt hj
      rw [min_eq_left hx, min_eq_left (hx.trans (by
        rw [pow_succ]
        linarith))]
      simpa only [sub_self] using mul_nonneg hp (pow_nonneg hq j)
  have hden := sub_pos.mpr hq1
  have bound (n : ℕ) : (1-q)*(f (a n)-f h) ≤ P*(1-q^n) := by
    induction n with
    | zero => simp [a, min_eq_right hh1]
    | succ n ih =>
      rw [pow_succ]
      linarith only [ih, mul_le_mul_of_nonneg_left (da n) hden.le]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1/h) (by norm_num : (1:ℝ) < 2)
  have han : a n = 1 := min_eq_left ((div_lt_iff₀ hh).mp hn).le
  have hlast := bound n
  rw [han] at hlast
  exact (le_div_iff₀' hden).mpr
    (hlast.trans (mul_le_of_le_one_right hp (sub_le_self _ (pow_nonneg hq _))))

theorem powerSteps (f : ℝ → ℝ) {h ε P : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hε : 0 < ε) (hp : 0 ≤ P)
    (step : ∀ x, h ≤ x → x < 1 →
      f (min 1 (2*x)) - f x ≤ P*(x/h)^(-ε)) :
    f 1 - f h ≤ P / (1 - (2:ℝ)^(-ε)) := by
  apply geometricSteps f hh hh1 (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hε)) hp
  intro j hj
  have hlo := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))
  have hs := step _ hlo hj
  rwa [mul_div_cancel_right₀ _ hh.ne', ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (j : ℝ), Real.rpow_mul_natCast (by norm_num),
      show 2 * (2^j*h) = 2^(j+1)*h by ring] at hs

end
end SKSharp
