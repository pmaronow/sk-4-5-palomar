module
public import Power

@[expose] public section

namespace SKSharp.Delay
noncomputable section

def cost (n : ℕ) (x y : ℝ) :=
  ((n:ℝ)+1)*x^(n+2) - (n+2)*y*x^(n+1) + y^(n+2)

variable {x y : ℝ}

private lemma lower (n : ℕ) (_hx : 0 ≤ x) (h : y ≤ x) (hy : 0 ≤ y) :
    (x-y)^2*x^n ≤ (x-y)*(x^(n+1)-y^(n+1)) := by
  rw [sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h)
  rw [pow_succ,pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy h n) hy]

lemma cost_lower (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-y)^2*(max x y)^n ≤ cost n x y := by
  induction n with
  | zero => simp [cost]; exact le_of_eq (by ring)
  | succ n ih =>
    have h : (x-y)^2*(max x y)^(n+1) ≤ (x-y)*(x^(n+2)-y^(n+2)) := by
      rcases le_total y x with hs | hs
      · rw [max_eq_left hs]
        exact lower (n+1) hx hs hy
      · rw [max_eq_right hs]
        convert lower (n+1) hy hs hx using 1 <;> ring
    have hp := mul_nonneg hx (le_trans
      (show 0 ≤ (x-y)^2*(max x y)^n from mul_nonneg (sq_nonneg _)
        (pow_nonneg (le_max_of_le_left hx) _)) ih)
    refine h.trans ?_
    unfold cost at hp ⊢
    push_cast
    simp only [pow_succ] at hp ⊢
    linarith only [hp]

lemma cost_nonneg (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ cost n x y :=
  (mul_nonneg (sq_nonneg _) (pow_nonneg (le_max_of_le_left hx) _)).trans (cost_lower n hx hy)

lemma difference_upper (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x^(n+1) - y^(n+1)| ≤ ((n:ℝ)+1)*|x-y| * (max x y)^n := by
  have hm : 0 ≤ max x y := le_max_of_le_left hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1+1)-y^(n+1+1) = (x-y)*x^(n+1)+y*(x^(n+1)-y^(n+1)) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul y,abs_of_nonneg hy,abs_of_nonneg (pow_nonneg hx _)]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (le_max_left x y) _) (abs_nonneg _))
      (mul_le_mul (le_max_right x y) ih (abs_nonneg _) hm)).trans ?_
    push_cast
    rw [pow_succ]
    exact le_of_eq (by ring)

lemma power_sum (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2*y^n ≤ x^(n+2)+y^(n+2) := by
  rcases le_total x y with h|h
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 2) (pow_nonneg hy n)).trans
      (by rw [← pow_add,add_comm 2]; exact le_add_of_nonneg_left (pow_nonneg hx _))
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h n) (sq_nonneg x)).trans
      (by rw [← pow_add,add_comm 2]; exact le_add_of_nonneg_right (pow_nonneg hy _))

theorem test (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    a * |z * (x^(n+1) - y^(n+1))| ≤
      a^2 * (|z|^(n+2) + x^(n+2) + y^(n+2)) + ((n:ℝ)+1)^2 * cost n x y := by
  have hm : 0 ≤ max x y := le_max_of_le_left hx
  have ht : |z|^2*(max x y)^n ≤ |z|^(n+2) + x^(n+2) + y^(n+2) := by
    apply (power_sum n (abs_nonneg _) hm).trans
    rcases le_total y x with h|h
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg hy _)
    · rw [max_eq_right h,add_assoc]
      exact add_le_add le_rfl (le_add_of_nonneg_left (pow_nonneg hx _))
  have hp := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (difference_upper n hx hy) (abs_nonneg z)) ha
  rw [abs_mul]
  apply hp.trans
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left ht (sq_nonneg a))
    (mul_le_mul_of_nonneg_left (cost_lower n hx hy) (sq_nonneg ((n:ℝ)+1))))
  have hs := mul_nonneg (sq_nonneg (a*|z|-((n:ℝ)+1)*|x-y|)) (pow_nonneg hm n)
  rw [sub_sq, mul_pow, mul_pow, sq_abs (x-y)] at hs
  have hp₀ : 0 ≤ a * (|z| * (((n:ℝ)+1)*|x-y| * (max x y)^n)) := by positivity
  linarith only [hs, hp₀]

end
end SKSharp.Delay
