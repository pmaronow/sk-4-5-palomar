module
public import Mathlib

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

variable {P : ℝ → ℝ → ℝ → Prop} {R M : ℝ → ℝ} {a b : ℝ}

lemma half_root {w : ℝ} (hw : 0 ≤ w) : 5/4 * Real.sqrt (w/2) ≤ 9/10 * Real.sqrt w := by
  have h : 0 ≤ w/2 := by positivity
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hw,Real.sq_sqrt h]
  linarith only [hw]

lemma bisect (hr : Monotone R) (hm : Monotone M)
    (grow : ∀ a b x y, a < b → P a b x → x ≤ y → P a b y)
    (base : ∀ a b, a < b → P a b (√(b-a)*(R b-R a)))
    (step : ∀ a b c x y, a < b → b < c → P a b x → P b c y →
      P a c (5/4*(x+y) + √(c-a)*(M c-M a))) (n : ℕ) (hab : a < b) :
    P a b (√(b-a)*(10*(M b-M a)+(9/10)^n*(R b-R a))) := by
  induction n generalizing a b with
  | zero =>
    refine grow a b _ _ hab (base a b hab) (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [pow_zero,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr (hm hab.le)))
  | succ n ih =>
    let c := (a+b)/2
    have h₁ : a < c := by unfold c; linarith
    have h₂ : c < b := by unfold c; linarith
    refine grow a b _ _ hab (step a c b _ _ h₁ h₂ (ih h₁) (ih h₂)) ?_
    rw [show c-a=(b-a)/2 by unfold c; ring,show b-c=(b-a)/2 by unfold c; ring,
      ← mul_add,← mul_assoc,pow_succ]
    have he : 0 ≤ 10*(M c-M a)+(9/10)^n*(R c-R a) +
        (10*(M b-M c)+(9/10)^n*(R b-R c)) :=
      add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hm h₁.le)))
        (mul_nonneg (by positivity) (sub_nonneg.mpr (hr h₁.le))))
        (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hm h₂.le)))
          (mul_nonneg (by positivity) (sub_nonneg.mpr (hr h₂.le))))
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right
      (half_root (sub_nonneg.mpr hab.le)) he) le_rfl) ?_
    exact le_of_eq (by ring)

theorem contract (hr : Monotone R) (hm : Monotone M)
    (grow : ∀ a b x y, a < b → P a b x → x ≤ y → P a b y)
    (base : ∀ a b, a < b → P a b (√(b-a)*(R b-R a)))
    (step : ∀ a b c x y, a < b → b < c → P a b x → P b c y →
      P a c (5/4*(x+y) + √(c-a)*(M c-M a))) (hab : a < b)
    {ε : ℝ} (hε : 0 < ε) : P a b (10*√(b-a)*(M b-M a)+ε) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10)
    (by norm_num)).mul_const (√(b-a)*(R b-R a))
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (show 0*(√(b-a)*(R b-R a)) < ε by
    simpa using hε)).exists
  refine grow a b _ _ hab (bisect hr hm grow base step n hab) ?_
  linarith only [hn]

end
end SKSharp.Moving
