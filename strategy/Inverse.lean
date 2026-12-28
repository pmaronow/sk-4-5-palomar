module
public import Curvature

@[expose] public section

open MeasureTheory Polynomial Set

namespace SKSharp.Scalar
noncomputable section

private def inverseWeight (n : ℕ) : ℝ[X] := X^n * (1-X)^2

private lemma inverseWeight_abs (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |eval x (inverseWeight n)| ≤ 1 := by
  have h : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  simp only [inverseWeight, eval_mul, eval_pow, eval_X, eval_sub, eval_one,
    abs_of_nonneg (mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg (1-x)))]
  exact (mul_le_of_le_one_left (sq_nonneg (1-x)) (pow_le_one₀ hx.1 hx.2)).trans
    (pow_le_one₀ h (by linarith [hx.1]))

private def inverseMoment (n : ℕ) : ℝ :=
  1/(↑(n+1):ℝ) - 2*(1/(↑(n+2):ℝ)) + 1/(↑(n+3):ℝ)

private lemma inverseWeight_moment (n : ℕ) :
    (∫ x in (0:ℝ)..1, eval x (inverseWeight n)) = inverseMoment n := by
  have ip (k : ℕ) : IntervalIntegrable (fun x : ℝ => x^k) volume 0 1 :=
    (continuous_id'.pow k).intervalIntegrable 0 1
  rw [show (fun x : ℝ => eval x (inverseWeight n)) =
      (fun x => x^n - 2*x^(n+1) + x^(n+2)) by
        funext x
        simp only [inverseWeight, eval_mul, eval_pow, eval_X, eval_sub, eval_one, pow_add]
        ring,
    intervalIntegral.integral_add ((ip n).sub ((ip (n+1)).const_mul 2)) (ip (n+2)),
    intervalIntegral.integral_sub (ip n) ((ip (n+1)).const_mul 2),
    intervalIntegral.integral_const_mul]
  simp [integral_pow, inverseMoment]
  ring

private lemma inverseWeight_affine (n : ℕ) (a b : ℝ) :
    (∫ x in (0:ℝ)..1, eval x (inverseWeight n) * (a+b*x)) =
      a * inverseMoment n + b * inverseMoment (n+1) := by
  rw [show (fun x : ℝ => eval x (inverseWeight n) * (a+b*x)) =
      (fun x => a * eval x (inverseWeight n) + b * eval x (inverseWeight (n+1))) by
        funext x
        simp only [inverseWeight, eval_mul, eval_pow, eval_X, eval_sub, eval_one, pow_succ x n]
        ring,
    intervalIntegral.integral_add (((inverseWeight n).continuous.intervalIntegrable 0 1).const_mul a)
      (((inverseWeight (n+1)).continuous.intervalIntegrable 0 1).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    inverseWeight_moment, inverseWeight_moment]

private lemma inverseWeight_second_two (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |eval x (derivative (derivative (inverseWeight 2)))| ≤ 50 := by
  have hd : eval x (derivative (derivative (inverseWeight 2))) = 2 - 12*x + 12*x^2 := by
    simp [inverseWeight, derivative_mul, derivative_pow]
    ring
  have hx₂ := pow_le_one₀ (n := 2) hx.1 hx.2
  rw [hd, abs_le]
  constructor <;> linarith [hx.1,hx.2,sq_nonneg x]

private lemma inverseWeight_second_three (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |eval x (derivative (derivative (inverseWeight 3)))| ≤ 50 := by
  have hd : eval x (derivative (derivative (inverseWeight 3))) = 6*x - 24*x^2 + 20*x^3 := by
    simp [inverseWeight, derivative_mul, derivative_pow]
    ring
  have hx₂ := pow_le_one₀ (n := 2) hx.1 hx.2
  have hx₃ := pow_le_one₀ (n := 3) hx.1 hx.2
  rw [hd, abs_le]
  constructor <;> linarith [hx.1,hx.2,sq_nonneg x,pow_nonneg hx.1 3]

private lemma inverseTest (n : ℕ) (G F H : ℝ → ℝ) {a b R : ℝ}
    (hG : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt G (F x) x)
    (hF : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt F (H x) x)
    (hi : IntervalIntegrable H volume 0 1)
    (he : ∀ x ∈ Icc (0:ℝ) 1, |H x - (a+b*x)| ≤ R)
    (hboundary : eval 0 (inverseWeight n) = 0 ∧ eval 1 (inverseWeight n) = 0 ∧
      eval 0 (derivative (inverseWeight n)) = 0 ∧
      eval 1 (derivative (inverseWeight n)) = 0)
    (hsecond : ∀ x ∈ Icc (0:ℝ) 1, |eval x (derivative (derivative (inverseWeight n)))| ≤ 50) :
    |a * inverseMoment n + b * inverseMoment (n+1)| ≤
      50 * (∫ x in (0:ℝ)..1, |G x|) + R := by
  let p := inverseWeight n
  let q := derivative (derivative p)
  have hparts := twice_by_parts (fun x _ => p.hasDerivAt x)
    (fun x _ => (derivative p).hasDerivAt x) hG hF
    (q.continuous.intervalIntegrable _ _) hi hboundary
  have iG : IntervalIntegrable G volume 0 1 :=
    (show ContinuousOn G (uIcc (0:ℝ) 1) from
      fun x hx => (hG x hx).continuousAt.continuousWithinAt).intervalIntegrable
  have hresponse : |∫ x in (0:ℝ)..1, eval x q * G x| ≤ 50 * (∫ x in (0:ℝ)..1, |G x|) := by
    rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall fun x hx => ?_)
      (iG.abs.const_mul 50)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hsecond x (Ioc_subset_Icc_self hx)) (abs_nonneg _)
  have herror : |∫ x in (0:ℝ)..1, eval x p * H x - eval x p * (a+b*x)| ≤ R := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R) ?_).trans (by norm_num)
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx' := Ioc_subset_Icc_self hx
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inverseWeight_abs n x hx')).trans (he x hx')
  have hPH := hi.continuousOn_mul p.continuous.continuousOn
  have hPA : IntervalIntegrable (fun x => eval x p * (a+b*x)) volume 0 1 :=
    (p.continuous.mul (by fun_prop)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hPH hPA, ← hparts] at herror
  rw [← inverseWeight_affine]
  change |∫ x in (0:ℝ)..1, eval x p * (a+b*x)| ≤ _
  simpa only [q, sub_sub_cancel] using (abs_sub _ _).trans (add_le_add hresponse herror)

theorem affineInverse (G F H : ℝ → ℝ) {a b R : ℝ} (hr : 0 ≤ R)
    (hG : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt G (F x) x)
    (hF : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt F (H x) x)
    (hi : IntervalIntegrable H volume 0 1)
    (he : ∀ x ∈ Icc (0:ℝ) 1, |H x - (a+b*x)| ≤ R) :
    |a| + |b| ≤ 100000 * ((∫ x in (0:ℝ)..1, |G x|) + R) := by
  let u := a/30 + b/60
  let v := a/60 + b/105
  have hu : |u| ≤ 50 * (∫ x in (0:ℝ)..1, |G x|) + R := by
    have h := inverseTest 2 G F H hG hF hi he
      (by norm_num [inverseWeight, derivative_mul, derivative_pow]) inverseWeight_second_two
    convert h using 2
    norm_num [u, inverseMoment]
    ring
  have hv : |v| ≤ 50 * (∫ x in (0:ℝ)..1, |G x|) + R := by
    have h := inverseTest 3 G F H hG hF hi he
      (by norm_num [inverseWeight, derivative_mul, derivative_pow]) inverseWeight_second_three
    convert h using 2
    norm_num [v, inverseMoment]
    ring
  have ha : |a| ≤ 240 * |u| + 420 * |v| := calc
    |a| = |240*u - 420*v| := by
      congr 1
      dsimp [u,v]
      ring
    _ ≤ _ := by simpa [abs_mul] using abs_sub (240*u) (420*v)
  have hb : |b| ≤ 840 * |v| + 420 * |u| := calc
    |b| = |840*v - 420*u| := by
      congr 1
      dsimp [u,v]
      ring
    _ ≤ _ := by simpa [abs_mul] using abs_sub (840*v) (420*u)
  have hnonneg : 0 ≤ ∫ x in (0:ℝ)..1, |G x| :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one (fun x => abs_nonneg (G x))
  linarith only [ha,hb,hu,hv,hnonneg,hr]

end
end SKSharp.Scalar
