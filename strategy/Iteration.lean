module
public import Mathlib

@[expose] public section

namespace SKSharp
noncomputable section

private theorem envelope (C j : ℕ) :
    C * (j + 1)^2 + (C+1)*j ≤ (5*C + 1)^3 + j^3 := by
  by_cases hj : j = 0
  · subst j
    have hl : 1 ≤ 5*C+1 := by omega
    have h := pow_le_pow_right₀ hl (show 1 ≤ 3 by decide)
    simpa using (show C ≤ (5*C+1)^3 by rw [pow_one] at h; omega)
  have hj' : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  have h : C * (j + 1)^2 + (C+1)*j ≤ (5*C + 1)*j^2 := by
    nlinarith [Nat.mul_le_mul_left C (show (j+1)^2 ≤ 4*j^2 by nlinarith),
      Nat.mul_le_mul_left (C+1) (show j ≤ j^2 by nlinarith)]
  apply h.trans
  rcases le_total (5*C+1) j with hl | hl
  · have := Nat.mul_le_mul_right (j^2) hl
    apply this.trans
    rw [show j * j^2 = j^3 by ring]
    exact Nat.le_add_left _ _
  · have := Nat.mul_le_mul_left (5*C+1) (Nat.pow_le_pow_left hl 2)
    nlinarith

private def factor (C j : ℕ) : ℝ := 2 ^ (2*j^3) / 2 ^ ((C+1)*j)

private theorem factor_pos (C j : ℕ) : 0 < factor C j := by
  unfold factor
  positivity

private theorem cost_le (C j : ℕ) :
    (2:ℝ) ^ (C*(j+1)^2) ≤
      factor C j * (2 ^ ((5*C+1)^3) / 2 ^ (j^3)) := by
  unfold factor
  rw [div_mul_div_comm, le_div_iff₀ (by positivity), ← pow_add, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := envelope C j; omega)

private theorem ratio_le (C j : ℕ) :
    ((2:ℝ)^C / 2^(16*(j+1)^2)) * factor C (j+1) ≤ factor C j / 2 := by
  unfold factor
  rw [le_div_iff₀ (by norm_num), div_mul_div_comm, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← pow_add, ← pow_add, ← pow_add]
  conv_lhs => rw [← pow_succ, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem finiteIteration (C n : ℕ) (P : ℝ) (hP : 0 ≤ P) (U : ℕ → ℝ)
    (step : ∀ j < n, U j ≤ 2^(C*(j+1)^2) * P + (2^C / 2^(16*(j+1)^2)) * U (j+1))
    (last : U n ≤ 2^(C*(n+1)^2)) :
    U 0 ≤ 2^((5*C+1)^3) * (2*P + 1/2^(n^3)) := by
  let D : ℝ := 2^((5*C+1)^3)
  let R : ℝ := D * (2*P + 1/2^(n^3))
  have hD : 0 < D := by unfold D; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have aux (j : ℕ) (hj : j ≤ n) : U j ≤ factor C j * R := by
    induction hj using Nat.decreasingInduction with
    | self =>
      have h : D / 2^(n^3) ≤ R := by
        unfold R
        rw [mul_add, mul_one_div]
        exact le_add_of_nonneg_left (by positivity)
      exact last.trans ((cost_le C n).trans
        (mul_le_mul_of_nonneg_left h (factor_pos C n).le))
    | of_succ j hj ih =>
      have hf := factor_pos C j
      have h1 : (2:ℝ)^(C*(j+1)^2) ≤ factor C j * D :=
        (cost_le C j).trans (mul_le_mul_of_nonneg_left
          (div_le_self hD.le (one_le_pow₀ (by norm_num))) hf.le)
      have h2 : 2 * (D * P) ≤ R := by
        unfold R
        rw [mul_add, mul_left_comm D 2]
        exact le_add_of_nonneg_right (by positivity)
      calc
        U j ≤ _ := step j hj
        _ ≤ (factor C j * D) * P +
              (2^C / 2^(16*(j+1)^2)) * (factor C (j+1) * R) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hP)
            (mul_le_mul_of_nonneg_left ih (by positivity))
        _ ≤ (factor C j * D) * P + (factor C j / 2) * R := by
          rw [← mul_assoc _ (factor C (j+1))]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ratio_le C j) hR)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h2 hf.le]
  simpa [factor, R, D] using aux 0 (Nat.zero_le _)

theorem combinedStep {V : Type*} [AddCommGroup V] [Module ℝ V] (D : V →ₗ[ℝ] ℝ)
    {f p m : V} (hf : f = p-m) {x y z b B : ℝ} (hb : |b| ≤ B) :
    |x| ≤ (|x + b*(y-z)| + |b| * (|y-D p|+|z-D m|)) + B*|D f| := by
  have hy : |y-z| ≤ |y-D p| + |z-D m| + |D f| := by
    rw [hf,map_sub]
    calc
      _ = |((y-D p) - (z-D m)) + (D p-D m)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  calc
    |x| = |(x + b*(y-z)) - b*(y-z)| := by ring_nf
    _ ≤ _ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have hh := mul_le_mul_of_nonneg_left hy (abs_nonneg b)
      rw [mul_add] at hh
      linarith only [hh,mul_le_mul_of_nonneg_right hb (abs_nonneg (D f))]

open MeasureTheory

def stepError {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : V →ₗ[ℝ] ℝ) (p m : V) (x y z b : ℝ) : ℝ :=
  |x + b*(y-z)| + |b| * (|y-D p|+|z-D m|)

theorem singleSequence {Ω V : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [AddCommGroup V] [Module ℝ V] (D : ℕ → Ω → V →ₗ[ℝ] ℝ)
    (f p m : ℕ → Ω → V) (y z b : ℕ → Ω → ℝ) (C n : ℕ) (P : ℝ) (hP : 0 ≤ P)
    (next : ∀ j < n, ∀ w, f (j+1) w = p j w - m j w)
    (coeff : ∀ j < n, ∀ w, |b j w| ≤ 2^C/2^(16*(j+1)^2))
    (hint : ∀ j ≤ n, Integrable (fun w => |D j w (f j w)|) μ)
    (step : ∀ j < n,
      let E := fun w => stepError (D (j+1) w) (p j w) (m j w)
        (D j w (f j w)) (y j w) (z j w) (b j w)
      Integrable E μ ∧ (∫ w, E w ∂μ) ≤ 2^(C*(j+1)^2)*P)
    (last : (∫ w, |D n w (f n w)| ∂μ) ≤ 2^(C*(n+1)^2)) :
    (∫ w, |D 0 w (f 0 w)| ∂μ) ≤ 2^((5*C+1)^3)*(2*P + 1/2^(n^3)) := by
  refine finiteIteration C n P hP (fun j => ∫ w, |D j w (f j w)| ∂μ) ?_ last
  intro j hj
  let E := fun w => stepError (D (j+1) w) (p j w) (m j w)
    (D j w (f j w)) (y j w) (z j w) (b j w)
  let B : ℝ := 2^C/2^(16*(j+1)^2)
  have hE : Integrable E μ := (step j hj).1
  have hU := (hint (j+1) hj).const_mul B
  refine (integral_mono (hint j hj.le) (hE.add hU) (fun w =>
    combinedStep (D (j+1) w) (next j hj w) (x := D j w (f j w))
      (y := y j w) (z := z j w) (coeff j hj w))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hE hU,integral_const_mul]
  exact add_le_add (step j hj).2 le_rfl

end
end SKSharp
