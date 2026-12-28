module
public import SX.Errors.Statements.Products

namespace SKSharp.Errors.Proofs

public theorem ProductArithmetic : SKSharp.ErrProductArithmeticStatement := by
  intro K hK p j
  let t : ℕ := j + 1
  let m : ℕ := 2 * t
  let A : ℕ := ⌈K⌉₊
  dsimp [errProductAllowance]

  have ht : 1 ≤ t := by
    dsimp [t]
    omega
  have htcast : (t:ℝ) = (j:ℝ) + 1 := by
    simp [t]
  have hmcast : (m:ℝ) = 2 * (t:ℝ) := by
    simp [m]
  push_cast
  rw [← htcast, ← hmcast]

  have hA : K ≤ (2:ℝ)^A :=
    (Nat.le_ceil K).trans (SKSharp.BudgetScale.nat_le_two_pow A)
  have hmPow : (m:ℝ) ≤ (2:ℝ)^m := SKSharp.BudgetScale.nat_le_two_pow m
  have hmpow : (m:ℝ)^p ≤ (2:ℝ)^(m*p) := by
    calc
      (m:ℝ)^p ≤ ((2:ℝ)^m)^p :=
        pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) m) hmPow p
      _ = (2:ℝ)^(m*p) := by rw [← pow_mul]
  have hL : K * (m:ℝ)^p ≤ (2:ℝ)^(A + m*p) := by
    calc
      K * (m:ℝ)^p ≤ (2:ℝ)^A * ((2:ℝ)^m)^p :=
        mul_le_mul hA (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) m) hmPow p)
          (by positivity) (by positivity)
      _ = (2:ℝ)^(A + m*p) := by rw [← pow_mul, ← pow_add]

  have hmge : 1 ≤ (m:ℝ) := by
    rw [hmcast, htcast]
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
    linarith
  have hmpowone : 1 ≤ (m:ℝ)^p := one_le_pow₀ hmge
  have hKnonneg : 0 ≤ K := by linarith
  have hLone : 1 ≤ K * (m:ℝ)^p := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ K * (m:ℝ)^p :=
        mul_le_mul hK hmpowone (by norm_num) hKnonneg
  have hQone : 1 ≤ (K * (m:ℝ)^p)^m := one_le_pow₀ hLone
  have hQ : (K * (m:ℝ)^p)^m ≤ (2:ℝ)^((A + m*p)*m) := by
    calc
      (K * (m:ℝ)^p)^m ≤ ((2:ℝ)^(A + m*p))^m :=
        pow_le_pow_left₀ (mul_nonneg hKnonneg (by positivity)) hL m
      _ = (2:ℝ)^((A + m*p)*m) := by rw [← pow_mul]

  have hsum : 1 + (j:ℝ) * (K * (m:ℝ)^p)^m ≤
      (t:ℝ) * (K * (m:ℝ)^p)^m := by
    rw [htcast]
    nlinarith [hQone]
  have hallow : (t:ℝ)^2 * (2:ℝ)^m *
      (1 + (j:ℝ) * (K * (m:ℝ)^p)^m) ≤
      (t:ℝ)^3 * (2:ℝ)^m * (K * (m:ℝ)^p)^m := by
    calc
      _ ≤ (t:ℝ)^2 * (2:ℝ)^m *
          ((t:ℝ) * (K * (m:ℝ)^p)^m) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring

  have hT : (t:ℝ) ≤ (2:ℝ)^t := SKSharp.BudgetScale.nat_le_two_pow t
  have hT3 : (t:ℝ)^3 ≤ (2:ℝ)^(3*t) := by
    calc
      (t:ℝ)^3 ≤ ((2:ℝ)^t)^3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) t) hT 3
      _ = (2:ℝ)^(3*t) := by
        rw [← pow_mul]
        congr 1
        omega
  have hprod : (t:ℝ)^3 * (2:ℝ)^m * (K * (m:ℝ)^p)^m ≤
      (2:ℝ)^(3*t) * (2:ℝ)^m * (2:ℝ)^((A + m*p)*m) := by
    exact mul_le_mul
      (mul_le_mul hT3 le_rfl (by positivity) (by positivity))
      hQ (by positivity) (by positivity)
  have hcombine : (2:ℝ)^(3*t) * (2:ℝ)^m *
      (2:ℝ)^((A + m*p)*m) =
      (2:ℝ)^(3*t + m + (A + m*p)*m) := by
    rw [← pow_add, ← pow_add]

  have ht2 : t ≤ t^2 := by
    have h := Nat.mul_le_mul_left t ht
    simpa [pow_two] using h
  have hexpeq : 3*t + m + (A + m*p)*m =
      (5 + 2*A)*t + (4*p)*t^2 := by
    dsimp [m]
    ring
  have hexp : 3*t + m + (A + m*p)*m ≤ (5 + 2*A + 4*p)*t^2 := by
    rw [hexpeq]
    calc
      (5 + 2*A)*t + (4*p)*t^2 ≤
          (5 + 2*A)*t^2 + (4*p)*t^2 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left (5 + 2*A) ht2) _
      _ = (5 + 2*A + 4*p)*t^2 := by ring

  calc
    _ ≤ (t:ℝ)^3 * (2:ℝ)^m * (K * (m:ℝ)^p)^m := hallow
    _ ≤ (2:ℝ)^(3*t) * (2:ℝ)^m * (2:ℝ)^((A + m*p)*m) := hprod
    _ = (2:ℝ)^(3*t + m + (A + m*p)*m) := hcombine
    _ ≤ (2:ℝ)^((5 + 2*A + 4*p)*t^2) :=
      pow_le_pow_right₀ (by norm_num) hexp

end SKSharp.Errors.Proofs
