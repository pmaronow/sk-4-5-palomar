module
public import SX.Short.Statements.Mean

namespace SKSharp.Short.Proofs

private theorem logPow (D : SKUpper.Trial) (j : ℕ) :
    SKSharp.UpperFlank.earlyMeanLog D true j 200 = SKSharp.UpperFlank.shortPolynomial j := by
  show (1 + (j:ℝ)) ^ (200:ℝ) = ((j:ℝ) + 1) ^ 200
  rw [show (200:ℝ) = ((200:ℕ):ℝ) by norm_num, Real.rpow_natCast, add_comm]

private theorem poly_one_le (j : ℕ) : 1 ≤ SKSharp.UpperFlank.shortPolynomial j := by
  unfold SKSharp.UpperFlank.shortPolynomial
  apply one_le_pow₀
  have : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
  linarith

private theorem seed_nonneg (k : ℕ) : 0 ≤ SKSharp.shortSeedConstant (4*(k:ℝ)) k := by
  unfold SKSharp.shortSeedConstant
  positivity

private theorem core (r A L B Z k : ℝ) (hr : 0 ≤ r) (hA : 1 ≤ A) (hL : 1 ≤ L)
    (hB : 0 ≤ B) (hk : 0 ≤ k) :
    4*k*r^3*A^(-(1/20:ℝ)) + B*L*1*r^3*(A^(-(1/100:ℝ)) + A^(-(10:ℝ))*Z^2) ≤
      16*(k+B)*L*(r^3*A^(-(7/1000:ℝ)) + r^3*A^(-(10:ℝ))*Z^2) := by
  have hA0 : 0 ≤ A := by linarith
  have hp : A^(-(1/20:ℝ)) ≤ A^(-(7/1000:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hq : A^(-(1/100:ℝ)) ≤ A^(-(7/1000:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have he0 : 0 ≤ A^(-(7/1000:ℝ)) := Real.rpow_nonneg hA0 _
  have hw : 0 ≤ A^(-(10:ℝ))*Z^2 := mul_nonneg (Real.rpow_nonneg hA0 _) (sq_nonneg Z)
  have hs : 0 ≤ r^3 := pow_nonneg hr 3
  have hL0 : 0 ≤ L := by linarith

  have h1 : r^3*A^(-(1/20:ℝ)) ≤ r^3*A^(-(7/1000:ℝ))*L := by
    have a1 : r^3*A^(-(1/20:ℝ)) ≤ r^3*A^(-(7/1000:ℝ)) := mul_le_mul_of_nonneg_left hp hs
    have a2 : r^3*A^(-(7/1000:ℝ)) ≤ r^3*A^(-(7/1000:ℝ))*L :=
      le_mul_of_one_le_right (mul_nonneg hs he0) hL
    linarith
  have ha : 4*k*(r^3*A^(-(1/20:ℝ))) ≤ 4*k*(r^3*A^(-(7/1000:ℝ))*L) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)

  have hb : B*L*1*r^3*(A^(-(1/100:ℝ)) + A^(-(10:ℝ))*Z^2) ≤
      B*L*r^3*(A^(-(7/1000:ℝ)) + A^(-(10:ℝ))*Z^2) := by
    have hBLs : 0 ≤ B*L*r^3 := mul_nonneg (mul_nonneg hB hL0) hs
    have : A^(-(1/100:ℝ)) + A^(-(10:ℝ))*Z^2 ≤ A^(-(7/1000:ℝ)) + A^(-(10:ℝ))*Z^2 := by linarith
    have := mul_le_mul_of_nonneg_left this hBLs
    linarith

  have t1 : 0 ≤ k*L*r^3*A^(-(7/1000:ℝ)) := by
    have : 0 ≤ k*L := mul_nonneg hk hL0
    have : 0 ≤ k*L*r^3 := mul_nonneg this hs
    exact mul_nonneg this he0
  have t2 : 0 ≤ k*L*r^3*(A^(-(10:ℝ))*Z^2) := by
    have : 0 ≤ k*L := mul_nonneg hk hL0
    have : 0 ≤ k*L*r^3 := mul_nonneg this hs
    exact mul_nonneg this hw
  have t3 : 0 ≤ B*L*r^3*A^(-(7/1000:ℝ)) := by
    have : 0 ≤ B*L := mul_nonneg hB hL0
    have : 0 ≤ B*L*r^3 := mul_nonneg this hs
    exact mul_nonneg this he0
  have t4 : 0 ≤ B*L*r^3*(A^(-(10:ℝ))*Z^2) := by
    have : 0 ≤ B*L := mul_nonneg hB hL0
    have : 0 ≤ B*L*r^3 := mul_nonneg this hs
    exact mul_nonneg this hw
  nlinarith [ha, hb, t1, t2, t3, t4]

public theorem MeanReserve : SKSharp.Mean.ReserveStatement := by
  intro s n x j k
  have hN : x.D.N = n := x.time.1
  have hρ : x.D.ρ = x.ρ := x.time.2.2.1
  have hn : (0:ℝ) < (n:ℝ) := by
    have : 0 < n := by have := x.size; omega
    exact_mod_cast this
  have hH : 0 < SKUpper.hardStart n := by
    unfold SKUpper.hardStart SKUpper.endpointWidth
    exact pow_pos (Real.rpow_pos_of_pos hn _) 2
  have hr : 0 ≤ x.r := by
    show 0 ≤ SKSharp.radius x.D.N
    unfold SKSharp.radius
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA : 1 ≤ x.A := by
    show 1 ≤ x.D.ρ / SKUpper.hardStart x.D.N
    rw [hN, hρ]
    exact (one_le_div hH).mpr x.hρ
  have hL : 1 ≤ SKSharp.UpperFlank.shortPolynomial j := poly_one_le j
  have hB : 0 ≤ SKSharp.shortSeedConstant (4*(k:ℝ)) k := seed_nonneg k
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have hE : SKSharp.UpperFlank.earlyMeanScale x.D true j =
      x.r^3*x.A^(-(7/1000:ℝ)) + x.r^3*x.A^(-(10:ℝ))*(SKSharp.UpperFlank.shortDyadic j)^2 := rfl
  have hC : SKSharp.shortMeanC k =
      16*((k:ℝ) + SKSharp.shortSeedConstant (4*(k:ℝ)) k) := rfl
  have hJ : SKSharp.shortMeanJ x k = 4*(k:ℝ)*x.r^3*x.A^(-(1/20:ℝ)) := rfl
  rw [logPow x.D j, hE, hC, hJ]
  exact core x.r x.A (SKSharp.UpperFlank.shortPolynomial j)
    (SKSharp.shortSeedConstant (4*(k:ℝ)) k) (SKSharp.UpperFlank.shortDyadic j) (k:ℝ)
    hr hA hL hB hk

end SKSharp.Short.Proofs
