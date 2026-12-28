module
public import ExactOrder

@[expose] public section

open Filter
open scoped Topology

namespace SKSharp.TwoCopy

theorem tailDecay (β : ℝ) (D : ℕ) : ∀ᶠ n : ℕ in atTop,
    let r := radius n
    Real.exp (((1+|β|)^2/β^2)*r^3) *
      Real.sqrt (((n:ℝ)+1)*Real.exp (-((n:ℝ)*r^4)/(64*(1+|β|)^2))) +
      ((n:ℝ)+1)*Real.exp (-(n:ℝ)*r^2) ≤ r^D := by
  let x (n : ℕ) := (n:ℝ)^(1/5:ℝ)
  let C := (1+|β|)^2/β^2
  let c := (64*(1+|β|)^2)⁻¹
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hx : Tendsto x atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp tendsto_natCast_atTop_atTop
  have expDecay (j : ℕ) (b : ℝ) (hb : 0 < b) :
      Tendsto (fun n => x n^j*Real.exp (-b*x n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j:ℝ) b hb).comp hx
  have limit := (((expDecay (2*D+5) c hc).const_mul 2).sqrt.const_mul (Real.exp C)).add
    ((expDecay (D+5) 1 zero_lt_one).const_mul 2)
  simp only [mul_zero, Real.sqrt_zero, add_zero, neg_one_mul] at limit
  filter_upwards [eventually_ge_atTop (1:ℕ),
    limit.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))] with n hn hlim
  have hx1 : 1 ≤ x n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hxp : 0 < x n := zero_lt_one.trans_le hx1
  have hxD : 0 < x n^D := pow_pos hxp _
  have hx5 : x n^5 = (n:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hrx : radius n = (x n)⁻¹ := Real.rpow_neg (Nat.cast_nonneg _) _
  have hnr4 : (n:ℝ)*radius n^4 = x n := by
    rw [← hx5, hrx, inv_pow]
    field_simp
  have hnr2 : (n:ℝ)*radius n^2 = x n^3 := by
    rw [← hx5, hrx, inv_pow]
    field_simp
  have he1 : -((n:ℝ)*radius n^4)/(64*(1+|β|)^2) = -c*x n := by
    rw [hnr4]
    unfold c
    ring
  have he2 : Real.exp (-(n:ℝ)*radius n^2) ≤ Real.exp (-(x n)) := by
    rw [neg_mul, hnr2]
    apply Real.exp_le_exp.mpr
    have hh : x n^1 ≤ x n^3 := pow_le_pow_right₀ hx1 (by decide)
    simpa using (neg_le_neg hh)
  have hpref : (n:ℝ)+1 ≤ 2*x n^5 := by
    rw [hx5]
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have hA : Real.exp (C*radius n^3) ≤ Real.exp C :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hC
      (pow_le_one₀ (radius_pos (by omega)).le (radius_le (by omega))))
  let T := ((n:ℝ)+1)*Real.exp (-((n:ℝ)*radius n^4)/(64*(1+|β|)^2))
  have hroot : x n^D * Real.sqrt T = Real.sqrt ((x n^D)^2*T) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hxD.le]
  have first : x n^D * (Real.exp (C*radius n^3)*Real.sqrt T) ≤
      Real.exp C * Real.sqrt (2*(x n^(2*D+5)*Real.exp (-c*x n))) := by
    rw [mul_left_comm, hroot]
    refine mul_le_mul hA (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.exp_nonneg _)
    calc
      _ = x n^(2*D)*((n:ℝ)+1)*Real.exp (-c*x n) := by
        dsimp only [T]
        rw [he1, ← pow_mul, Nat.mul_comm D, mul_assoc]
      _ ≤ x n^(2*D)*(2*x n^5)*Real.exp (-c*x n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpref (by positivity)) (Real.exp_nonneg _)
      _ = _ := by rw [pow_add]; ring
  have second : x n^D * (((n:ℝ)+1)*Real.exp (-(n:ℝ)*radius n^2)) ≤
      2*(x n^(D+5)*Real.exp (-(x n))) := by
    calc
      _ = (x n^D*((n:ℝ)+1))*Real.exp (-(n:ℝ)*radius n^2) := by ring
      _ ≤ (x n^D*(2*x n^5))*Real.exp (-(x n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpref hxD.le) he2 (Real.exp_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; ring
  change Real.exp (C*radius n^3)*Real.sqrt T + ((n:ℝ)+1)*Real.exp (-(n:ℝ)*radius n^2) ≤ _
  apply (mul_le_mul_iff_of_pos_left hxD).mp
  rw [show x n^D*radius n^D = 1 by rw [hrx, inv_pow, mul_inv_cancel₀ hxD.ne'], mul_add]
  exact (add_le_add first second).trans hlim.le

end SKSharp.TwoCopy
