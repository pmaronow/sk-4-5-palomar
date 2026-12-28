module
public import SX.Short.Statements.OrderedTotal

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper

private theorem two_le_one_add_log_of_three_le {A : ℝ} (h : 3 ≤ A) :
    (2:ℝ) ≤ 1 + Real.log A := by
  have hA : 0 < A := by linarith
  have he : Real.exp 1 < 3 := by
    have h9 := Real.exp_one_lt_d9
    norm_num at h9
    linarith
  have h1 : (1:ℝ) ≤ Real.log A := by
    rw [Real.le_log_iff_exp_le hA]
    linarith
  linarith

private theorem goal_nonneg_aux {s : SKSharp.ShortScope} {n : ℕ}
    (x : SKSharp.ShortCase s n) (hA : 3 ≤ x.A) :
    0 ≤ x.r ^ 4 * x.A ^ (-(3/100:ℝ)) + x.b₀ * x.H *
      SKUpper.integratedVariance x.D x.η + x.H / x.M := by
  have hA0 : 0 ≤ x.A := by linarith
  have hApos : 0 < x.A := by linarith
  have hr : 0 ≤ x.r := by
    show 0 ≤ SKSharp.radius x.D.N
    unfold SKSharp.radius
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hH : 0 ≤ x.H := by
    show 0 ≤ SKSharp.rankWidth x.r x.A
    unfold SKSharp.rankWidth
    exact mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hb : 0 ≤ x.b₀ := mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hh : 0 ≤ SKUpper.hardStart x.D.N := by
    unfold SKUpper.hardStart
    positivity
  have hρ : 0 ≤ x.D.ρ := by
    have hA' : 0 < x.D.ρ / SKUpper.hardStart x.D.N := hApos
    rcases div_pos_iff.mp hA' with h | h
    · exact h.1.le
    · exact absurd h.2 (not_lt.mpr hh)
  have hM : 0 ≤ x.M := by
    show 0 ≤ (x.D.N : ℝ) * (x.D.β ^ 2 * x.D.ρ)
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ)
  have h1 : 0 ≤ x.r ^ 4 * x.A ^ (-(3/100:ℝ)) :=
    mul_nonneg (pow_nonneg hr 4) (Real.rpow_nonneg hA0 _)
  have hIV : 0 ≤ SKUpper.integratedVariance x.D x.η := by
    unfold SKUpper.integratedVariance
    exact integral_nonneg fun q => integral_nonneg fun z => sq_nonneg _
  have h2 : 0 ≤ x.b₀ * x.H * SKUpper.integratedVariance x.D x.η :=
    mul_nonneg (mul_nonneg hb hH) hIV
  have h3 : 0 ≤ x.H / x.M := div_nonneg hH hM
  exact add_nonneg (add_nonneg h1 h2) h3

private theorem eventually_pow_bound :
    ∀ᶠ k : ℕ in atTop, 11 * (k:ℝ) ^ 39 ≤ (2:ℝ) ^ (k - 40) := by
  have ho : (fun n : ℕ => (n:ℝ) ^ 39) =o[atTop] (fun n : ℕ => (2:ℝ) ^ n) :=
    isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 39 (by norm_num)
  have hb := ho.bound (show (0:ℝ) < 1 / (11 * 2 ^ 40) by norm_num)
  filter_upwards [hb, eventually_ge_atTop 40] with k hk hk40
  have e1 : ‖(k:ℝ) ^ 39‖ = (k:ℝ) ^ 39 := Real.norm_of_nonneg (by positivity)
  have e2 : ‖(2:ℝ) ^ k‖ = (2:ℝ) ^ k := Real.norm_of_nonneg (by positivity)
  rw [e1, e2] at hk
  have hsplit : (2:ℝ) ^ k = 2 ^ 40 * 2 ^ (k - 40) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit] at hk
  have heq : (1 / (11 * 2 ^ 40) : ℝ) * (2 ^ 40 * 2 ^ (k - 40)) = 2 ^ (k - 40) / 11 := by
    ring
  linarith

public theorem ShortOrderedInflate : SKSharp.ShortOrderedInflateStatement := by
  filter_upwards [eventually_pow_bound, eventually_ge_atTop 40, eventually_ge_atTop 3]
    with k hk hk40 hk3
  intro s n d hgood
  have hk3' : (3:ℝ) ≤ k := by exact_mod_cast hk3
  have hA3 : (3:ℝ) ≤ d.x.A := le_trans hk3' hgood.geom.high
  have hL : (2:ℝ) ≤ d.L := two_le_one_add_log_of_three_le hA3
  have hG : 0 ≤ d.goal := goal_nonneg_aux d.x hA3
  have hL0 : (0:ℝ) ≤ d.L := by linarith
  have hpow : d.L ^ k = d.L ^ 40 * d.L ^ (k - 40) := by
    rw [← pow_add]
    congr 1
    omega
  have hLP : (2:ℝ) ^ (k - 40) ≤ d.L ^ (k - 40) := by gcongr
  have key : 11 * (k:ℝ) ^ 39 ≤ d.L ^ (k - 40) := le_trans hk hLP
  have hkL : (0:ℝ) ≤ (k:ℝ) * d.L ^ 40 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hL0 _)
  have h2 := mul_le_mul_of_nonneg_left key hkL
  have main : 11 * ((k:ℝ) * d.L) ^ 40 ≤ (k:ℝ) * d.L ^ k := by
    calc 11 * ((k:ℝ) * d.L) ^ 40 = ((k:ℝ) * d.L ^ 40) * (11 * (k:ℝ) ^ 39) := by ring
      _ ≤ ((k:ℝ) * d.L ^ 40) * d.L ^ (k - 40) := h2
      _ = (k:ℝ) * d.L ^ k := by rw [hpow]; ring
  show 11 * (((k:ℝ) * d.L) ^ 40 * d.goal) ≤ (k:ℝ) * d.L ^ k * d.goal
  calc 11 * (((k:ℝ) * d.L) ^ 40 * d.goal)
      = (11 * ((k:ℝ) * d.L) ^ 40) * d.goal := by ring
    _ ≤ ((k:ℝ) * d.L ^ k) * d.goal := mul_le_mul_of_nonneg_right main hG
    _ = (k:ℝ) * d.L ^ k * d.goal := by ring

end SKSharp.Short.Proofs
