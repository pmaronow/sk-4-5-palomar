module
public import SX.Short.Statements.GrowthBase

namespace SKSharp.Short.Proofs

open Filter

private theorem orderSum_le (e m : ℕ) (c x T : ℝ) (hc : 1 ≤ c) (hcx : c ≤ x)
    (hx : 1 ≤ x) (hm : (m:ℝ)+1 ≤ 6*c) (hT : T < x^3 + 1) :
    20*(2*((e:ℝ)+1)*((m:ℝ)+2)) + 2*T + 16384 ≤ (280*((e:ℝ)+1)+16388)*x^3 := by
  have h1x : 1 ≤ x*x := by nlinarith
  have hx3 : x ≤ x^3 := by
    have h2 : x*1 ≤ x*(x*x) := mul_le_mul_of_nonneg_left h1x (by linarith)
    nlinarith
  have hm' : (m:ℝ)+2 ≤ 7*c := by linarith
  have hE : (0:ℝ) ≤ (e:ℝ)+1 := by positivity
  have h1 : ((e:ℝ)+1)*((m:ℝ)+2) ≤ ((e:ℝ)+1)*(7*c) := mul_le_mul_of_nonneg_left hm' hE
  have h5 : (280*((e:ℝ)+1))*c ≤ (280*((e:ℝ)+1))*x^3 :=
    mul_le_mul_of_nonneg_left (hcx.trans hx3) (by positivity)
  have hx1 : 1 ≤ x^3 := hx.trans hx3
  have hT2 : T ≤ 2*x^3 := by linarith
  nlinarith [h1, h5, hT2, hx1]

public theorem GrowthOrders : SKSharp.GrowthOrdersStatement := by
  unfold SKSharp.GrowthOrdersStatement SKSharp.GrowthNext
  intro p j
  have hA : (1:ℝ) ≤ 280*((p.e:ℝ)+1)+16388 := by
    have : (0:ℝ) ≤ (p.e:ℝ) := Nat.cast_nonneg _
    linarith
  have hpoly := SKSharp.BudgetScale.polylog_to_root hA 3
  refine Filter.Eventually.of_forall (fun k => ?_)
  filter_upwards [hpoly, SKSharp.BudgetScale.ell_tendsto.eventually_ge_atTop (2:ℝ)] with N hpolyN hell2
  intro R hF
  obtain ⟨hN2, hDN, -⟩ := hF
  have hNpos : 0 < N := by omega
  have hx1 : (1:ℝ) ≤ SKSharp.BudgetScale.ell N := by linarith
  have hc1 : (1:ℝ) ≤ (SKSharp.BudgetScale.ell N)^(1/3:ℝ) :=
    Real.one_le_rpow hx1 (by norm_num)
  have hcx : (SKSharp.BudgetScale.ell N)^(1/3:ℝ) ≤ SKSharp.BudgetScale.ell N := by
    calc (SKSharp.BudgetScale.ell N)^(1/3:ℝ)
        ≤ (SKSharp.BudgetScale.ell N)^(1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = SKSharp.BudgetScale.ell N := Real.rpow_one _

  have hdep : R.m ≤ SKSharp.UpperFlank.shortResponseDepth N + 1 := by
    have h := R.depth
    rw [hDN] at h
    exact h
  have hsz := SKSharp.UpperFlank.shortResponseDepth_size hNpos
  have hdepR : (R.m:ℝ) ≤ (SKSharp.UpperFlank.shortResponseDepth N:ℝ) + 1 := by
    exact_mod_cast hdep
  have hmR : (R.m:ℝ)+1 ≤ 6*(SKSharp.BudgetScale.ell N)^(1/3:ℝ) := by
    linarith [hdepR, hsz, hc1]

  have hT : R.tailOrder = ⌈(SKSharp.BudgetScale.ell N)^3⌉₊ := by
    show ⌈(SKSharp.BudgetScale.ell R.D.N)^3⌉₊ = _
    rw [hDN]
  have hL : R.L = (SKSharp.BudgetScale.ell N)^32 := by
    show (SKSharp.BudgetScale.ell R.D.N)^32 = _
    rw [hDN]
  show 2 ≤ 2*(p.e+1)*(R.m+2) ∧ Even (2*(p.e+1)*(R.m+2)) ∧
    2*(2*(p.e+1)*(R.m+2)) ≤ 8*(p.e+1)*(R.m+1) ∧
    (R.m:ℝ)+1 ≤ 6*(SKSharp.BudgetScale.ell N)^(1/3:ℝ) ∧
    2 ≤ R.tailOrder ∧ 2 ≤ R.L ∧
    ((20*(2*(p.e+1)*(R.m+2))+2*R.tailOrder+16384:ℕ):ℝ) ≤ (SKSharp.BudgetScale.root N)⁻¹
  refine ⟨?_, ?_, ?_, hmR, ?_, ?_, ?_⟩
  · nlinarith [Nat.zero_le (p.e*R.m), Nat.zero_le R.m, Nat.zero_le p.e]
  · exact (even_two_mul (p.e+1)).mul_right (R.m+2)
  · nlinarith [Nat.zero_le (p.e*R.m), Nat.zero_le R.m]
  · rw [hT]
    have h8 : (2:ℝ) ≤ (SKSharp.BudgetScale.ell N)^3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hell2 3)
    have hc : (2:ℝ) ≤ ((⌈(SKSharp.BudgetScale.ell N)^3⌉₊ : ℕ) : ℝ) :=
      le_trans h8 (Nat.le_ceil _)
    exact_mod_cast hc
  · rw [hL]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hell2 32)
  · rw [hT]
    have hTc : ((⌈(SKSharp.BudgetScale.ell N)^3⌉₊ : ℕ) : ℝ) < (SKSharp.BudgetScale.ell N)^3 + 1 :=
      Nat.ceil_lt_add_one (pow_nonneg (by linarith) 3)
    have key := orderSum_le p.e R.m ((SKSharp.BudgetScale.ell N)^(1/3:ℝ))
      (SKSharp.BudgetScale.ell N) _ hc1 hcx hx1 hmR hTc
    push_cast
    linarith [key, hpolyN]

end SKSharp.Short.Proofs
