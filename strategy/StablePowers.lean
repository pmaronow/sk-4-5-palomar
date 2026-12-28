module
public import Mathlib

@[expose] public section

namespace SKSharp
noncomputable section

theorem stablePower {x ρ β d W : ℝ} (hx : 1 ≤ x)
    (hρ : x^(-(4/25:ℝ)) ≤ ρ) (h1 : ρ ≤ 1)
    (hβ : β ≤ x^(1/1000:ℝ)) (hd : 0 ≤ d)
    (coarse : ρ*d ≤ x^(1/1000:ℝ)*x^(-(4/5:ℝ)))
    (width : W ≤ x^(1/1000:ℝ)*ρ^(-(1/5:ℝ))*
       (1 + (1+ρ*d/x^(-(4/5:ℝ)))^(1/5:ℝ)))
    (trace : ρ*d ≤ x^(1/1000:ℝ)*x⁻¹ + x^(1/1000:ℝ)*
       ((x*(x^(-(4/25:ℝ))/β))⁻¹ + W/(x*ρ))) :
    ρ*d ≤ 5*x^(-(4/5:ℝ))*(ρ/(x^(-(1/5:ℝ)))^2)^(-(1/10000:ℝ)) := by
  have hx0 := zero_lt_one.trans_le hx
  have hρ0 := (Real.rpow_pos_of_pos hx0 _).trans_le hρ
  have hp : 0 < x^(-(4/5:ℝ)) := by positivity
  have hm : 1 ≤ x^(1/1000:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hratio : 1 ≤ 1+ρ*d/x^(-(4/5:ℝ)) := le_add_of_nonneg_right (by positivity)
  have hr : 1 + (1+ρ*d/x^(-(4/5:ℝ)))^(1/5:ℝ) ≤ 3*x^(1/1000:ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hratio (show (1/5:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at hh
    linarith only [hh,(div_le_iff₀ hp).mpr coarse,hm]
  have hs : ρ^(-(1/5:ℝ)) ≤ x^(32/1000:ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hρ (by norm_num : -(1/5:ℝ) ≤ 0)).trans ?_
    rw [← Real.rpow_mul hx0.le]
    norm_num
  have hw' : W ≤ 3*x^(34/1000:ℝ) := by
    refine width.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hr
      (by positivity) (by positivity)).trans ?_)
    rw [show (34/1000:ℝ) = 1/1000 + 32/1000 + 1/1000 by norm_num,
      Real.rpow_add hx0,Real.rpow_add hx0]
    exact le_of_eq (by ring)
  have hi : (x * x^(-(4/25:ℝ)))⁻¹ = x^(-(840/1000:ℝ)) := by
    rw [show x * x^(-(4/25:ℝ)) = x^(1:ℝ) * x^(-(4/25:ℝ)) by rw [Real.rpow_one],
      ← Real.rpow_add hx0, ← Real.rpow_neg hx0.le]
    norm_num
  have ht : (x*(x^(-(4/25:ℝ))/β))⁻¹ ≤ x^(-(806/1000:ℝ)) := by
    rw [← mul_div_assoc, inv_div, div_eq_mul_inv, hi]
    refine (mul_le_mul_of_nonneg_right hβ (by positivity)).trans ?_
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hw'' : W/(x*ρ) ≤ 3*x^(-(806/1000:ℝ)) := by
    rw [div_eq_mul_inv]
    have hinv := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hρ hx0.le)
    rw [one_div,one_div] at hinv
    refine (mul_le_mul hw' hinv (by positivity) (by positivity)).trans ?_
    rw [hi,mul_assoc, ← Real.rpow_add hx0]
    norm_num
  have hn : x⁻¹ ≤ x^(-(806/1000:ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hs1 : ρ*d ≤ 5*x^(-(805/1000:ℝ)) := by
    refine trace.trans ((add_le_add (mul_le_mul_of_nonneg_left hn (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add ht hw'') (by positivity))).trans ?_)
    rw [show -(805/1000:ℝ) = 1/1000 + -(806/1000) by norm_num,Real.rpow_add hx0]
    exact le_of_eq (by ring)
  have ha : ρ/(x^(-(1/5:ℝ)))^2 ≤ x := by
    rw [← Real.rpow_mul_natCast hx0.le,div_eq_mul_inv,← Real.rpow_neg hx0.le]
    refine (mul_le_of_le_one_left (by positivity) h1).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hx (show -(-(1/5:ℝ)*((2:ℕ):ℝ)) ≤ 1
      by norm_num)).trans_eq (Real.rpow_one _)
  rw [mul_assoc]
  refine hs1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by positivity) ha (by norm_num : -(1/10000:ℝ) ≤ 0)) hp.le)
  rw [← Real.rpow_add hx0]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem thermalPower {x ρ β : ℝ} (hx : 1 ≤ x) (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hb : 1 < β) :
    ρ * (x^(1/1000:ℝ) / (x * (β^2*ρ) * (x^(-(4/25:ℝ))/β))) ≤
      x^(-(4/5:ℝ))*(ρ/(x^(-(1/5:ℝ)))^2)^(-(1/10000:ℝ)) := by
  have hx0 := zero_lt_one.trans_le hx
  have hb0 := zero_lt_one.trans hb
  have ha : ρ/(x^(-(1/5:ℝ)))^2 ≤ x := by
    rw [← Real.rpow_mul_natCast hx0.le,div_eq_mul_inv,← Real.rpow_neg hx0.le]
    refine (mul_le_of_le_one_left (by positivity) h1).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hx (show -(-(1/5:ℝ)*((2:ℕ):ℝ)) ≤ 1
      by norm_num)).trans_eq (Real.rpow_one _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by positivity) ha (by norm_num : -(1/10000:ℝ) ≤ 0)) (by positivity))
  rw [← Real.rpow_add hx0]
  calc
    _ = x^(1/1000:ℝ) / (x * x^(-(4/25:ℝ))) / β := by field_simp
    _ ≤ x^(1/1000:ℝ) / (x * x^(-(4/25:ℝ))) := div_le_self (by positivity) hb.le
    _ ≤ _ := by
      rw [show x * x^(-(4/25:ℝ)) = x^(1:ℝ) * x^(-(4/25:ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hx0, div_eq_mul_inv,← Real.rpow_neg hx0.le,← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem middleAlgebra {B ρ obj d V W mismatch price K P : ℝ}
    (hB : 0 ≤ B) (hObj : 0 ≤ obj)
    (identity : d = V + W + mismatch)
    (penalty : obj + B * ρ / 4 * mismatch ≤ B * ρ / 4 * price)
    (thermal : ρ * W ≤ P)
    (variance : ρ * (price + V) ≤ K * P + ρ * d / 2) :
    obj + ρ * (B / 4 * d) ≤ (B / 2 * (K+1)) * P := by
  linarith only [hObj,penalty,mul_le_mul_of_nonneg_left thermal hB,
    mul_le_mul_of_nonneg_left variance hB,congrArg (fun a => B*ρ*a) identity]

end
end SKSharp
