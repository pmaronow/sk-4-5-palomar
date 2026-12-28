module
public import UFarPowers
public import UActualClock
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Filter Set MeasureTheory SKUpper

namespace SKSharp
noncomputable section

open private radius_rpow from UFarActual

theorem nearTaylorScale_price {r A M v Δ C : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hAmax : A ≤ r^(-(6/5:ℝ))) (hM : r^(-(3:ℝ))*A ≤ M)
    (hv : A^(-(501/500:ℝ)) ≤ v) (hC : 0 ≤ C)
    (hΔ : Δ ≤ C*M^(-(2/15:ℝ))) :
    (1+Δ/v)/M ≤ (1+C)*r^3*A^(-(23/50:ℝ)) := by
  have ha := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos ha _).trans_le hv
  have hB : 0 < r^(-(3:ℝ))*A := by positivity
  have hM₀ := hB.trans_le hM
  have hWidth : (r^(-(3:ℝ))*A)^(-(2/15:ℝ)) = r^(2/5:ℝ)*A^(-(2/15:ℝ)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) ha.le, ← Real.rpow_mul hr.le]
    norm_num
  have hΔ' := hΔ.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hB hM (by norm_num : -(2/15:ℝ) ≤ 0)) hC)
  rw [hWidth] at hΔ'
  have hR : r^(2/5:ℝ) ≤ A^(-(1/3:ℝ)) := by
    have hi := Real.rpow_le_rpow_of_nonpos ha hAmax (by norm_num : -(1/3:ℝ) ≤ 0)
    rwa [← Real.rpow_mul hr.le,show (-(6/5:ℝ))*(-(1/3)) = 2/5 by norm_num] at hi
  have hRatio : Δ/v ≤ C*A^(27/50:ℝ) := calc
    _ ≤ (C*(r^(2/5:ℝ)*A^(-(2/15:ℝ))))/(A^(-(501/500:ℝ))) :=
      (div_le_div_of_nonneg_right hΔ' hv₀.le).trans
        (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ha _) hv)
    _ ≤ (C*(A^(-(1/3:ℝ))*A^(-(2/15:ℝ))))/(A^(-(501/500:ℝ))) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg ha.le _)) hC) (Real.rpow_nonneg ha.le _)
    _ = C*A^(803/1500:ℝ) := by
      rw [mul_div_assoc,← Real.rpow_add ha,div_eq_mul_inv,← Real.rpow_neg ha.le,← Real.rpow_add ha]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hC
  have hNum : 1+Δ/v ≤ (1+C)*A^(27/50:ℝ) := by
    rw [add_mul,one_mul]
    exact add_le_add (Real.one_le_rpow hA (by norm_num)) hRatio
  calc
    _ ≤ (1+C)*A^(27/50:ℝ)/(r^(-(3:ℝ))*A) :=
      (div_le_div_of_nonneg_right hNum hM₀.le).trans
        (div_le_div_of_nonneg_left (by positivity) hB hM)
    _ = _ := by
      rw [div_eq_mul_inv,mul_inv_rev,← Real.rpow_neg hr.le,← Real.rpow_neg_one A,
        show -( -(3:ℝ)) = 3 by norm_num,show r^(3:ℝ)=r^3 by norm_num]
      calc
        _ = (1+C)*r^3*(A^(27/50:ℝ)*A^(-1:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add ha,show 27/50+(-1:ℝ)=-(23/50) by norm_num]

theorem eventual_logSize_le_relative_rpow {ε δ k : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hk : 0 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, (radius n)^(-ε) ≤ A → logSize n^k ≤ A^δ := by
  obtain ⟨N,hN⟩ := native.decay k (ε*δ/5) 1 hk (by positivity) (by norm_num)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  intro A hA
  have hn0 : 0 < n := by omega
  have hD := (hN n (by omega)).2
  have heq : (radius n)^(-(ε*δ)) = (n:ℝ)^(ε*δ/5) := by
    rw [radius_rpow hn0]
    ring_nf
  have hL : logSize n^k ≤ (n:ℝ)^(ε*δ/5) := by
    apply (le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) (-(ε*δ/5))))
    refine hD.trans_eq ?_
    rw [← Real.rpow_add (Nat.cast_pos.mpr hn0),add_neg_cancel,Real.rpow_zero]
  calc
    _ ≤ (n:ℝ)^(ε*δ/5) := hL
    _ = ((radius n)^(-ε))^δ := by
      rw [← Real.rpow_mul (radius_pos hn0).le,neg_mul,heq]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (radius_pos hn0).le _) hA hδ.le

end
end SKSharp
