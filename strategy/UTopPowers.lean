module
public import UCapPower
public import UReferenceControls

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem top_primitive_tail_power {r A E ε : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hA : 1 ≤ A) (htime : A ≤ r^(-(7/20:ℝ))) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hPrice : ε ≤ Real.sqrt ((E*r^2)/(A^(-(13/25:ℝ))/2))/(A^(-(13/25:ℝ))/2)) :
    ε ≤ Real.sqrt (8*E)*r^(7/10:ℝ) := by
  let l := A^(-(13/25:ℝ))
  have hAp := zero_lt_one.trans_le hA
  have hl : 0 < l := Real.rpow_pos_of_pos hAp _
  have hh := half_pos hl
  have hPow : r^2/l^3 ≤ r^(7/5:ℝ) := by
    have hL : (A^(-(13/25:ℝ)))^3 = A^(-(39/25:ℝ)) := by
      rw [← Real.rpow_natCast (A^(-(13/25:ℝ))) 3,← Real.rpow_mul hAp.le]
      norm_num
    have hA' := Real.rpow_le_rpow (zero_le_one.trans hA) htime (by norm_num : 0 ≤ (39/25:ℝ))
    change r^2/(A^(-(13/25:ℝ)))^3 ≤ _
    rw [hL,Real.rpow_neg hAp.le,div_eq_mul_inv,inv_inv]
    calc
      _ ≤ r^2*((r^(-(7/20:ℝ)))^(39/25:ℝ)) := mul_le_mul_of_nonneg_left hA' (sq_nonneg _)
      _ ≤ _ := by
        rw [← Real.rpow_mul hr.le,← Real.rpow_natCast r 2,← Real.rpow_add hr]
        exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num)
  have hS : ε^2 ≤ 8*E*(r^2/l^3) := by
    have h := pow_le_pow_left₀ hε hPrice 2
    change ε^2 ≤ (Real.sqrt ((E*r^2)/(l/2))/(l/2))^2 at h
    rw [div_pow,Real.sq_sqrt (by positivity : 0 ≤ (E*r^2)/(l/2))] at h
    exact h.trans_eq (by field_simp [hl.ne']; ring)
  apply (sq_le_sq₀ hε (by positivity : 0 ≤ Real.sqrt (8*E)*r^(7/10:ℝ))).1
  refine (hS.trans (mul_le_mul_of_nonneg_left hPow (by positivity))).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 8*E),
    ← Real.rpow_natCast (r^(7/10:ℝ)) 2,← Real.rpow_mul hr.le]
  norm_num

theorem top_interval_shape_power {r A M v d m : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hM : r^(-(3:ℝ))*A ≤ M) (hd : 0 < d) (hv : d ≤ v) (hm : 0 ≤ m ∧ m ≤ 1) :
    let l := A^(-(13/25:ℝ))
    (r^2*A)*((8*l/(M*v))^(2/3:ℝ)*m^(1/3:ℝ)) ≤
      (8/d)^(2/3:ℝ)*(r^4*A^(-(1/75:ℝ))) := by
  intro l
  have hAp := zero_lt_one.trans_le hA
  have hM₀ : 0 < M := (mul_pos (Real.rpow_pos_of_pos hr _) hAp).trans_le hM
  have hv₀ := hd.trans_le hv
  have hl : 0 < l := Real.rpow_pos_of_pos hAp _
  have hDiv : 8*l/(M*v) ≤ (8/d)*(l/M) := by
    refine (div_le_div_of_nonneg_left (by positivity) (mul_pos hM₀ hd)
      (mul_le_mul_of_nonneg_left hv hM₀.le)).trans_eq ?_
    ring
  have hPow := Real.rpow_le_rpow (by positivity) hDiv (by norm_num : 0 ≤ (2/3:ℝ))
  have hOne := Real.rpow_le_one hm.1 hm.2 (by norm_num : (0:ℝ)≤1/3)
  have hEq : ((8/d)*(l/M))^(2/3:ℝ) =
      (8/d)^(2/3:ℝ)*A^(-(26/75:ℝ))*M^(-(2/3:ℝ)) := by
    rw [Real.mul_rpow (by positivity : 0 ≤ 8/d) (by positivity : 0 ≤ l/M),
      Real.div_rpow hl.le hM₀.le,Real.rpow_neg hM₀.le,div_eq_mul_inv]
    unfold l
    rw [← Real.rpow_mul hAp.le,show (-(13/25:ℝ))*(2/3)=-(26/75) by norm_num]
    ring
  calc
    _ ≤ (r^2*A)*((8/d)*(l/M))^(2/3:ℝ) :=
      mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hOne).trans hPow)
        (by positivity)
    _ = (8/d)^(2/3:ℝ)*((r^2*A)*M^(-(2/3:ℝ)))*A^(-(26/75:ℝ)) := by rw [hEq]; ring
    _ ≤ (8/d)^(2/3:ℝ)*(r^4*A^(1/3:ℝ))*A^(-(26/75:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pressureClock_cubic_bound hr hAp hM)
        (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hAp.le _)
    _ = _ := by
      have h : A^(1/3:ℝ)*A^(-(26/75:ℝ)) = A^(-(1/75:ℝ)) := by
        rw [← Real.rpow_add hAp,show (1/3:ℝ)+ -(26/75) = -(1/75) by norm_num]
      linear_combination (8/d)^(2/3:ℝ)*r^4*h

theorem top_exterior_shape_power {r A M v d m K : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hLate : A ≤ r^(-(7/20:ℝ))) (hM : r^(-(3:ℝ))*A ≤ M) (hd : 0 < d) (hv : d ≤ v)
    (hK : 0 ≤ K) (hm : 0 ≤ m ∧ m ≤ K*r^(7/10:ℝ)) :
    (r^2*A)*((1/(M*v))^(2/3:ℝ)*m^(1/3:ℝ)) ≤
      (1/d)^(2/3:ℝ)*K^(1/3:ℝ)*(r^4*A^(-(1/3:ℝ))) := by
  have hAp := zero_lt_one.trans_le hA
  have hM₀ : 0 < M := (mul_pos (Real.rpow_pos_of_pos hr _) hAp).trans_le hM
  have hv₀ := hd.trans_le hv
  have hDiv : 1/(M*v) ≤ (1/d)*(1/M) := by
    refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (mul_pos hM₀ hd)
      (mul_le_mul_of_nonneg_left hv hM₀.le)).trans_eq ?_
    ring
  have hPow := Real.rpow_le_rpow (by positivity) hDiv (by norm_num : 0 ≤ (2/3:ℝ))
  have hmPow : m^(1/3:ℝ) ≤ K^(1/3:ℝ)*A^(-(2/3:ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos hAp hLate (by norm_num : -(2/3:ℝ)≤0)
    rw [← Real.rpow_mul hr.le,show (-(7/20:ℝ))*(-(2/3))=7/30 by norm_num] at h
    calc
      _ ≤ (K*r^(7/10:ℝ))^(1/3:ℝ) := Real.rpow_le_rpow hm.1 hm.2 (by norm_num)
      _ = K^(1/3:ℝ)*r^(7/30:ℝ) := by
        rw [Real.mul_rpow hK (Real.rpow_nonneg hr.le _),← Real.rpow_mul hr.le]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hK _)
  have hEq : ((1/d)*(1/M))^(2/3:ℝ) = (1/d)^(2/3:ℝ)*M^(-(2/3:ℝ)) := by
    rw [Real.mul_rpow (by positivity : 0 ≤ 1/d) (by positivity : 0 ≤ 1/M),one_div M,
      ← Real.rpow_neg_one M,← Real.rpow_mul hM₀.le,show (-(1:ℝ))*(2/3)=-(2/3) by norm_num]
  rw [hEq] at hPow
  calc
    _ ≤ (r^2*A)*(((1/d)^(2/3:ℝ)*M^(-(2/3:ℝ)))*(K^(1/3:ℝ)*A^(-(2/3:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hPow hmPow (Real.rpow_nonneg hm.1 _) (by positivity)) (by positivity)
    _ = ((1/d)^(2/3:ℝ)*K^(1/3:ℝ))*((r^2*A)*M^(-(2/3:ℝ)))*A^(-(2/3:ℝ)) := by ring
    _ ≤ ((1/d)^(2/3:ℝ)*K^(1/3:ℝ))*(r^4*A^(1/3:ℝ))*A^(-(2/3:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pressureClock_cubic_bound hr hAp hM)
        (by positivity)) (Real.rpow_nonneg hAp.le _)
    _ = _ := by
      have h : A^(1/3:ℝ)*A^(-(2/3:ℝ)) = A^(-(1/3:ℝ)) := by
        rw [← Real.rpow_add hAp,show (1/3:ℝ)+ -(2/3) = -(1/3) by norm_num]
      linear_combination (1/d)^(2/3:ℝ)*K^(1/3:ℝ)*r^4*h

end
end SKSharp.UpperFlank
