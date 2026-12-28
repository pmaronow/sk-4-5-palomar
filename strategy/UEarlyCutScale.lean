module
public import UCapPower
public import UEarlyCutHulls

@[expose] public section

open SKUpper

namespace SKSharp.UpperFlank
noncomputable section

private theorem cut_good_factor {A v L : ℝ} (hA : 0 < A) (hv : 0 < v) (hL : 0 ≤ L) :
    A^(1/3:ℝ)*v^(-(2/3:ℝ))*L^(2/3:ℝ)*(2*v)^(1/3:ℝ) =
      (2*A*L^2/v)^(1/3:ℝ) := by
  rw [Real.div_rpow (by positivity) hv.le, Real.mul_rpow (by positivity : 0 ≤ 2*A) (sq_nonneg L),
    Real.mul_rpow (by norm_num : (0:ℝ)≤2) hA.le,
    ← Real.rpow_natCast L 2,← Real.rpow_mul hL,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hv.le]
  rw [Nat.cast_ofNat,show (2:ℝ)*(1/3)=2/3 by norm_num]
  calc
    _ = (2:ℝ)^(1/3:ℝ)*A^(1/3:ℝ)*L^(2/3:ℝ)*(v^(-(2/3:ℝ))*v^(1/3:ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hv,show -(2/3:ℝ)+1/3=-(1/3) by norm_num,Real.rpow_neg hv.le]
      simp only [div_eq_mul_inv]

private theorem cut_bad_factor {A v G z : ℝ} (hA : 0 < A) (hv : 0 < v) (hG : 0 ≤ G) (hz : 0 ≤ z) :
    A^(1/3:ℝ)*v^(-(2/3:ℝ))*(G*v)^(2/3:ℝ)*z^(1/3:ℝ) =
      (A*G^2*z)^(1/3:ℝ) := by
  rw [Real.mul_rpow (by positivity) hz,Real.mul_rpow hA.le (sq_nonneg G),
    ← Real.rpow_natCast G 2,← Real.rpow_mul hG,Real.mul_rpow hG hv.le]
  rw [Nat.cast_ofNat,show (2:ℝ)*(1/3)=2/3 by norm_num]
  calc
    _ = A^(1/3:ℝ)*G^(2/3:ℝ)*z^(1/3:ℝ)*(v^(-(2/3:ℝ))*v^(2/3:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hv,neg_add_cancel,Real.rpow_zero,mul_one]

theorem cut_sublevel_normalization {r A M v L G z : ℝ} (hr : 0 < r) (hA : 0 < A)
    (hClock : r^(-(3:ℝ))*A ≤ M) (hv : 0 < v) (hL : 0 ≤ L) (hG : 0 ≤ G) (hz : 0 ≤ z) :
    let C := (512:ℝ)*4^(2/3:ℝ)
    (r^2*A)*(C*(M*v)^(-(2/3:ℝ))*
      (L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(G*v)^(2/3:ℝ)*z^(1/3:ℝ))) ≤
      C*r^4*((2*A*L^2/v)^(1/3:ℝ)+(A*G^2*z)^(1/3:ℝ)) := by
  intro C
  have hM : 0 < M := (mul_pos (Real.rpow_pos_of_pos hr _) hA).trans_le hClock
  rw [Real.mul_rpow hM.le hv.le]
  calc
    _ = C*((r^2*A)*M^(-(2/3:ℝ)))*(v^(-(2/3:ℝ))*
        (L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(G*v)^(2/3:ℝ)*z^(1/3:ℝ))) := by ring
    _ ≤ C*(r^4*A^(1/3:ℝ))*(v^(-(2/3:ℝ))*
        (L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(G*v)^(2/3:ℝ)*z^(1/3:ℝ))) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pressureClock_cubic_bound hr hA hClock) (by unfold C; positivity))
        (by positivity)
    _ = _ := by
      rw [show C*(r^4*A^(1/3:ℝ))*(v^(-(2/3:ℝ))*
            (L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(G*v)^(2/3:ℝ)*z^(1/3:ℝ))) =
          C*r^4*(A^(1/3:ℝ)*v^(-(2/3:ℝ))*L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+
            A^(1/3:ℝ)*v^(-(2/3:ℝ))*(G*v)^(2/3:ℝ)*z^(1/3:ℝ)) by ring,
        cut_good_factor hA hv hL,cut_bad_factor hA hv hG hz]

theorem early_cut_cube_absorption {X R W : ℝ} (hX : 0 ≤ X) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (h : X ≤ R+W*(1+(1+X)^(1/3:ℝ))) :
    X ≤ 2*R+4*W+(4*W)^(3/2:ℝ) := by
  by_cases hLittle : X ≤ 1
  · have hr : (1+X)^(1/3:ℝ) ≤ 2 := by
      calc _ ≤ (2:ℝ)^(1/3:ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ ≤ 2 := by
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
            (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have hB := h.trans (add_le_add (le_refl R) (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hr) hW))
    linarith only [hB,hW,hR,Real.rpow_nonneg (show 0 ≤ (4:ℝ)*W by positivity) (3/2:ℝ)]
  · have hBig : 1 ≤ X := le_of_not_ge hLittle
    have hXp := zero_lt_one.trans_le hBig
    have hr : (1+X)^(1/3:ℝ) ≤ 2*X^(1/3:ℝ) := by
      calc _ ≤ (2*X)^(1/3:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = (2:ℝ)^(1/3:ℝ)*X^(1/3:ℝ) := Real.mul_rpow (by norm_num) hX
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
            (by norm_num : (1/3:ℝ)≤1)).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg hX _)
    by_cases hNoise : X ≤ 2*(R+W)
    · linarith only [hNoise,hW,Real.rpow_nonneg (show 0 ≤ (4:ℝ)*W by positivity) (3/2:ℝ)]
    · have hBound : X ≤ 4*W*X^(1/3:ℝ) := by
        have := h.trans (add_le_add (le_refl R) (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hr) hW))
        linarith only [this,lt_of_not_ge hNoise]
      have hExp : X^(2/3:ℝ)*X^(1/3:ℝ)=X := by rw [← Real.rpow_add hXp]; norm_num
      have hRpow : X^(2/3:ℝ) ≤ 4*W := by
        apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hXp (1/3:ℝ))
        rw [hExp]
        exact hBound
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg hX (2/3:ℝ)) hRpow (by norm_num : 0≤(3/2:ℝ))
      rw [← Real.rpow_mul hX,show (2/3:ℝ)*(3/2)=1 by norm_num,Real.rpow_one] at hh
      linarith only [hh,hR,hW]

end
end SKSharp.UpperFlank
