module
public import UWindowScale
public import URankSchedule

@[expose] public section

namespace SKSharp.UpperFlank
noncomputable section

theorem sharp_price_of_ratios {r A M n m L T C₁ C₂ C₃ : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hM : 0 < M) (hn : 0 < n)
    (hm : 0 ≤ m) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hCount : n/M ≤ C₁*r^2*A^(-(1023/1000:ℝ)))
    (hLog : 1+m*T*M/(512*n) ≤ C₂*A^2)
    (hShape : L^2*m/M^2 ≤ C₃*r^6*A^(-(3003/1000:ℝ))) :
    1024*n/M*Real.log (1+m*T*M/(512*n)) +
        (512*4^(2/3:ℝ))*M^(-(2/3:ℝ))*L^(2/3:ℝ)*m^(1/3:ℝ) ≤
      (102400*C₁*C₂^(1/100:ℝ)+512*4^(2/3:ℝ)*C₃^(1/3:ℝ))*r^2*A^(-(1001/1000:ℝ)) := by
  have hA₀ := zero_lt_one.trans_le hA
  have hArg : 1 ≤ 1+m*T*M/(512*n) := le_add_of_nonneg_right (by positivity)
  have hLog' : Real.log (1+m*T*M/(512*n)) ≤ 100*C₂^(1/100:ℝ)*A^(1/50:ℝ) := by
    refine (Real.log_le_rpow_div (zero_le_one.trans hArg) (by norm_num : (0:ℝ)<1/100)).trans ?_
    refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (zero_le_one.trans hArg) hLog (by norm_num))
      (by norm_num : (0:ℝ)≤1/100)).trans_eq ?_
    rw [Real.mul_rpow hC₂ (sq_nonneg A),← Real.rpow_natCast A 2,← Real.rpow_mul hA₀.le]
    norm_num
    ring
  have hNoise : 1024*n/M*Real.log (1+m*T*M/(512*n)) ≤
      (102400*C₁*C₂^(1/100:ℝ))*r^2*A^(-(1001/1000:ℝ)) := by
    calc
      _ = 1024*(n/M*Real.log (1+m*T*M/(512*n))) := by ring
      _ ≤ 1024*((C₁*r^2*A^(-(1023/1000:ℝ)))*(100*C₂^(1/100:ℝ)*A^(1/50:ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hCount hLog' (Real.log_nonneg hArg) (by positivity)) (by norm_num)
      _ = (102400*C₁*C₂^(1/100:ℝ))*r^2*(A^(-(1023/1000:ℝ))*A^(1/50:ℝ)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hA₀]
        gcongr
        norm_num
  have hIdentity : M^(-(2/3:ℝ))*L^(2/3:ℝ)*m^(1/3:ℝ) = (L^2*m/M^2)^(1/3:ℝ) := by
    rw [Real.div_rpow (by positivity) (sq_nonneg M),Real.mul_rpow (sq_nonneg L) hm,
      ← Real.rpow_natCast L 2,← Real.rpow_natCast M 2,← Real.rpow_mul hL,← Real.rpow_mul hM.le,
      Real.rpow_neg hM.le]
    norm_num
    ring
  have hShape' : (L^2*m/M^2)^(1/3:ℝ) ≤ C₃^(1/3:ℝ)*r^2*A^(-(1001/1000:ℝ)) := by
    refine (Real.rpow_le_rpow (by positivity) hShape (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hA₀.le _),
      Real.mul_rpow hC₃ (by positivity),← Real.rpow_natCast r 6,
      ← Real.rpow_mul hr.le,← Real.rpow_mul hA₀.le]
    norm_num
  calc
    _ = 1024*n/M*Real.log (1+m*T*M/(512*n)) +
        (512*4^(2/3:ℝ))*(M^(-(2/3:ℝ))*L^(2/3:ℝ)*m^(1/3:ℝ)) := by ring
    _ ≤ _ := by
      rw [hIdentity]
      calc
        _ ≤ (102400*C₁*C₂^(1/100:ℝ))*r^2*A^(-(1001/1000:ℝ)) +
            (512*4^(2/3:ℝ))*(C₃^(1/3:ℝ)*r^2*A^(-(1001/1000:ℝ))) := by
          exact add_le_add hNoise (mul_le_mul_of_nonneg_left hShape' (by positivity))
        _ = _ := by ring

theorem discard_side_condition {r A : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hA : 1 ≤ A) (hAr : A ≤ r^(-(7/20:ℝ))) : r*A^(19/10:ℝ) ≤ 1 := by
  have h := Real.rpow_le_rpow (zero_le_one.trans hA) hAr (by norm_num : (0:ℝ) ≤ 19/10)
  rw [← Real.rpow_mul hr.le] at h
  refine (mul_le_mul_of_nonneg_left h hr.le).trans ?_
  calc
    r*r^(-(7/20:ℝ)*(19/10:ℝ)) = r^(1:ℝ)*r^(-(7/20:ℝ)*(19/10:ℝ)) := by rw [Real.rpow_one]
    _ = r^(67/200:ℝ) := by rw [← Real.rpow_add hr]; norm_num
    _ ≤ 1 := Real.rpow_le_one hr.le hr₁ (by norm_num)

end
end SKSharp.UpperFlank
