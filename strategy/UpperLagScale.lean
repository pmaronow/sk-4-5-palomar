module
public import UpperLagScore
public import LowerTwoPass

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

open LowerTruncation

theorem mesh_direction_scale {t : ℝ} (_ht : 0 < t) (k : ℕ) :
    meshDirectionBudget (432/t^14) (t^14) k = meshDirectionBudget 432 1 k * (t^14)^(k+2) := by
  unfold meshDirectionBudget
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by norm_num : (432:ℝ) ≠ 0),
    div_self (by norm_num : (432:ℝ) ≠ 0),one_pow,one_mul,
    mul_pow (t^14) (16*((k:ℝ)+2))]
  ring

theorem mesh_score_scale {t : ℝ} (ht : 0 < t) (h₁ : t ≤ 1) (k : ℕ) :
    meshScorePrice (432/t^14) (t^14) (1/t^4) (t^2) k ≤ meshScorePrice 432 1 1 1 k * t^(6*(k+2)) := by
  let A := (4*1*(1+((k:ℝ)+2)^2))^(k+2)
  let B := (2:ℝ)^(2*(k+2))
  let Y := meshDirectionBudget 432 1 k
  have hY : 0 ≤ Y := by unfold Y meshDirectionBudget; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hm : B ≤ B/(t^4)^(k+2) := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right hB (pow_le_one₀ (by positivity) (pow_le_one₀ ht.le h₁))
  have hC : (4*(1/t^4)*(1+((k:ℝ)+2)^2))^(k+2) = A/(t^4)^(k+2) := by
    unfold A
    rw [← div_pow]
    congr 1
    ring
  unfold meshScorePrice
  rw [hC,mesh_direction_scale ht,one_pow,div_one]
  refine le_trans (b := B*(A/(t^4)^(k+2) + B/(t^4)^(k+2))*(Y*(t^14)^(k+2))/(t^2)^(2*(k+2))) ?_ ?_
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right hm _) hB) (by positivity)) (by positivity)
  · rw [← add_div,← pow_mul,← pow_mul,← pow_mul]
    change _ ≤ B*(A+B)*Y*t^(6*(k+2))
    have he : t^(14*(k+2)) = t^(6*(k+2)) * t^(4*(k+2)) * t^(2*(2*(k+2))) := by
      rw [← pow_add,← pow_add]; congr 1; omega
    rw [he]
    exact le_of_eq (by field_simp)

theorem mesh_score_small (m : ℕ) :
    ∀ᶠ n in (atTop : Filter ℕ), let t := parameter n; meshScorePrice (432/t^14) (t^14) (1/t^4) (t^2) (64*m) ≤ radius n^m := by
  let k := 64*m
  let C := meshScorePrice 432 1 1 1 k
  filter_upwards [eventually_gt_atTop (0:ℕ),parameter_small_multiple (A := C)
    (p := 5*k+12) (by omega)] with n hn hc
  have ht := parameter_pos hn
  refine (mesh_score_scale ht (parameter_le hn) k).trans ?_
  rw [← parameter_pow,← pow_mul]
  change C * (parameter n)^(6*(k+2)) ≤ (parameter n)^k
  rw [show 6*(k+2) = 5*k+12+k by omega,pow_add,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hc

end
end SKSharp.Path
