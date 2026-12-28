module
public import UShortNormalizedSquares
public import UShortProductScale
import all UShortProductScale
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

open private real_nat_le_two_pow from UShortProductScale

theorem normalized_history_coefficient {c : ℝ} {k m : ℕ}
    (hc : c ≤ (2:ℝ)^(k*(m+1)^2)) :
    4*(m:ℝ)^2*(2:ℝ)^(2*m)*(8+(m:ℝ)*c) ≤ (2:ℝ)^((k+6)*(m+1)^2) := by
  let d := k*(m+1)^2
  have hm := real_nat_le_two_pow m
  have hD : 0 ≤ (2:ℝ)^d := by positivity
  have hM : (m:ℝ)*c ≤ (2:ℝ)^(m+d) := by
    rw [pow_add]
    calc
      _ ≤ (m:ℝ)*(2:ℝ)^d := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hD
  have hS : (8:ℝ)+(m:ℝ)*c ≤ (2:ℝ)^(4+m+d) := by
    have h8 : (8:ℝ) ≤ (2:ℝ)^(3+m+d) := by
      rw [show (8:ℝ)=2^3 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h' : (2:ℝ)^(m+d) ≤ (2:ℝ)^(3+m+d) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (add_le_add h8 (hM.trans h')).trans_eq (by
      rw [show 4+m+d=3+m+d+1 by omega,pow_succ,mul_two])
  have hD' : 2+2*m+2*m+(4+m+d) ≤ (k+6)*(m+1)^2 := by
    rw [show (k+6)*(m+1)^2 = (2+2*m+2*m+(4+m+d))+(6*m^2+7*m) by unfold d; ring]
    exact Nat.le_add_right _ _
  calc
    _ ≤ 4*((2:ℝ)^m)^2*(2:ℝ)^(2*m)*(2:ℝ)^(4+m+d) := by
      have hB : 0 ≤ (8+(m:ℝ)*c) ∨ 8+(m:ℝ)*c < 0 := le_or_gt 0 _
      rcases hB with hp|hp
      · exact mul_le_mul ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) (by norm_num)) (by positivity)))
          hS hp (by positivity)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp.le).trans (by positivity)
    _ = (2:ℝ)^(2+2*m+2*m+(4+m+d)) := by
      rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,Nat.mul_comm m 2,← pow_add,← pow_add,← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hD'

theorem normalized_history_scale {r A M c : ℝ} {k m : ℕ}
    (hr : 0 < r) (hA : 1 ≤ A) (hM : 0 < M) (hc₀ : 0 ≤ c)
    (hc : c ≤ (2:ℝ)^(k*(m+1)^2)) :
    let W := width r A
    let H := rankWidth r A
    (4*(m:ℝ)*H⁻¹ ^ 2*(2:ℝ)^(2*m))*((m:ℝ)*(8+(m:ℝ)*c)*A^6/M) ≤
      (2:ℝ)^((k+6)*(m+1)^2)*A^8/(M*W^2) := by
  dsimp only
  let W := width r A
  let H := rankWidth r A
  let C := 4*(m:ℝ)^2*(2:ℝ)^(2*m)*(8+(m:ℝ)*c)
  have hC : 0 ≤ C := by unfold C; positivity
  have hW : 0 < W := by unfold W width; positivity
  have h := inverse_clip_width_le hr hA
  change H⁻¹ ^ 2 ≤ A^2/W^2 at h
  calc
    _ = (C*A^6/M)*(H⁻¹)^2 := by unfold C H; ring
    _ ≤ (C*A^6/M)*(A^2/W^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = C*A^8/(M*W^2) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (normalized_history_coefficient hc) (by positivity))
      (by positivity)

end
end SKSharp.UpperFlank
