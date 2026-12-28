module
public import UShortLinkedHigh
import all UShortLinkedEnergy
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

open private linkedEnvelope_nonneg linkedLocalCost_nonneg from UShortLinkedEnergy

theorem linkedHighCoefficient_nonneg (β top C : ℝ) (hC : 1 ≤ C) (J : ℕ) :
    0 ≤ linkedHighCoefficient β top C J := by
  unfold linkedHighCoefficient
  exact mul_nonneg (by positivity [hC])
    (mul_nonneg (mul_nonneg (linkedLocalCost_nonneg (by positivity [energyConstant_pos (tailConstant top C)]))
      (pow_nonneg (mul_nonneg (linkedEnvelope_nonneg top C) (by positivity)) _)) (sq_nonneg _))

private theorem real_nat_le_two_pow (n : ℕ) : (n:ℝ) ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,h]

theorem linkedHighCoefficient_exp (β top C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℕ, ∀ J : ℕ, linkedHighCoefficient β top C J ≤ (2:ℝ)^(K*(J+1)^2) := by
  let Q := (1024*energyConstant (tailConstant top C))*(2:ℝ)^7
  let B := rawEnvelopeCoefficient top C
  let F := 8*(1+6*C)*(localEnergyCoefficient Q*β^2)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max B F) (by norm_num : (1:ℝ)<2)
  have hb : B ≤ (2:ℝ)^k := (le_max_left _ _).trans hk.le
  have hf : F ≤ (2:ℝ)^k := (le_max_right _ _).trans hk.le
  have hb₀ : 0 ≤ B := linkedEnvelope_nonneg top C
  have hq : 0 ≤ Q := by unfold Q; positivity [energyConstant_pos (tailConstant top C)]
  have hf₀ : 0 ≤ F := by unfold F; positivity [hC,linkedLocalCost_nonneg hq]
  refine ⟨2*k+56,fun J => ?_⟩
  have hL : B*((4*J:ℕ):ℝ)^7 ≤ (2:ℝ)^(k+28*J) := by
    have h := (mul_le_mul hb (pow_le_pow_left₀ (Nat.cast_nonneg _) (real_nat_le_two_pow (4*J)) 7)
      (by positivity) (by positivity))
    refine h.trans_eq ?_
    rw [← pow_mul,← pow_add]
    congr 1
    omega
  have hJ : k+(k+28*J)*(2*J) ≤ (2*k+56)*(J+1)^2 := by
    have hEq : (2*k+56)*(J+1)^2 =
        (k+(k+28*J)*(2*J))+(2*k*J^2+2*k*J+k+112*J+56) := by ring
    rw [hEq]
    exact Nat.le_add_right _ _
  calc
    _ = F*(B*((4*J:ℕ):ℝ)^7)^(2*J) := by unfold linkedHighCoefficient F Q B; ring
    _ ≤ (2:ℝ)^k*((2:ℝ)^(k+28*J))^(2*J) := mul_le_mul hf
      (pow_le_pow_left₀ (by positivity) hL _) (by positivity) (by positivity)
    _ ≤ _ := by rw [← pow_mul,← pow_add]; exact pow_le_pow_right₀ (by norm_num) hJ

theorem width_le_rankWidth_mul {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) :
    width r A ≤ rankWidth r A*A := by
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  unfold width rankWidth
  have hMul : A^(1/250:ℝ)*A = A^(1/250+1:ℝ) := by
    calc
      _ = A^(1/250:ℝ)*A^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := (Real.rpow_add hA₀ _ _).symm
  rw [mul_assoc,hMul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le

theorem inverse_clip_width_le {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) :
    (rankWidth r A)⁻¹ ^ 2 ≤ A^2/(width r A)^2 := by
  let H := rankWidth r A
  let W := width r A
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hW : 0 < W := by unfold W width; positivity
  have h := pow_le_pow_left₀ hW.le (width_le_rankWidth_mul hr hA) 2
  change H⁻¹ ^ 2 ≤ A^2/W^2
  apply (le_div_iff₀ (sq_pos_of_pos hW)).mpr
  rw [inv_pow,inv_mul_eq_div]
  exact (div_le_iff₀ (sq_pos_of_pos hH)).mpr (h.trans_eq (by ring))

end
end SKSharp.UpperFlank
