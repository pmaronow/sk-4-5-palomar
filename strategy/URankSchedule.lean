module
public import URankShiftGeometry
public import URankGood
public import LowerDepthScale

@[expose] public section

open MeasureTheory Set SKUpper Filter

namespace SKSharp.UpperFlank
noncomputable section

def upperShiftExponent : ℕ := 10000000

def upperShift (r A : ℝ) (i : ℕ) :=
  r*A^upperShiftExponent*(2:ℝ)^(32*(i+1)^2)

def upperRankShift (r A : ℝ) (i : ℕ) := A*upperShift r A i

def upperSlope (A v : ℝ) : ℝ := A^(1/50:ℝ)*Real.sqrt (A*v)

def upperGrowth (A : ℝ) (j : ℕ) := A^50*((j:ℝ)+1)^6

theorem upperShift_pos {r A : ℝ} (hr : 0 < r) (hA : 0 < A) (i : ℕ) :
    0 < upperShift r A i := by unfold upperShift; positivity

theorem upperRankShift_pos {r A : ℝ} (hr : 0 < r) (hA : 0 < A) (i : ℕ) :
    0 < upperRankShift r A i := mul_pos hA (upperShift_pos hr hA i)

theorem upperRankShift_mono {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) :
    Monotone (upperRankShift r A) := by
  intro i j h
  unfold upperRankShift upperShift
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)))
    (by positivity)) hA

theorem upperRankShift_next {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) {i j : ℕ} (hij : i < j) :
    2*upperRankShift r A i ≤ upperRankShift r A j/2 := by
  have h := nextBlock (A*(r*A^upperShiftExponent)) (by positivity) (i+1)
  have h' : 2*upperRankShift r A i ≤ upperRankShift r A (i+1)/2 := by
    simpa only [upperRankShift,upperShift,mul_assoc] using h
  exact h'.trans (div_le_div_of_nonneg_right
    (upperRankShift_mono hr hA (show i+1 ≤ j by omega)) (by norm_num))

theorem upperRankShift_pays {r A v : ℝ} (hr : 0 < r) (hA : 16 ≤ A)
    (_hv : 0 < v) (hv₁ : v ≤ 1) (i : ℕ) :
    2*upperShift r A i ≤ upperRankShift r A i ∧
      upperSlope A v*(upperShift r A i+rankWidth r A) ≤ upperRankShift r A i := by
  have hA₁ := (by norm_num : (1:ℝ) ≤ 16).trans hA
  have hA₀ := zero_lt_one.trans_le hA₁
  have hS := upperShift_pos hr hA₀ i
  have hSqrt : Real.sqrt (A*v) ≤ A^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right hA₀.le hv₁)
  have hG : upperSlope A v ≤ A^(3/4:ℝ) := by
    unfold upperSlope
    refine (mul_le_mul_of_nonneg_left hSqrt (Real.rpow_nonneg hA₀.le _)).trans ?_
    rw [← Real.rpow_add hA₀]
    exact Real.rpow_le_rpow_of_exponent_le hA₁ (by norm_num)
  have hHalf : A^(3/4:ℝ) ≤ A/2 := by
    have hRoot : (2:ℝ) ≤ A^(1/4:ℝ) := by
      have hi := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 16) hA (by norm_num : (0:ℝ) ≤ 1/4)
      rw [show (16:ℝ)^(1/4:ℝ) = 2 from (by
        rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
        norm_num)] at hi
      exact hi
    refine (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_
    refine (mul_le_mul_of_nonneg_left hRoot (Real.rpow_nonneg hA₀.le _)).trans_eq ?_
    rw [← Real.rpow_add hA₀,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
  have hW : rankWidth r A ≤ upperShift r A i := by
    unfold rankWidth upperShift
    refine (mul_le_mul_of_nonneg_left ?_ hr.le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    exact (Real.rpow_le_rpow_of_exponent_le hA₁ (by unfold upperShiftExponent; norm_num)).trans_eq
      (Real.rpow_natCast A _)
  refine ⟨mul_le_mul_of_nonneg_right (by linarith only [hA]) hS.le,?_⟩
  unfold upperRankShift
  have hsum : upperShift r A i+rankWidth r A ≤ 2*upperShift r A i := by
    linarith only [hW]
  exact (mul_le_mul (hG.trans hHalf) hsum (by unfold rankWidth; positivity)
    (by positivity)).trans_eq (by ring)

end
end SKSharp.UpperFlank
