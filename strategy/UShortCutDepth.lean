module
public import UShortDyadicCut
public import URankFullSpan

@[expose] public section

namespace SKSharp.UpperFlank
noncomputable section

def cutDepth (R τ : ℝ) : ℕ := ⌈Real.logb 2 (2*R/τ)⌉₊

def upperTriangleWidth (r A : ℝ) (j m : ℕ) : ℝ :=
  r/(A^(4*upperShiftExponent)*((j:ℝ)+1)^40*(2:ℝ)^(128*(m+1)^2))

theorem cutDepth_mesh {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) :
    cutMesh (2*R) (cutDepth R τ) ≤ τ := by
  have hPower : 2*R/τ ≤ (2:ℝ)^(cutDepth R τ) := by
    rw [← Real.rpow_natCast (2:ℝ),← Real.logb_le_iff_le_rpow (b:=2) (by norm_num) (by positivity)]
    exact Nat.le_ceil _
  unfold cutMesh
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(cutDepth R τ))).mpr
  rw [mul_comm τ ((2:ℝ)^(cutDepth R τ))]
  exact (div_le_iff₀ hτ).mp hPower

theorem upperTriangleDepth_count {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (j m : ℕ) :
    (cutDepth (upperTotalSpan r A j m) (upperTriangleWidth r A j m):ℝ) ≤
      6+160*((m:ℝ)+1)^2+m+(2*(5*upperShiftExponent+52):ℕ)*Real.log A+92*Real.log ((j:ℝ)+1) := by
  let R := upperTotalSpan r A j m
  let τ := upperTriangleWidth r A j m
  let e := 5*upperShiftExponent+52
  let d := 160*(m+1)^2+m
  have hA₀ := zero_lt_one.trans_le hA
  have hJ : 1 ≤ (j:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) j]
  have he : 2*R/τ = 32*A^e*((j:ℝ)+1)^46*(2:ℝ)^d := by
    unfold R τ upperTotalSpan upperTriangleWidth upperGrowth upperRankShift upperShift e d
    rw [show 5*upperShiftExponent+52 = upperShiftExponent+4*upperShiftExponent+50+2 by omega,
      pow_add A (upperShiftExponent+4*upperShiftExponent+50) 2,pow_add A (upperShiftExponent+4*upperShiftExponent) 50,
      pow_add A upperShiftExponent (4*upperShiftExponent),
      show 160*(m+1)^2+m = 32*(m+1)^2+128*(m+1)^2+m by omega,
      pow_add,pow_add]
    field_simp
    ring
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hHalf : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  have hLog : Real.logb 2 (2*R/τ) = 5+(d:ℝ)+((e:ℝ)*Real.log A+46*Real.log ((j:ℝ)+1))/Real.log 2 := by
    rw [he,Real.logb,show (32:ℝ) = 2^5 by norm_num]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Nat.cast_ofNat]
    field_simp
    ring
  have hBase : 1 ≤ 2*R/τ := by
    rw [he]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hA)) (one_le_pow₀ hJ)) (one_le_pow₀ (by norm_num))
  have hCount := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ)<2) hBase)
  have hTop : ((e:ℝ)*Real.log A+46*Real.log ((j:ℝ)+1))/Real.log 2 ≤
      2*(e:ℝ)*Real.log A+92*Real.log ((j:ℝ)+1) := by
    have hNum : 0 ≤ (e:ℝ)*Real.log A+46*Real.log ((j:ℝ)+1) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hA)) (mul_nonneg (by norm_num) (Real.log_nonneg hJ))
    exact (div_le_div_of_nonneg_left hNum (by norm_num) hHalf).trans_eq (by ring)
  change (cutDepth R τ:ℝ) ≤ _
  unfold cutDepth
  rw [hLog] at hCount ⊢
  dsimp only [d,e] at hCount hTop ⊢
  push_cast at hCount hTop ⊢
  linarith only [hCount,hTop]

end
end SKSharp.UpperFlank
