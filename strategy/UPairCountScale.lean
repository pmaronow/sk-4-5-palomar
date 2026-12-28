module
public import UShortRecoverScale
public import UOrderedGroups

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def recoveryDepth (A : ℝ) : ℕ := ⌈20*Real.logb 2 A⌉₊

theorem recoveryDepth_count {A : ℝ} (hA : 1 ≤ A) :
    (recoveryDepth A:ℝ) ≤ 41*(1+Real.log A) := by
  have hLog₂ : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  have hLog₀ : 0 ≤ Real.log A := Real.log_nonneg hA
  have hLog : Real.logb 2 A ≤ 2*Real.log A :=
    (div_le_div_of_nonneg_left hLog₀ (by norm_num) hLog₂).trans_eq (by ring)
  unfold recoveryDepth
  have h := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ)≤20)
    (Real.logb_nonneg (by norm_num : (1:ℝ)<2) hA))
  linarith only [h,hLog,hLog₀]

theorem recoveryDepth_tail {A : ℝ} (hA : 1 ≤ A) :
    ((2:ℝ)^(recoveryDepth A))⁻¹ ≤ A^(-(20:ℝ)) := by
  have hA₀ := zero_lt_one.trans_le hA
  have hLog : Real.logb 2 (A^20) = 20*Real.logb 2 A := by
    unfold Real.logb
    rw [Real.log_pow]
    ring
  have h : A^20 ≤ (2:ℝ)^(recoveryDepth A) := by
    rw [← Real.rpow_natCast (2:ℝ) (recoveryDepth A),
      ← Real.logb_le_iff_le_rpow (b:=2) (by norm_num) (pow_pos hA₀ _),hLog]
    exact Nat.le_ceil _
  refine (inv_anti₀ (pow_pos hA₀ 20) h).trans_eq ?_
  rw [Real.rpow_neg hA₀.le]
  norm_num

theorem ordered_remainder_scale {ι : Type*} [Fintype ι] {η : Measure Level} [IsFiniteMeasure η]
    {C : ι → Set Level} (hC : ∀ i, MeasurableSet (C i)) (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hCover : ∀ᵐ q ∂η, q ∈ ⋃ i, C i) {A : ℝ} (hA : 1 ≤ A) :
    (η-(orderedPairs η C (recoveryDepth A)).map Prod.snd).real univ ≤ η.real univ*A^(-(20:ℝ)) := by
  have h := (orderedPairs_marginals hC hd hCover (recoveryDepth A)).1
  have he : η-(orderedPairs η C (recoveryDepth A)).map Prod.snd = orderedRemainder η C (recoveryDepth A) := by
    let p := (orderedPairs η C (recoveryDepth A)).map Prod.snd
    let rem := orderedRemainder η C (recoveryDepth A)
    have hP : IsFiniteMeasure p := isFiniteMeasure_of_le η
      ((show p ≤ p+rem from le_add_of_nonneg_right bot_le).trans_eq h)
    calc
      η-p = (p+rem)-p := congrArg (fun μ : Measure Level => μ-p) h.symm
      _ = rem := by rw [add_comm,Measure.add_sub_cancel]
  rw [he,orderedRemainder_mass hC hd hCover,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (recoveryDepth_tail hA) measureReal_nonneg

theorem sum_ordered_generation_price {ι : Type*} [Fintype ι] (η : Measure Level) (C : ι → Set Level)
    {A D₀ : ℝ} (hA : 1 ≤ A) (hD₀ : 0 ≤ D₀) (f : Level×Level → ℝ)
    (hF : ∀ j < recoveryDepth A, Integrable f (orderedGeneration η C j) ∧
      (∫ z,f z ∂orderedGeneration η C j) ≤ D₀) :
    (∫ z,f z ∂orderedPairs η C (recoveryDepth A)) ≤ 41*(1+Real.log A)*D₀ := by
  rw [orderedPairs_eq_sum,integral_finsetSum_measure (fun j hj => (hF j (Finset.mem_range.mp hj)).1)]
  calc
    _ ≤ ∑ _j ∈ Finset.range (recoveryDepth A), D₀ := Finset.sum_le_sum fun j hj => (hF j (Finset.mem_range.mp hj)).2
    _ = (recoveryDepth A:ℝ)*D₀ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (recoveryDepth_count hA) hD₀

end
end SKSharp.UpperFlank
