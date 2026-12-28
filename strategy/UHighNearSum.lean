module
public import UVarianceAssembly
import all UFarSummation
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

open private farVariance_union_finset from UFarSummation

def highBandIndices (D : Trial) (A : ℝ) : Finset ℕ :=
  (cutBandIndices D.s).filter (fun i => rankCut A < bandValue D.s i)

theorem highBandIndices_count (D : Trial) {A : ℝ} (hA : 1 ≤ A) :
    ((highBandIndices D A).card:ℝ) ≤ 1+(501/250:ℝ)*Real.log A := by
  let L := ⌊Real.logb 2 D.s⁻¹⌋₊
  let R := (501/500:ℝ)*Real.logb 2 A
  let B := highBandIndices D A
  have hs := D.floorRange.1
  have hA₀ := zero_lt_one.trans_le hA
  have hReg : 0 ≤ Real.logb 2 D.s⁻¹ := Real.logb_nonneg (by norm_num)
    ((one_le_inv₀ hs).mpr (D.floorRange.2.trans (by norm_num)))
  have hL : (L:ℝ) ≤ Real.logb 2 D.s⁻¹ := Nat.floor_le hReg
  have hR : 0 ≤ R := mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hA)
  have hIndex (i : ℕ) (hi : i ∈ B) : i ≤ L ∧ L-i < ⌊R⌋₊+1 := by
    obtain ⟨hi₀,hi₁⟩ := Finset.mem_filter.mp hi
    have hIL : i ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hi₀)
    have he : Real.logb 2 (rankCut A) = -R := by
      unfold rankCut R Real.logb
      rw [Real.log_rpow hA₀]
      ring
    have he' : Real.logb 2 (bandValue D.s i) = (i:ℝ)-Real.logb 2 D.s⁻¹ := by
      unfold bandValue Real.logb
      rw [Real.log_mul (by positivity) hs.ne',Real.log_pow,Real.log_inv]
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
      ring
    have hlt : Real.logb 2 (rankCut A) < Real.logb 2 (bandValue D.s i) :=
      (Real.logb_lt_logb (by norm_num) (by unfold rankCut; positivity) hi₁)
    rw [he,he'] at hlt
    have hRi : ((L-i:ℕ):ℝ) ≤ R := by rw [Nat.cast_sub hIL]; linarith only [hL,hlt]
    exact ⟨hIL,Nat.lt_succ_of_le ((Nat.le_floor_iff hR).mpr hRi)⟩
  have hCard : B.card ≤ ⌊R⌋₊+1 := by
    rw [← Finset.card_range (⌊R⌋₊+1)]
    apply Finset.card_le_card_of_injOn (fun i => L-i)
    · intro i hi
      exact Finset.mem_range.mpr (hIndex i hi).2
    · intro a ha b hb hab
      have haL := (hIndex a ha).1
      have hbL := (hIndex b hb).1
      change L-a = L-b at hab
      omega
  have hLog₂ : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  have hLog : Real.logb 2 A ≤ 2*Real.log A := by
    unfold Real.logb
    exact (div_le_div_of_nonneg_left (Real.log_nonneg hA) (by norm_num) hLog₂).trans_eq (by ring)
  have hCr : (B.card:ℝ) ≤ (⌊R⌋₊:ℝ)+1 := by exact_mod_cast hCard
  change (B.card:ℝ) ≤ _
  unfold R at *
  linarith only [hCr,Nat.floor_le hR,hLog]

set_option maxHeartbeats 1000000 in
theorem sum_high_near_prices (D : Trial) {A far C : ℝ} (hρ : 0 < D.ρ) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (E : ℕ → ℝ)
    (hPrice : ∀ i ∈ highBandIndices D A,
      D.ρ*integratedVariance D ((freeMeasure D).restrict (hardNear D i far)) ≤
        C*pressureBudget D.N*A^(-(1/2000:ℝ))+E i) :
    D.ρ*integratedVariance D ((freeMeasure D).restrict (highNearLevels D A far)) ≤
      15003*C*pressureBudget D.N*A^(-(1/10000:ℝ)) + ∑ i ∈ highBandIndices D A,E i := by
  let B := highBandIndices D A
  let J (i : ℕ) := hardNear D i far
  let P := pressureBudget D.N
  have hA₀ := zero_lt_one.trans_le hA
  have hB : highNearLevels D A far = ⋃ i ∈ B, J i := by
    ext q
    simp only [highNearLevels,mem_iUnion,mem_ofPred_eq,B,highBandIndices,Finset.mem_filter,J]
    constructor
    · rintro ⟨i,hi,hq,h⟩
      exact ⟨i,⟨hi,h⟩,hq⟩
    · rintro ⟨i,⟨hi,h⟩,hq⟩
      exact ⟨i,hi,hq,h⟩
  have hCount₀ : (B.card:ℝ) ≤ 3*(1+Real.log A) := by
    have h := highBandIndices_count D hA
    change (B.card:ℝ) ≤ _ at h
    linarith only [h,Real.log_nonneg hA]
  have hCount : (B.card:ℝ) ≤ 15003*A^(1/5000:ℝ) := by
    have hLog := Real.log_le_rpow_div hA₀.le (by norm_num : (0:ℝ) < 1/5000)
    have hPow := Real.one_le_rpow hA (by norm_num : (0:ℝ) ≤ 1/5000)
    exact hCount₀.trans (by linarith only [hLog,hPow])
  have hSum : (B.card:ℝ)*(C*P*A^(-(1/2000:ℝ))) ≤
      15003*C*P*A^(-(1/10000:ℝ)) := by
    calc
      _ ≤ (15003*A^(1/5000:ℝ))*(C*P*A^(-(1/2000:ℝ))) := mul_le_mul_of_nonneg_right hCount
        (by unfold P pressureBudget; positivity)
      _ = (15003*C*P)*(A^(1/5000:ℝ)*A^(-(1/2000:ℝ))) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hA₀]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num))
          (by unfold P pressureBudget; positivity)
  rw [hB]
  calc
    _ ≤ ∑ i ∈ B, D.ρ*integratedVariance D ((freeMeasure D).restrict (J i)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (farVariance_union_finset D hρ B J) hρ.le
    _ ≤ ∑ i ∈ B, (C*P*A^(-(1/2000:ℝ))+E i) := Finset.sum_le_sum hPrice
    _ = (B.card:ℝ)*(C*P*A^(-(1/2000:ℝ)))+∑ i ∈ B,E i := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add_left hSum _

end
end SKSharp.UpperFlank
