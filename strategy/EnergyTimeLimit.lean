module
public import EnergyTimeGrid

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem sum_Ico_forward_sub (F : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (F (i+1)-F i)) = F b-F a := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ i hi ih => rw [Finset.sum_Ico_succ_top hi,ih]; ring

theorem grid_telescope (F G : ℕ → ℝ) (j a b : ℕ) (hab : a ≤ b) (C : ℝ)
    (h : ∀ i ∈ Finset.Ico a b,
      |(F (i+1)-F i)-gridWidth j*G (i+1)| ≤ C*gridWidth j*Real.sqrt (gridWidth j)) :
    |(F b-F a)-∑ i ∈ Finset.Ico a b,gridWidth j*G (i+1)| ≤
      (gridReal j b-gridReal j a)*C*Real.sqrt (gridWidth j) := by
  rw [← sum_Ico_forward_sub F a b hab,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq ?_)
  simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,gridReal,gridWidth,Nat.cast_sub hab]
  ring

theorem tendsto_gridWidth : Tendsto gridWidth atTop (𝓝 0) := by
  open QuantitativePaper in
  unfold gridWidth
  open QuantitativePaper in
  simpa only [gridWidth,Function.comp_def,Nat.cast_add,Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp tendsto_vectorDyadicIndex

theorem tendsto_gridReal_index (q : Paper.Overlap) :
    Tendsto (fun j => gridReal j (gridIndex j q)) atTop (𝓝 (q:ℝ)) := by
  have h (j : ℕ) : gridReal j (gridIndex j q) = (roundLevel j q:ℝ) := by
    rw [← gridLevel_coe j _ (gridIndex_le j q),gridLevel_gridIndex]
  simp only [h]
  exact (continuous_subtype_val.tendsto q).comp (tendsto_roundLevel q)

theorem tendsto_intervalIntegral_moving_bounded (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (a b : ℝ) (hab : a ≤ b) (A B : ℕ → ℝ) (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (C : ℝ) (hf : ∀ j, Measurable (f j)) (hC : ∀ j x, ‖f j x‖ ≤ C)
    (hlim : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    Tendsto (fun j => ∫ x in A j..B j, f j x) atTop (𝓝 (∫ x in a..b,g x)) := by
  have hFixed : Tendsto (fun j => ∫ x in a..b, f j x) atTop (𝓝 (∫ x in a..b,g x)) := by
    simp only [intervalIntegral.integral_of_le hab]
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => C)
    · exact fun j => (hf j).aestronglyMeasurable
    · exact integrable_const _
    · exact fun j => .of_forall (hC j)
    · exact .of_forall hlim
  have hBound (j : ℕ) : |(∫ x in A j..B j, f j x)-(∫ x in a..b,f j x)| ≤
      C*(|a-A j|+|b-B j|) := by
    have hI := intervalIntegrable_of_global_bound (hf j) (hC j)
    rw [intervalIntegral.integral_interval_sub_interval_comm' (hI _ _) (hI _ _) (hI _ _)]
    calc
      _ ≤ |∫ x in b..B j, f j x|+|∫ x in a..A j, f j x| := abs_sub _ _
      _ ≤ C*|B j-b|+C*|A j-a| := add_le_add
        (intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => hC j x)
        (intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => hC j x)
      _ = _ := by rw [abs_sub_comm (B j) b,abs_sub_comm (A j) a]; ring
  have hSize : Tendsto (fun j => C*(|a-A j|+|b-B j|)) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,add_zero,mul_zero] using
      ((((tendsto_const_nhds (x := a)).sub hA).abs.add ((tendsto_const_nhds (x := b)).sub hB).abs).const_mul C)
  have hDiff : Tendsto (fun j => (∫ x in A j..B j, f j x)-(∫ x in a..b,f j x)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq,sub_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) hBound hSize
  simpa only [sub_add_cancel,zero_add] using hDiff.add hFixed

end
end SKSharp.Energy
