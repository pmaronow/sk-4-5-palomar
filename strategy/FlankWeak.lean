module
public import FlankRadius
public import LowerWindowProjection

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Flank
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

open SKSharp.Path

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Ω → ℝ} {B C : ℝ} {k : ℕ}

lemma layer {b : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (hf : Integrable F P) (hn : ∀ ω, 0 ≤ F ω)
    (ht : ∀ t : ℝ, 0 < t → P.real {ω | t < F ω} ≤ C*b^2/t^2) :
    (∫ ω, F ω ∂P) ≤ (1+C)*b := by
  let g := fun t : ℝ => P.real {ω | t < F ω}
  rw [hf.integral_eq_integral_meas_lt (.of_forall hn)]
  change (∫ t in Ioi (0:ℝ), g t) ≤ _
  by_cases hi : IntegrableOn g (Ioi 0)
  · rw [← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hb.le)),
      intervalIntegral.integral_of_le hb.le]
    have h₁ : (∫ t in Ioc (0:ℝ) b, g t) ≤ ∫ _ in Ioc (0:ℝ) b, (1:ℝ) :=
      integral_mono (hi.mono_set Ioc_subset_Ioi_self) (integrable_const _)
        (fun _ => measureReal_le_one)
    have hd : (-2:ℝ) < -1 := by norm_num
    have h₂ : (∫ t in Ioi b, g t) ≤ ∫ t in Ioi b, C*b^2 * t^(-2:ℝ) := by
      refine integral_mono_ae (hi.mono_set (Ioi_subset_Ioi hb.le))
        ((integrableOn_Ioi_rpow_of_lt hd hb).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have hp : 0 < t := hb.trans ht'
      rw [Real.rpow_neg hp.le,Real.rpow_two,← div_eq_mul_inv]
      exact ht t hp
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hb.le,smul_eq_mul,sub_zero,mul_one] at h₁
    rw [integral_const_mul,integral_Ioi_rpow_of_lt hd hb,
      show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one] at h₂
    refine (add_le_add h₁ h₂).trans_eq ?_
    field_simp
  rw [integral_undef hi]
  positivity

lemma strong_of_weak (hb : 0 < B) (hC : 0 ≤ C) (hk : 0 < k)
    (hf : MemLp F ⊤ P)
    (ht : ∀ u : ℝ, 0 < u → P.real {ω | u < |F ω|} ≤ C*B^(2*k)/u^(2*k)) :
    MomentBound P k F ((1+C)*B) := by
  refine ⟨hf,by positivity,?_⟩
  rw [mul_pow]
  refine le_trans (b := (1+C)*B^k) ?_
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) hk.ne') (by positivity))
  refine layer (pow_pos hb k) hC ((Power.boundedPow hf.abs k).integrable le_top)
    (fun ω => pow_nonneg (abs_nonneg _) _) ?_
  intro t ht'
  let u := t^((k:ℝ)⁻¹)
  have hu : 0 < u := Real.rpow_pos_of_pos ht' _
  have he : u^k = t := Real.rpow_inv_natCast_pow ht'.le hk.ne'
  have hs : {ω | t < |F ω|^k} ⊆ {ω | u < |F ω|} := by
    intro ω hω
    exact lt_of_not_ge fun h => (not_lt_of_ge
      ((pow_le_pow_left₀ (abs_nonneg _) h k).trans_eq he)) hω
  refine (measureReal_mono hs).trans ((ht u hu).trans_eq ?_)
  rw [Nat.mul_comm 2 k,pow_mul,pow_mul,he]

lemma weak_of_strong (h : MomentBound P k F B) {u : ℝ} (hu : 0 < u) :
    P.real {ω | u < |F ω|} ≤ B^k/u^k :=
  (LowerTruncation.tail_le_moment hu k ((Power.boundedPow h.bounded.abs k).integrable le_top)).trans
    (div_le_div_of_nonneg_right h.bound (by positivity))

end
end SKSharp.Flank
