module
public import MovingPrice

@[expose] public section

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem thermalMajorant_absorb {T : Type*} [MeasurableSpace T] {χ : Measure T}
    {F : T → ℝ} {I₀ E L d ε s : ℝ} (hI₀ : 0 ≤ I₀) (hE : 0 ≤ E) (hd : 0 < d)
    (hε : ε ≤ d/4) (hs : 0 < s) (hInit : Moving.Majorant χ F I₀)
    (hStep : ∀ I : ℝ, 0 ≤ I → Moving.Majorant χ F I →
      Moving.Majorant χ (fun z => d*F z) (E+L*Real.sqrt I+ε*I)) :
    Moving.Majorant χ F (2*(E/d+(L/d)^2)+s) := by
  let A := E/d+(L/d)^2
  have hA : 0 ≤ A := add_nonneg (div_nonneg hE hd.le) (sq_nonneg _)
  have hHalf (I : ℝ) (hI : 0 ≤ I) (h : Moving.Majorant χ F I) :
      Moving.Majorant χ F (A+I/2) := by
    have hL' : L/d * Real.sqrt I ≤ (L/d)^2+I/4 := by
      nlinarith only [sq_nonneg (L/d-Real.sqrt I/2),Real.sq_sqrt hI]
    have hh : (E+L*Real.sqrt I+ε*I)/d ≤ A+I/2 := by
      rw [add_div,add_div,show L*Real.sqrt I/d = L/d*Real.sqrt I by ring]
      have hε' : ε/d ≤ 1/4 := (div_le_iff₀ hd).mpr (hε.trans_eq (by ring))
      have he : ε*I/d ≤ I/4 := by
        rw [show ε*I/d=ε/d*I by ring]
        exact (mul_le_mul_of_nonneg_right hε' hI).trans_eq (by ring)
      unfold A
      linarith only [hL',he]
    have hScale := (hStep I hI h).scale (inv_nonneg.mpr hd.le)
    refine (hScale.mono (.of_forall fun z => le_of_eq ?_)).enlarge ?_
    · change F z = d⁻¹*(d*F z)
      rw [← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]
    · exact (show d⁻¹*(E+L*Real.sqrt I+ε*I) = (E+L*Real.sqrt I+ε*I)/d by ring).trans_le hh
  have hInd (n : ℕ) : Moving.Majorant χ F (2*A+I₀*(1/2:ℝ)^n) := by
    induction n with
    | zero => exact hInit.enlarge (by rw [pow_zero,mul_one]; exact le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      exact (hHalf _ (by positivity) ih).enlarge (le_of_eq (by rw [pow_succ]; ring))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hs (show 0 < I₀+1 by positivity))
    (by norm_num : (1/2:ℝ)<1)
  refine (hInd n).enlarge (add_le_add le_rfl ?_)
  calc
    _ ≤ (I₀+1)*(1/2:ℝ)^n := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ ≤ (I₀+1)*(s/(I₀+1)) := mul_le_mul_of_nonneg_left hn.le (by positivity)
    _ = _ := by field_simp [show I₀+1 ≠ 0 by positivity]

theorem thermalMajorant_of_signedRow {T : Type*} [MeasurableSpace T] {χ : Measure T}
    {F R A T₀ : T → ℝ} {d α E U : ℝ} (hα : 0 ≤ α)
    (hF : 0 ≤ᵐ[χ] F) (hGap : ∀ᵐ z ∂χ, d ≤ 1-α*A z)
    (hRow : ∀ᵐ z ∂χ, R z = A z*F z+T₀ z)
    (hR : Moving.Majorant χ (fun z => |F z-α*R z|) E)
    (hT : Moving.Majorant χ T₀ U) : Moving.Majorant χ (fun z => d*F z) (E+α*U) := by
  refine (hR.add (hT.scale hα)).mono ?_
  filter_upwards [hF,hGap,hRow] with z hf hg hr
  change d*F z ≤ |F z-α*R z|+α*T₀ z
  calc
    _ ≤ (1-α*A z)*F z := mul_le_mul_of_nonneg_right hg hf
    _ = (F z-α*R z)+α*T₀ z := by rw [hr]; ring
    _ ≤ _ := add_le_add (le_abs_self _) le_rfl

end
end SKSharp.Energy
