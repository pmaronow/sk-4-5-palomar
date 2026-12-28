module
public import SX.Normalize.Statements.Correction

@[expose] public section

open MeasureTheory SKUpper
namespace SKSharp

theorem normSignedGap_of_factor (factor : NormFactorStatement) : NormSignedGapStatement := by
  intro D hρ p f
  rw [← (factor D hρ).2.1, multiplierGap, oneSpinGap]
  ring

theorem normCorrectionPrice_of_parts (factor : NormFactorStatement)
    (transfer : NormScaleTransferStatement) : NormCorrectionPriceStatement := by
  intro D hρ X _ χ g e hg he
  obtain ⟨hint, hsign, habs⟩ := transfer X χ (blend D / D.N) g e hg he
  have hn : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hk := (factor D hρ).2.2
  have hcost : 0 ≤ ∫ x, |g x| ∂χ := integral_nonneg fun _ => abs_nonneg _
  refine ⟨hint, hsign, habs.trans_le ?_⟩
  rw [abs_of_nonneg (div_nonneg hk.1 hn.le), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hcost hk.2.le) hn.le

theorem normResponse_of_parts (factor : NormFactorStatement) (gap : NormSignedGapStatement)
    (price : NormCorrectionPriceStatement) : ResponseCorrectionStatement := by
  intro D hρ
  obtain ⟨hfactor, hsub, _⟩ := factor D hρ
  refine ⟨hfactor, hsub, ?_⟩
  intro X _ χ q f g e hg
  obtain ⟨hint, _, hbound⟩ := price D hρ X χ g e hg
    (Filter.Eventually.of_forall fun x => gap D hρ (q x) (f x))
  exact ⟨hint, hbound⟩

theorem normResponse_of_leaves (factor : NormFactorStatement)
    (transfer : NormScaleTransferStatement) : ResponseCorrectionStatement :=
  normResponse_of_parts factor (normSignedGap_of_factor factor)
    (normCorrectionPrice_of_parts factor transfer)

end SKSharp
