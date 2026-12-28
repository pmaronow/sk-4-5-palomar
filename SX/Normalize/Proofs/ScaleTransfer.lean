module
public import SX.Normalize.Statements.Correction

namespace SKSharp.Normalize.Proofs

open MeasureTheory

public theorem ScaleTransfer : SKSharp.NormScaleTransferStatement := by
  unfold SKSharp.NormScaleTransferStatement
  intro X _ χ a g e hg he
  have hint : Integrable e χ := (hg.const_mul a).congr he.symm
  have hsigned : (∫ x, e x ∂χ) = a * ∫ x, g x ∂χ := by
    calc (∫ x, e x ∂χ) = ∫ x, a * g x ∂χ := integral_congr_ae he
      _ = a * ∫ x, g x ∂χ := integral_const_mul a _
  have habs : (fun x => |e x|) =ᵐ[χ] (fun x => |a| * |g x|) := by
    filter_upwards [he] with x hx
    simp [hx, abs_mul]
  have hnorm : (∫ x, |e x| ∂χ) = |a| * ∫ x, |g x| ∂χ := by
    calc (∫ x, |e x| ∂χ) = ∫ x, |a| * |g x| ∂χ := integral_congr_ae habs
      _ = |a| * ∫ x, |g x| ∂χ := integral_const_mul _ _
  exact ⟨hint, hsigned, hnorm⟩

end SKSharp.Normalize.Proofs
