module
public import SX.Mid.Statements.Width

namespace SKSharp.Mid.Proofs

open SKUpper

public theorem Moment : SKSharp.MidMomentStatement := by
  intro D Δ a R hM hN hW haR
  have hΔ : 0 ≤ Δ := (inv_nonneg.mpr (Nat.cast_nonneg _)).trans hN
  refine ⟨hM, hN, fun q => ?_⟩
  have hq := hW.1 (q : ℝ) q.property
  have hc : 0 ≤ SKUpper.cdf D (q : ℝ) := Paper.parisiCDF_nonneg _ _
  exact ⟨hq.1.trans (mul_le_mul_of_nonneg_right haR (add_nonneg q.property.1 hΔ)),
    hq.2.trans (mul_le_mul_of_nonneg_right haR (add_nonneg hc hΔ))⟩

end SKSharp.Mid.Proofs
