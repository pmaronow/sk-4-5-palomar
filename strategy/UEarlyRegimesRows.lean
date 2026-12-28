module
public import UEarlyLongRecovery
public import UEarlyShortSummableRecovery

@[expose] public section

open Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem early_high_near_of_response_rows {β : ℝ} (hβ : 1 < β) (K : Constants β)
    (long : ∀ (top C Cw Q Cv : ℝ), top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
      ∃ Bmin Cm km Cr kr : ℝ, 1 ≤ Cm ∧ 0 ≤ km ∧ 0 ≤ Cr ∧
        EarlyLongRowsOn K top C Cw Q Cv Bmin Cm km Cr kr)
    (short : ∀ B : ℕ, ∀ (top C Cw Q Cv : ℝ), top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
      ∃ (L₀ Cm km Cr : ℝ) (p : ℕ), 1 ≤ L₀ ∧ 1 ≤ Cm ∧ 0 ≤ km ∧ 0 ≤ Cr ∧
        EarlyShortSummableRowsOn K B p top C Cw Q Cv L₀ Cm km Cr) :
    EarlyHighNearVariance β K.far := by
  obtain ⟨B,hB,hLong⟩ := early_long_high_near_of_rows hβ K long
  exact early_high_near_of_regimes (show 0 ≤ B by linarith only [hB]) hLong
    (early_short_high_near_of_summable_rows hβ K ⌈2*B⌉₊ (short _))

end
end SKSharp.UpperFlank
