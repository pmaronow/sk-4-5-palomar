module
public import SX.EarlyShort.Interface

@[expose] public section

open Set SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

def ESSummableStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ (K : Constants β) (B : ℕ) (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ∃ (L₀ Cm km Cr : ℝ) (p : ℕ), 1 ≤ L₀ ∧ 1 ≤ Cm ∧ 0 ≤ km ∧ 0 ≤ Cr ∧
      EarlyShortSummableRowsOn K B p top C Cw Q Cv L₀ Cm km Cr

def ESHighNearStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ (K : Constants β) (B : ℕ), EarlyShortHighNearVariance β K.far B

end
end SKSharp
