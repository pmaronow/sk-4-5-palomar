module
public import SKUpper.Definitions.Local.II.MomentData

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def SupportedPairWindowsStatement : Prop :=
  ∀ (β K : ℝ), 0 < β → 1 ≤ K → ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
    ∀ (D : Trial) (Δ : ℝ), D.β = β → MomentComparison D K Δ →
      ∀ (q : Level) (b : ℝ), 0 < b → b ≤ 1 → C₀ * ((q : ℝ) + Δ) ≤ b →
        (physicalLaw D).real {z | b < selfOverlap D q z} ≤
          C / (clockMass D.N D.β D.ρ * b^4)

end SKUpper
