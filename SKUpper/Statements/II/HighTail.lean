module
public import SKUpper.Definitions.Local.II.TailData
public import SKUpper.Definitions.Geometry

@[expose] public section
noncomputable section
namespace SKUpper

def HighTailStatement : Prop :=
  ∀ (β K : ℝ), 0 < β → 1 ≤ K → ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
    ∀ D : Trial, D.β = β → ∀ Δ : ℝ, MomentComparison D K Δ →
      ∀ (j : ℕ) (q : Level), q ∈ cdfBand D j → q ∈ freeSupport D →
        ∀ (test : MomentTest) (y : ℝ), 0 < y → C₀ * (bandValue D.s j + Δ) ≤ y → y ≤ 2 →
          momentTail D q test y ≤ C / (clockMass D.N D.β D.ρ * y^4)

end SKUpper
