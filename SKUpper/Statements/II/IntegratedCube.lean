module
public import SKUpper.Definitions.Local.II.TailData
public import SKUpper.Definitions.Geometry

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def IntegratedCubeStatement : Prop :=
  ∀ (β K : ℝ), 0 < β → 1 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ D : Trial, D.β = β → ∀ Δ : ℝ, MomentComparison D K Δ → ∀ test : MomentTest,
      (∀ j : ℕ,
        (∫ q in cdfBand D j, momentPower D q test 3 ∂freeMeasure D) ≤
          C * logSize D.N ^ C * (1 + Δ / bandValue D.s j) / clockMass D.N D.β D.ρ) ∧
      ∀ v : ℝ, 0 < v →
        (∫ q in {q : Level | v ≤ cdf D q}, momentPower D q test 3 ∂freeMeasure D) ≤
          C * logSize D.N ^ C * (1 + Δ / v) / clockMass D.N D.β D.ρ

end SKUpper
