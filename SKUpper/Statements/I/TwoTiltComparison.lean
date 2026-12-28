module
public import SKUpper.Statements.Closure

@[expose] public section
noncomputable section
open Set
namespace SKUpper

def TwoTiltComparisonStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ tilt₀ C : ℝ, ScalarClipping β tilt₀ C ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ tilt ∈ Ioc (0 : ℝ) tilt₀,
      let s := tilt / β
      let e := (fieldMinimum N β 1 s - fieldMinimum N β 0 s) / β
      let B := SKMeanBias.finiteBias N β / β
      (0 ≤ e ∧ e ≤ B + C * tilt^5) ∧ (0 ≤ B ∧ B ≤ 2 * e + 32 * C * tilt^5)

end SKUpper
