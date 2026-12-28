module
public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace SKUpper

def ClipEstimatesStatement : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ x r : ℝ,
    let c := fun y => max (-T) (min T y)
    |c (x+r) - c x| ≤ |r| ∧ |x| * |c (x+r) - c x| ≤ 4*T*|r|

end SKUpper
