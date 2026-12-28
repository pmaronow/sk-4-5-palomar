module
public import SX.Short.Statements.OrderedHigh
public import SX.Short.Statements.OrderedZero
public import SX.Short.Statements.OrderedCurrent

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

def ShortOrderedCombineStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k →
    d.Pay d.zero k → d.Ends d.gate k → d.Ends (d.R 5) k →
    d.Pay (shortOrderedDiff d.high) k → d.Ends d.rest k → d.Ends d.correction k →
    d.Pay d.moving k → d.Cost d.total (11*d.budget k)

def ShortOrderedInflateStatement : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ {s n} (d : ShortOrderedData s n), d.Good k →
    11*d.budget k ≤ (k:ℝ)*d.L^k*d.goal

end
end SKSharp
