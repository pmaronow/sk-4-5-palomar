module
public import SX.Short.Statements.OrderedPanels

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

theorem shortOrderedPanels_of_parts (scalar : ShortOrderedScalarStatement)
    (physical : ShortOrderedPhysicalStatement) (sweep : ShortOrderedSweepStatement)
    (omitPrice : ShortOrderedOmitStatement) : ShortOrderedPanelsStatement := by
  intro s
  filter_upwards [scalar s,physical s] with k a b
  filter_upwards [a,b] with n ha hb
  intro d h good
  exact ⟨omitPrice d k good (ha d h good) (hb d h good) (sweep d k good), ha d h good⟩

end
end SKSharp
