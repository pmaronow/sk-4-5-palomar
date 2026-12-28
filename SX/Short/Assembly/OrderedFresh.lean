module
public import SX.Short.Statements.OrderedFresh

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

theorem shortOrderedFresh_of_parts (rise : ShortOrderedRiseBoundStatement)
    (energy : ShortOrderedEnergyBoundStatement) (sweep : ShortOrderedStieltjesStatement)
    (fixed : ShortOrderedFixedCostStatement) (sum : ShortOrderedFreshSumStatement) :
    ShortOrderedFreshStatement := by
  intro s n d k good panels scalar a chart
  exact sum d k good panels (fixed sweep d k good (rise d k good scalar) (energy d k good)) chart

end
end SKSharp
