module
public import SX.Short.Statements.OrderedCurrent

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

theorem shortOrderedCurrent_of_parts (forecast : ShortOrderedForecastStatement)
    (fixed : ShortOrderedFixedMixStatement) (early : ShortOrderedEarlyMixStatement)
    (late : ShortOrderedLateMixStatement) (slot : ShortOrderedSlotSumStatement)
    (orders : ShortOrderedOrdersStatement) (parity : ShortOrderedParityStatement)
    (diagonal : ShortOrderedDiagonalStatement) (pay : ShortOrderedCurrentPayStatement) :
    ShortOrderedCurrentStatement := by
  intro norm move err s
  filter_upwards [fixed s,early s,late s,parity err.2.2.2.2.1 s] with k a b c e
  filter_upwards [a,b,c,e] with n ha hb hc he
  intro d h good
  have slots := slot d k good (forecast d k good) (ha d h good) (hb d h good) (hc d h good)
  exact pay d k good (diagonal d k good (orders norm move d k good slots) (he d h good))

end
end SKSharp
