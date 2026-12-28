module
public import SX.Short.Statements.OrderedSlope

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

theorem shortOrderedSlope_of_parts (charts : ShortOrderedChartsStatement)
    (four : ShortOrderedFourStatement) (rows : ShortOrderedSlopeRowsStatement)
    (arm : ShortOrderedOneArmStatement) (uniform : ShortOrderedUniformSlopeStatement)
    (fractions : ShortOrderedFractionsStatement) (pay : ShortOrderedSlopePayStatement) :
    ShortOrderedSlopeStatement := by
  intro norm move s
  obtain ⟨c⟩ := charts 2 (by decide)
  obtain ⟨e,_⟩ := four c
  filter_upwards [uniform norm s] with k a
  filter_upwards [a] with n h
  intro d ha good panels
  have slope := h d ha good panels e (rows norm move d k good e) (arm d k good e)
  exact pay d k good (fractions d k good slope)

end
end SKSharp
