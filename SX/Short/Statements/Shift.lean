module
public import SX.Short.Statements.ShiftGroups
public import SX.Short.Statements.ShiftWindows
public import SX.Short.Statements.Budget

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

open History SKSharp.Path Thermal
open scoped InnerProductSpace

structure ShortShiftInputs : Prop where
  directions : Twig.DirectionsStatement
  previous : ShortShiftOldStatement
  rank : ShortShiftRankStatement
  cut : ShortShiftCutStatement
  dom : ShortShiftDomStatement
  weight : ShortShiftWeightStatement
  anchor : ShortShiftAnchorStatement
  before : ShortShiftBeforeStatement
  after : ShortShiftAfterStatement
  diagram : ShortShiftDiagramStatement
  classify : ShortShiftClassStatement
  idle : ShortShiftIdleStatement
  sections : ShortShiftSlotPayStatement
  pruned : ShortShiftPrunedStatement
  two : ShortShiftTwoPriorStatement
  priorPay : ShortShiftPriorPayStatement
  mixedPay : ShortShiftMixedPayStatement
  boxPay : ShortShiftBoxPayStatement
  lines : ShortShiftLinesStatement
  boxes : ShortShiftBoxesStatement
  lineCoeff : ShortShiftLineCoeffStatement
  rectCoeff : ShortShiftRectCoeffStatement
  mixChart : ShortShiftMixChartStatement
  boxChart : ShortShiftBoxChartStatement
  trace : ShortShiftTraceStatement
  fibers : ShortShiftFibersStatement
  exterior : ShortShiftExtStatement
  complete : ShortShiftCompleteStatement
  ordinary : ShortShiftOrdinaryStatement
  split : ShortShiftSplitStatement
  twigs : ShortShiftTwigsStatement
  subtotal : ShortShiftHeldStatement
  pay : ShortShiftPayStatement

end
end SKSharp
