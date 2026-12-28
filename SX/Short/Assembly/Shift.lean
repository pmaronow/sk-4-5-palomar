module
public import SX.Short.Statements.Shift
public import SX.Short.Assembly.ShiftDirection
public import SX.Short.Assembly.Local
public import SX.Short.Assembly.Panel

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

open History SKSharp.Path Thermal
open scoped InnerProductSpace

theorem shortShiftPathPrices (h : ShortShiftInputs) (twig : ShortTwigInputs)
    (growth : GrowthReady growthPair) (panel : ShortPanelInputs)
    (variance : Primitive.VarianceRateStatement) (run : ShortAlong shortLocalRule) :
    ShortAlong shortShiftPrices := by
  have prev := run.thenApply (h.previous (shortShiftRays twig growth h.directions))
  have weight := (run.join (run.thenApply h.dom)).thenApply
    (h.weight (panel.scale variance) (shortDelay panel.square panel.higher panel.rates))
  have anchored := (run.join weight).thenApply h.anchor
  have earlier := (weight.join anchored).thenApply (h.before h.cut)
  have later := (run.join weight).thenApply (h.after h.rank)
  exact (run.join prev).join (earlier.join later)

theorem shortShiftRouteCases (h : ShortShiftInputs) (panel : ShortPanelInputs)
    (norm : NormalizeStatement) (run : ShortAlong shortLocalRule) : ShortAlong shortShiftSlices := by
  have base := run.join (run.thenApply h.pruned)
  have idle := run.thenApply h.idle
  have early := (base.join (run.thenApply h.two)).thenApply (h.priorPay panel.count)
  have lines := ((base.thenApply h.lines).join (run.thenApply (h.lineCoeff norm))).thenApply h.mixChart
  have boxes := ((base.thenApply h.boxes).join (run.thenApply (h.rectCoeff norm))).thenApply h.boxChart
  have mixed := (run.join lines).thenApply h.mixedPay
  have both := (run.join boxes).thenApply h.boxPay
  intro Z _ s
  filter_upwards [idle Z s, early Z s, mixed Z s, both Z s] with k a b c e
  filter_upwards [a,b,c,e] with n ha hb hc he
  intro x hx u hu f w hw U hU d R hr
  obtain ⟨g,hg⟩ := h.classify _ d R hr
  rcases hg with hi|hi|hi|hi
  · exact ha x hx u hu f w hw U hU d R hr g hi
  · exact he x hx u hu f w hw U hU d R hr g hi
  · exact hc x hx u hu f w hw U hU d R hr g hi
  · exact hb x hx u hu f w hw U hU d R hr g hi

theorem shortShiftRows (h : ShortShiftInputs) (norm : NormalizeStatement)
    (run : ShortAlong shortLocalRule) : ShortAlong shortShiftSplit := by
  have a := (run.thenApply (h.trace norm)).join (run.thenApply h.fibers)
  have b := (run.join (run.thenApply h.exterior)).thenApply h.complete
  exact (run.join (a.join (b.join (run.thenApply h.ordinary)))).thenApply h.split

theorem shortHold (h : ShortShiftInputs) (twig : ShortTwigInputs) (growth : GrowthReady growthPair)
    (localPrices : ShortLocalPricesStatement) (panel : ShortPanelInputs)
    (variance : Primitive.VarianceRateStatement) (twigShift : ShortTwigShiftStatement)
    (sweep : ShortSweepStatement) : ShortHoldStatement := by
  intro inputs
  have run := (localPrices inputs).1
  have prices := shortShiftPathPrices h twig growth panel variance run
  have routes := shortShiftRouteCases h panel inputs.norm run
  have hold := (prices.join routes).thenApply h.sections
  have twigs := run.thenApply (h.twigs twigShift)
  have held := (hold.join (twigs.join (sweep inputs))).thenApply (h.subtotal inputs.norm panel.count)
  exact ((shortShiftRows h inputs.norm run).join held).thenApply (h.pay (h.diagram panel.chart))

end
end SKSharp
