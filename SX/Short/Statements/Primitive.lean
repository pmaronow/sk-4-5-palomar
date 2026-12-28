module
public import SX.Short.Statements.PrimitiveBV

@[expose] public section

namespace SKSharp
noncomputable section
open Primitive

structure ShortPrimitiveInputs : Prop where
  split : SplitStatement
  oneArm : OneArmStatement
  localChange : LocalChangeStatement
  pair : PairBudgetStatement
  charges : ChargesStatement
  physical : PhysicalSumStatement
  template : TemplateStatement
  framework : FrameworkStatement
  endpoint : EndpointReadStatement
  raw : RawExpansionStatement
  mask : RouteMaskStatement
  regular : PanelRegularStatement
  terminal : ContinuousTerminalStatement
  cont : ContinuousIntegralStatement
  squares : TwoSquaresStatement
  scale : ScaleStatement
  coefficient : CoefficientStatement
  panel : PanelValueStatement
  far : FarStatement
  occupation : OccupationStatement
  panelVar : PanelVariationStatement
  slots : SlotPriceStatement
  route : RouteValueStatement
  routeVar : RouteVariationStatement
  count : CountStatement
  total : SumStatement
  approx : ApproximationStatement
  transfer : WeakTransferStatement
  unclip : UnclipStatement
  counting : CountingStatement
  partition : PartitionStatement
  jumps : EndJumpsStatement
  pullback : PullbackStatement
  rate : VarianceRateStatement

end
end SKSharp
