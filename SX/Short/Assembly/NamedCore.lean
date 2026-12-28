module
public import SX.Short.Assembly.NamedMoving
public import SX.Short.Assembly.Core

@[expose] public section
namespace SKSharp

theorem shortNamedComplete (a : ShortNamedCoreLeaves) (prices : ShortLocalPricesStatement)
    (support : ShortSupportStatement) (repl : ShortReplacementStatement)
    (hold : ShortHoldStatement) : ShortCompleteStatement := by
  have r := a.rows
  have rows := shortEquations r.r01 r.r02 r.r03 r.r04 r.r05 r.r06 r.r07 r.r08
  have zero := shortZero r.r01 r.r02 r.r07 hold a.weights.frac
  have high := shortHigher a.panels a.higher prices support (shortFreshVariation a.primitive)
  have estimates := shortPrices (a.moving.all r) zero (fun h => (prices h).2.2.1)
    (fun h => (repl h).1 h) (fun h => (prices h).2.2.2.1) high
  exact shortComplete r.r01 r.r09 rows estimates

theorem shortNamedCore (a : ShortNamedCoreLeaves) (prices : ShortLocalPricesStatement)
    (support : ShortSupportStatement) (repl : ShortReplacementStatement) : ShortCoreStatement := by
  intro hold mean
  have r := a.rows
  have complete := shortNamedComplete a prices support repl hold
  have seed := shortSeedFamily r.a01 r.a02 r.a03 r.a04 r.a05 complete r.r10 r.r11
  have growth := a.growth.all
  have rest := a.ordered.all growth a.twig
  have readout := shortReadout r.a07 (shortPrimitive a.primitive) seed (mean seed)
    r.a06 a.ties.pair rest a.ties.exterior (shortTwigOrdered a.twig)
  exact shortProofPlan growth r.b01 r.b02 readout a.ties.all

end SKSharp
