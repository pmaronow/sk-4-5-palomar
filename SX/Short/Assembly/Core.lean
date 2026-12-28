module
public import SX.Short.Statements.Core
public import SX.Short.Assembly.Books
public import SX.Short.Assembly.Panel
public import SX.Short.Assembly.Weights
public import SX.Short.Assembly.Shell
public import SX.Short.Assembly.Mixed
public import SX.Short.Assembly.Primitive
public import SX.Short.Assembly.Readout
public import SX.Short.Assembly.Rows
public import SX.Short.Assembly.Twig

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

namespace ShortCoreLeaves
variable (a : ShortCoreLeaves)
include a

theorem moments : TwigMomentsStatement :=
  twigMoments a.twig.trim a.twig.therm a.twig.shell a.twig.predictor a.twig.cube

theorem support : ShortSupportStatement :=
  shortSupport a.primitive.rate a.moments a.panels

theorem shells (j : ShortShellLeaves) : ShortShellStatement :=
  shell_of_leaves a.rows.r01 a.rows.r02 a.moments j.j01 j.j02 j.j03 j.j04 j.j05
    j.j06 j.j07 j.j08 j.j09 j.j10
    j.j11 j.j12 j.j13

theorem prices : ShortLocalPricesStatement :=
  shortLocalPrices a.rows.r01 a.rows.r02 a.rows.r03 a.growth.blocks
    a.rows.l01 a.rows.l02 a.rows.l03 a.rows.l04 a.rows.l05 a.rows.l06 a.rows.l07 a.rows.l08 a.rows.l09

theorem sweep (j : ShortShellLeaves) : ShortSweepStatement :=
  shortSweep a.panels a.weights (a.shells j) a.support a.prices

theorem arms : ShortArmsStatement :=
  shortArms a.twig.therm a.rows.e09 a.rows.e11 a.rows.e10 a.rows.e12

theorem replacement : ShortReplacementStatement := by
  have r := a.rows
  have ker := shortArmKernels r.e01 r.e05 r.e06 r.e07 r.e08
  have lanes := shortLanes r.e01 r.e04 a.arms ker r.e13 a.prices r.e14 r.e15
  exact shortReplacementPrices r.e01 r.e02 r.e03 a.prices lanes r.e16 r.e17

theorem complete (hold : ShortHoldStatement) : ShortCompleteStatement := by
  have r := a.rows
  have eqns := shortEquations r.r01 r.r02 r.r03 r.r04 r.r05 r.r06 r.r07 r.r08
  have zero := shortZero r.r01 r.r02 r.r07 hold a.weights.frac
  have higher := shortHigher a.panels a.higher a.prices a.support (shortFreshVariation a.primitive)
  have price := shortPrices (a.moving.all r) zero (fun h => (a.prices h).2.2.1)
    (fun h => (a.replacement h).1 h) (fun h => (a.prices h).2.2.2.1) higher
  exact shortComplete r.r01 r.r09 eqns price

theorem seeds (hold : ShortHoldStatement) : ShortSeedFamilyStatement :=
  shortSeedFamily a.rows.a01 a.rows.a02 a.rows.a03 a.rows.a04 a.rows.a05
    (a.complete hold) a.rows.r10 a.rows.r11

theorem transfer : ShortCoreStatement := by
  intro hold mean
  have seed := a.seeds hold
  have readout := shortReadout a.rows.a07 (shortPrimitive a.primitive) seed (mean seed)
    a.rows.a06 a.ties.pair (a.ordered.all a.growth.all a.twig) a.ties.exterior (shortTwigOrdered a.twig)
  exact shortProofPlan a.growth.all a.rows.b01 a.rows.b02 readout a.ties.all
end ShortCoreLeaves

theorem shortSummableTransfer (transfer : ShortTransferProposedStatement) (m : ShortMaskLeaves) :
    ShortSummableTransferStatement := by
  intro norm expand move errors
  exact m.receiver (transfer norm expand move errors)

end
end SKSharp
