module
public import SX.Short.Assembly.NamedCore
public import SX.Short.Assembly.Shift
public import SX.Short.Assembly.Mean

@[expose] public section
namespace SKSharp

theorem shortNamedReplacement (r : ShortRowLeaves) (arms : ShortArmsStatement)
    (prices : ShortLocalPricesStatement) : ShortReplacementStatement := by
  have kernels := shortArmKernels r.e01 r.e05 r.e06 r.e07 r.e08
  have lanes := shortLanes r.e01 r.e04 arms kernels r.e13 prices r.e14 r.e15
  exact shortReplacementPrices r.e01 r.e02 r.e03 prices lanes r.e16 r.e17

theorem shortNamedShells (r : ShortRowLeaves) (j : ShortShellLeaves)
    (moments : TwigMomentsStatement) : ShortShellStatement :=
  shell_of_leaves r.r01 r.r02 moments j.j01 j.j02 j.j03 j.j04 j.j05 j.j06 j.j07
    j.j08 j.j09 j.j10 j.j11 j.j12 j.j13

theorem shortNamedPackage : ShortNamedPackageStatement := by
  intro l
  have a := l.core
  have r := a.rows
  have t := a.twig
  have p := a.panels
  have g := a.growth
  have moments := twigMoments t.trim t.therm t.shell t.predictor t.cube
  have support := shortSupport a.primitive.rate moments p
  have prices := shortLocalPrices r.r01 r.r02 r.r03 g.blocks
    r.l01 r.l02 r.l03 r.l04 r.l05 r.l06 r.l07 r.l08 r.l09
  have arms := shortArms t.therm r.e09 r.e11 r.e10 r.e12
  have repl := shortNamedReplacement r arms prices
  have sweep := shortSweep p a.weights (shortNamedShells r l.shell moments) support prices
  have hold := shortHold l.shift t g.pair prices p a.primitive.rate (shortTwigShift t g.pair) sweep
  apply shortNamedCore a prices support repl hold
  intro seed
  exact shortMeanPrices ⟨p.chart,p.labels,p.count,p.prune,support,arms,repl,r.a01,seed,
    g.base,g.g22⟩ l.mean

theorem shortNamedEarlyPackage : ShortNamedEarlyPackageStatement :=
  fun l m => shortSummableTransfer (shortNamedPackage l) m

end SKSharp
