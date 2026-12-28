module

public import SX.Short.Statements.Mean
public import SX.Short.Assembly.MeanCore
public import SX.Short.Assembly.MeanRest
public import SX.Short.Assembly.MeanHigh

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale History Heat Heat.MarkedNames Heat.Placement Heat.Sites Cavity
open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path Thermal

namespace Mean

theorem quadratic (arms : ShortArmsStatement) (core : CoreStatement)
    (draw : DrawStatement) (parity : ParityStatement) (cap : CapStatement)
    (rate : ShockRateStatement) : QuadraticStatement := by
  intro data s
  obtain ⟨a,ha⟩ := parity draw data.err.2.2.2.2.1 s
  obtain ⟨l,hl⟩ := (arms s).exists
  filter_upwards [rate s a l,eventually_ge_atTop l] with k hk hlk
  filter_upwards [hl] with n hn
  intro x hx f y
  have h := core data f
  have shock := (hn x ((Nat.cast_le.mpr hlk).trans hx) f).1
  have b := cap f y a l h.2.2.1 (ha f h) shock
  exact ⟨b.1,b.2.trans (hk n x y)⟩

theorem prices (replacement : ShortReplacementStatement) (seeds : ShortSeedFamilyStatement)
    (core : CoreStatement) (quad : QuadraticStatement) (high : HighStatement)
    (rest : RestStatement) (linear : LinearStatement) (combine : CombineStatement)
    (reserve : ReserveStatement) : ShortMeanPricesStatement := by
  intro data s
  filter_upwards [(replacement data).2 s,seeds data s,quad data s,high data s,rest data s]
    with k hr hs hq hh ht
  filter_upwards [hr,hs,hq,hh,ht] with n nr ns nq nh nt
  intro x hx f P hP ζ j b h
  let y : Slice x := ⟨ζ,j,b,h⟩
  have L := linear f y k ((ns x hx f).1 ζ j b h) (nr x hx f)
  have U := nq x hx f y
  have C := combine f y k L (nh x hx f) (nt x hx f y)
  have E := ae_mono (slice_le y) ((core data f).2.2.2.2 P hP)
  exact ⟨L.1,U.1,C.1,E,U.2,C.2,reserve x j k⟩

end Mean

theorem shortMeanPrices (u : ShortMeanInputs) (h : ShortMeanLeaves) : ShortMeanPricesStatement := by
  have c := Mean.core h.base h.point h.strict h.trace h.spin h.physical h.off h.fresh h.identity
  have r := Mean.rest u.lists u.base u.cut c h.growth h.frame h.fifth h.site h.restore h.restoreRate
  have m : Mean.RouteStatement := Mean.route u.prune h.geometry h.regular h.young h.powers h.blocks h.far h.sections h.slots
  have a := Mean.high u.chart u.labels u.count u.support c m h.table h.sum h.tableRate
  have q := Mean.quadratic u.arms c h.draw h.parity h.cap h.shockRate
  exact Mean.prices u.replacement u.seeds c q a r h.linear h.combine h.reserve

end
end SKSharp
