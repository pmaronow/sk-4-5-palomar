module

public import SX.Short.Statements.MeanHigh

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale History Heat Heat.MarkedNames Heat.Placement Heat.Sites Cavity
open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path Thermal

namespace Mean

theorem route (prune : ShortPruneStatement) (geometry : GeometryStatement)
    (regular : RegularStatement) (young : YoungStatement) (powers : PowersStatement)
    (blocks : BlocksStatement) (far : FarStatement) (sections : SectionsStatement)
    (slots : SlotsStatement) : RouteStatement := by
  intro s n x f core a c ha u k small support R mixed
  have h := geometry f c ha R mixed
  have r := regular f c R mixed h u small
  have hl : ∃ i, localAt (a := a) R i := by
    by_contra! none
    apply mixed.2.2
    intro i hi
    exact by_contra fun e => none i ⟨hi,e⟩
  obtain ⟨i,hi⟩ := hl
  have b := blocks young powers f c ha R mixed h i hi u small
  have v := far prune f core c R mixed h i hi k support.2.2
  exact slots f core.1 c ha R mixed h r u k
    (sections f core.1 c ha R mixed r i u k b v support.2.1) support.1

theorem high (chartExists : ShortPanelExistStatement) (labels : ShortPanelLabelsStatement)
    (count : ShortPanelCountStatement) (support : ShortSupportStatement) (core : CoreStatement)
    (route : RouteStatement) (table : TableStatement) (sum : SumStatement)
    (rate : TableRateStatement) : HighStatement := by
  intro data s
  obtain ⟨u,hu⟩ := count
  obtain ⟨k,hk⟩ := (support Level s).exists
  filter_upwards [rate s u k,eventually_ge_atTop k] with l hl hkl
  filter_upwards [hk] with n hn
  intro x hx f a ha
  have h : a ∈ Finset.Icc 2 4 := by
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  obtain ⟨c⟩ := chartExists 0 a h
  have small : smallPanel f c u := by
    obtain ⟨m,b⟩ := hu c h
    exact ⟨by simpa using m,fun R hR p σ => by simpa using b f R hR (chart p) σ⟩
  have hcore := core data f
  have hs := hn x ((Nat.cast_le.mpr hkl).trans hx) f
  have out := sum data.norm.1 f c ha (table labels f hcore c ha) u k small
    (route f hcore c ha u k small hs)
  exact ⟨out.1,out.2.trans (hl n x)⟩

end Mean

end
end SKSharp
