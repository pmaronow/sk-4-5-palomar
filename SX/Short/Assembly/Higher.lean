module
public import SX.Short.Statements.Higher
public import SX.Short.Assembly.Local

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

theorem shortSupportAlong (h : ShortSupportStatement) : ShortAlong shortSupportRule := by
  intro Z inst s
  filter_upwards [h Z s] with k hk
  filter_upwards [hk] with n hn
  exact fun x hx _ _ f _ _ => hn x hx f

theorem shortHigher (p : ShortPanelInputs) (h : ShortHigherInputs)
    (data : ShortLocalPricesStatement) (supp : ShortSupportStatement)
    (change : ShortFreshVariationStatement) : ShortHigherStatement := by
  intro input
  obtain ⟨base,_,_,_,fix,rest⟩ := data input
  have sup := shortSupportAlong supp
  have cross := (base.join sup).thenApply (h.cross p.prune)
  have near := base.thenApply h.near
  have far := (base.join cross).thenApply h.far
  have panel := (base.join (near.join far)).thenApply (h.panel p.count)
  have sum := (base.join panel).thenApply (h.total p.chart p.labels p.trace p.count)
  have clip := (base.join (base.thenApply h.tail)).thenApply (h.screen p.count p.chart p.labels)
  have var := (base.join (base.thenApply h.occupied)).thenApply (h.change input.norm change)
  have free := (sup.join (clip.join var)).thenApply h.add
  exact ((sum.join free).join (fix.join rest)).thenApply h.pay

end
end SKSharp
