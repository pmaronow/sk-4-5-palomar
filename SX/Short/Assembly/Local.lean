module
public import SX.Short.Statements.Local

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

theorem ShortAlong.thenApply {P Q : ShortRule} (hp : ShortAlong P) (hq : ShortThen P Q) :
    ShortAlong Q := by
  intro Z inst s
  obtain ⟨a,h⟩ := (hp Z s).exists
  filter_upwards [hq Z s a,eventually_ge_atTop a] with k hk ha
  filter_upwards [h,hk] with n p q
  intro x hx u hu f w hw
  exact q x hx u hu f w hw (p x ((Nat.cast_le.mpr ha).trans hx) u hu f w hw)

theorem ShortAlong.join {P Q : ShortRule} (hp : ShortAlong P) (hq : ShortAlong Q) :
    ShortAlong (shortAnd P Q) := by
  intro Z inst s
  filter_upwards [hp Z s,hq Z s] with k pk qk
  filter_upwards [pk,qk] with n p q
  exact fun x hx u hu f w hw => ⟨p x hx u hu f w hw,q x hx u hu f w hw⟩

theorem ShortAlong.left {P Q : ShortRule} (h : ShortAlong (shortAnd P Q)) : ShortAlong P := by
  intro Z inst s
  filter_upwards [h Z s] with k hk
  filter_upwards [hk] with n a
  exact fun x hx u hu f w hw => (a x hx u hu f w hw).1

theorem ShortAlong.right {P Q : ShortRule} (h : ShortAlong (shortAnd P Q)) : ShortAlong Q := by
  intro Z inst s
  filter_upwards [h Z s] with k hk
  filter_upwards [hk] with n a
  exact fun x hx u hu f w hw => (a x hx u hu f w hw).2

theorem shortLocalPrices (marks : ShortMarksStatement) (stage : ShortStageStatement)
    (law : ShortHistoryLawStatement) (blocks : GrowthBlocksStatement) (start : ShortLocalStatement) (lift : ShortLiftStatement)
    (site : ShortSiteStatement) (lim : ShortSecondLimitStatement) (low : ShortLowMomentsStatement)
    (cap : ShortMultiplierStatement) (lc : ShortLeftPayStatement) (two : ShortSecondPayStatement)
    (rest : ShortRestPayStatement) : ShortLocalPricesStatement := by
  intro h
  have a := start blocks h marks stage law
  have b := a.thenApply (lift h)
  have c := (a.thenApply (low h)).join (a.thenApply (cap h.norm))
  have d := c.thenApply lc
  exact ⟨a,b,d.left,(c.join ((a.thenApply (lim h)).join b)).thenApply two,d.right,
    (a.thenApply (site h)).thenApply rest⟩

end
end SKSharp
