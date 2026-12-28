module
public import SX.Short.Statements.Weights
public import SX.Short.Assembly.Higher

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

theorem shortSweep (p : ShortPanelInputs) (h : ShortWeightInputs)
    (shell : ShortShellStatement) (support : ShortSupportStatement)
    (data : ShortLocalPricesStatement) : ShortSweepStatement := by
  intro input
  have base := (data input).1
  have mass := base.thenApply (h.mass input.norm input.strip)
  have sup := shortSupportAlong support
  have setup : ShortAlong shortNormData := base.join (mass.join shell)
  have near := (base.join ((setup.thenApply h.test).join (setup.thenApply h.near))).thenApply h.localPair
  have cross := (base.join (mass.join sup)).thenApply (h.cross p.prune)
  have far := ((base.join mass).join (cross.join sup)).thenApply h.other
  have coef := (base.join mass).thenApply (h.coef input.norm p.count)
  exact (((base.join coef).join (near.join far)).thenApply (h.change p.count)).thenApply h.pay

theorem shortZero (marks : ShortMarksStatement) (stage : ShortStageStatement)
    (adm : ShortAdmissibleStatement) (hold : ShortHoldStatement) (frac : ShortFractionStatement) :
    ShortZeroStatement := by
  intro input Z inst s
  filter_upwards [hold input Z s] with k hk
  filter_upwards [hk] with n hn
  intro x hx u hu f w hw
  have st := stage u hu w hw (marks u hu w (by omega))
  exact frac u hu f w k (adm u hu k w st) (hn x hx u hu f w hw)

end
end SKSharp
