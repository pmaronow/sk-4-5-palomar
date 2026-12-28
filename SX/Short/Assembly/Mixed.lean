module
public import SX.Short.Statements.Mixed
public import SX.Short.Assembly.Local

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

theorem shortArms (thermal : Twig.ThermStatement) (shock : ShortShockStatement)
    (past : ShortPastStatement) (future : ShortFutureStatement) (path : ShortPathStatement) :
    ShortArmsStatement := by
  intro s
  obtain ⟨a,ha⟩ := (future s).exists
  filter_upwards [shock thermal s,past s,future s,path s a,eventually_ge_atTop a]
    with k t p q r h
  filter_upwards [t,p,q,r,ha] with n b c d e h'
  intro x hx f
  exact ⟨b x hx f,c x hx f,d x hx f,e x hx (h' x ((Nat.cast_le.mpr h).trans hx) f)⟩

theorem shortArmKernels (lim : ShortReplacementLimitStatement)
    (old : ShortOldArmStatement) (added : ShortNewArmStatement)
    (early : ShortBeforeArmStatement) (late : ShortAfterArmStatement) :
    ShortArmKernelsStatement := by
  intro c
  cases c with
  | prescribed => exact old lim
  | added => exact added lim
  | freshBefore => exact early lim
  | after => exact late lim

theorem shortLanes (lim : ShortReplacementLimitStatement) (borel : ShortResidualBorelStatement)
    (arm : ShortArmsStatement) (kern : ShortArmKernelsStatement)
    (current : ShortWeightedCurrentStatement) (base : ShortLocalPricesStatement)
    (a : ShortMixedTransferStatement) (b : ShortMeanTransferStatement) :
    ShortLanesStatement := by
  intro h c
  have l := (base h).1
  exact ⟨(l.join (l.thenApply (current h))).thenApply (a borel lim arm c (kern c)),
    b borel lim arm c (kern c)⟩

theorem shortReplacementPrices (lim : ShortReplacementLimitStatement)
    (strict : ShortReplacementIdentityStatement) (weak : ShortReplacementWeakStatement)
    (base : ShortLocalPricesStatement) (lanes : ShortLanesStatement) (shift : ShortShiftPoolStatement)
    (mean : ShortMeanPoolStatement) : ShortReplacementStatement := by
  intro h
  exact ⟨fun h' => shift lim strict weak h' (base h').1 (fun c => (lanes h' c).1),
    mean lim strict h (fun c => (lanes h c).2)⟩

end
end SKSharp
