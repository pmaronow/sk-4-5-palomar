module
public import SX.Short.Statements.Books
public import SX.Short.Statements.ShellBounds

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

structure ShortShellLeaves : Prop where
  j01 : Shell.ShellBaseStatement
  j02 : Shell.ShellRatesStatement
  j03 : Shell.ShellComparisonStatement
  j04 : Shell.ShellBinsStatement
  j05 : Shell.ShellDyadicStatement
  j06 : Shell.ShellSumStatement
  j07 : Shell.ShellPredictorStatement
  j08 : Shell.ShellThermalStatement
  j09 : Shell.ShellTransferStatement
  j10 : Shell.ShellTrimStatement
  j11 : Shell.ShellInterpolateStatement
  j12 : Shell.ShellHighStatement
  j13 : Shell.ShellWindowStatement

def ShortCoreStatement : Prop :=
  ShortHoldStatement → (ShortSeedFamilyStatement → ShortMeanPricesStatement) →
    ShortTransferProposedStatement

end
end SKSharp
