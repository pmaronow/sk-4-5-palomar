module
public import SX.Short.Statements.Core
public import SX.Short.Statements.Shift
public import SX.Short.Statements.Mean

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

structure ShortLeaves : Prop where
  core : ShortCoreLeaves
  shell : ShortShellLeaves
  shift : ShortShiftInputs
  mean : ShortMeanLeaves

def ShortPackageStatement : Prop := ShortLeaves → ShortTransferProposedStatement

def ShortEarlyPackageStatement : Prop :=
  ShortLeaves → ShortMaskLeaves → ShortSummableTransferStatement

end
end SKSharp
