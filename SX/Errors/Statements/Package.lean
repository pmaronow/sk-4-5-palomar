module
public import SX.Errors.Statements.Growth
public import SX.Errors.Statements.Restoration
public import SX.Errors.Statements.SlotsThermal
public import SX.Errors.Statements.Pairing
public import SX.Errors.Statements.Trace
public import SX.Errors.Statements.Readout
public import SX.Final.Interface

@[expose] public section
namespace SKSharp

def ErrSupplementStatement : Prop :=
  ErrGrowthOffsetStatement ∧ ErrProductsDecisionStatement ∧ ErrRestorationTestStatement ∧
  SlotsAugmentStatement ∧ SlotsTiedSeedStatement ∧ SlotsSignedWordStatement ∧
  SlotsShortWordStatement ∧ ErrRepeatedTestStatement ∧ ErrFreshTestStatement ∧
  ErrRowPriceStatement ∧ ErrAllParityStatement ∧ ErrTraceTestStatement ∧
  (OrderedTraceStatement → ErrOrderedPriceStatement)

def ErrPackageStatement : Prop := ErrorsTransferStatement ∧ ErrSupplementStatement

end SKSharp
