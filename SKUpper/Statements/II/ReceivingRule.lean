module
public import SKUpper.Statements.II.ReceivingRuleParts

@[expose] public section
namespace SKUpper

def ReceivingRuleStatement : Prop :=
  ReceivingRuleFixedMarkFubiniStatement ∧ ReceivingRuleEarlierRevealStatement ∧
  ReceivingRuleFixedTerminalTransferStatement ∧ ReceivingRuleWholeSlotTransferStatement ∧
  ReceivingRuleThermalLastStatement ∧ ReceivingRuleCovarianceProductBVStatement ∧
  ReceivingRuleDiagonalSelectorBoundStatement

end SKUpper
