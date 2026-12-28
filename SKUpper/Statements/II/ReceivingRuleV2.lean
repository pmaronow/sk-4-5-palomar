module
public import SKUpper.Statements.II.ReceivingRule
public import SKUpper.Statements.II.ReceivingRuleSelectorPartsV2
public import SKUpper.Statements.II.ReceivingRuleTransferPartsV2

@[expose] public section
namespace SKUpper

def ReceivingRuleV2Statement : Prop :=
  ReceivingRuleFixedMarkFubiniStatement ∧ ReceivingRuleEarlierRevealStatement ∧
    ReceivingRuleNamedFixedTerminalTransferV2Statement ∧
    ReceivingRuleNativeForwardTransferV2Statement ∧ ReceivingRuleNativeReverseTransferV2Statement ∧
    ReceivingRuleThermalLastStatement ∧ ReceivingRuleCovarianceProductBVStatement ∧
    ReceivingRuleDiagonalSelectorBoundV2Statement

end SKUpper
