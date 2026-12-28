module
public import SKUpper.Statements.II.ReceivingRuleV3
public import SKUpper.Statements.II.ReceivingRuleTransferPartsV3

@[expose] public section

namespace SKUpper

def ReceivingRuleV4Statement : Prop :=
  ReceivingRuleFixedMarkFubiniStatement ∧ ReceivingRuleEarlierRevealStatement ∧
    ReceivingRuleNamedFixedTerminalTransferV3Statement ∧
    ReceivingRuleNativeForwardTransferV3Statement ∧ ReceivingRuleNativeReverseTransferV3Statement ∧
    ReceivingRuleThermalLastStatement ∧ ReceivingRuleCovarianceProductBVStatement ∧
    ReceivingRuleDiagonalSelectorBoundV2Statement

end SKUpper
