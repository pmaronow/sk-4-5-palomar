module
public import SKUpper.Statements.II.ReceivingRuleV2
public import SKUpper.Assemblies.II.ReceivingRuleSelectorV2
public import SKUpper.Assemblies.II.ReceivingRuleTransferV2

@[expose] public section
namespace SKUpper

theorem receivingRuleV2_of_legacy (h : ReceivingRuleStatement) :
    ReceivingRuleV2Statement := by
  obtain ⟨fubini, earlier, fixed, family, thermal, variation, diagonal, exterior, free⟩ := h
  exact ⟨fubini, earlier, receivingRuleNamedFixedTerminalTransferV2_of_deps fixed,
    receivingRuleNativeForwardTransferV2_of_deps family,
    receivingRuleNativeReverseTransferV2_of_deps family,
    thermal, variation,
    receivingRuleDiagonalSelectorBoundV2_of_parts diagonal
      (receivingRuleExteriorSelectorV2_of_legacy exterior)
      (receivingRuleFreeSelectorV2_of_legacy free)⟩

end SKUpper
