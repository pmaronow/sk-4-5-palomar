module
public import SKUpper.Statements.II.ReceivingRuleSelectorPartsV2

@[expose] public section
namespace SKUpper

theorem receivingRuleExteriorSelectorV2_of_legacy
    (h : ReceivingRuleExteriorSelectorStatement) :
    ReceivingRuleExteriorSelectorV2Statement := by
  intro D band I _ μ π _ C b₀ hC hμ S k hk B depth j
  exact h D band I μ π C b₀ hC hμ S k hk B.prefixLengthsV2 depth j

theorem receivingRuleFreeSelectorV2_of_legacy
    (h : ReceivingRuleFreeSelectorStatement) :
    ReceivingRuleFreeSelectorV2Statement := by
  intro D band I B depth j
  exact h D band I B.prefixLengthsV2 depth j

theorem receivingRuleDiagonalSelectorBoundV2_of_parts :
    ReceivingRuleDiagonalOccurrenceStatement → ReceivingRuleExteriorSelectorV2Statement →
    ReceivingRuleFreeSelectorV2Statement → ReceivingRuleDiagonalSelectorBoundV2Statement :=
  fun diagonal exterior free => ⟨diagonal, exterior, free⟩

end SKUpper
