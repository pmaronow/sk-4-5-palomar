module
public import SKUpper.Statements.II.ReceivingRuleV3
public import SKUpper.Assemblies.II.ReceivingRuleV2

@[expose] public section
noncomputable section
open MeasureTheory

namespace SKUpper

theorem receivingRuleNamedFixedTerminalTransferV3_of_deps
    (transfer : ReceivingRuleFixedTerminalTransferStatement) :
    ReceivingRuleNamedFixedTerminalTransferV3Statement := by
  intro I Ω Γ B E _ _ _ _ _ m n k u l row modelRow P F R X H G v w W A b
    h hw hfirst hbound hc
  let Q := (R.actual : Measure Ω)
  have hpay : Integrable P.coefficient R.pay := by rw [h.paying]; exact hc
  obtain ⟨_, hmatch, _, hi₂, _⟩ := transfer I Ω Γ B R F.piece X.terminal
    (G.terminal ∘ H.sample) W v w A b h.receiver hw hbound P.coefficient hpay
  rw [h.paying] at hmatch hi₂
  have halign : (fun i => ∫ x, X.first i x * X.terminal i x ∂Q) =ᵐ[P.law]
      fun i => ∫ x, w i (R.observe i x) * X.terminal i x ∂Q := by
    filter_upwards [F.supported] with i hi
    exact integral_congr_ae ((hfirst i hi).mono fun x hx => congrArg (· * X.terminal i x) hx)
  have heq := halign.trans hmatch
  have hweighted : (fun i => P.coefficient i * (∫ x, X.first i x * X.terminal i x ∂Q))
      =ᵐ[P.law] fun i => P.coefficient i * (∫ x, W x * v i (R.represent i x) ∂(R.model : Measure Γ)) :=
    heq.mono fun i hi => congrArg (P.coefficient i * ·) hi
  exact ⟨fun _ hi => h.conditionalExpectations hi, heq,
    hi₂.congr hweighted.symm, hi₂, integral_congr_ae hweighted⟩

theorem receivingRuleV3_of_legacy (h : ReceivingRuleStatement) : ReceivingRuleV3Statement := by
  obtain ⟨fubini, earlier, _, forward, reverse, thermal, variation, selectors⟩ :=
    receivingRuleV2_of_legacy h
  exact ⟨fubini, earlier, receivingRuleNamedFixedTerminalTransferV3_of_deps h.2.2.1,
    forward, reverse, thermal, variation, selectors⟩

end SKUpper
