module
public import SKUpper.Statements.III.ReceiveProjectionFamiliesV3
public import SKUpper.Assemblies.II.ReceivingRuleV3

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace SKUpper

private theorem finiteFreeRankMeasure (s : ℝ) : IsFiniteMeasure (freeRanks s) := by
  constructor
  rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private theorem signedRankCoefficientIntegrable {I J : Type} [MeasurableSpace I]
    [MeasurableSpace J] (μ : Measure J) [IsFiniteMeasure μ]
    (label : J → I × ℝ) (hlabel : Measurable label)
    (k : I → ℝ → ℝ) (hk : Measurable (Function.uncurry k))
    {variation : ℝ} (hv : RankVariationBound k variation) :
    Integrable (Function.uncurry k ∘ label) μ := by
  obtain ⟨bound, _, _, _, _, habs, _⟩ := hv
  exact Integrable.of_bound (hk.comp hlabel).aestronglyMeasurable bound
    (Filter.Eventually.of_forall fun j => by
      simpa only [Real.norm_eq_abs, Function.comp_apply, Function.uncurry] using
        habs (label j).1 (label j).2)

theorem receiveProjectionEstimatesForwardFamilyReceiverV3_of_deps
    (transfer : ReceivingRuleWholeSlotTransferStatement) :
    ReceiveProjectionEstimatesForwardFamilyReceiverV3Statement := by
  intro D I J Ω Γ B E _ _ _ _ _ _ k m n c u l row P A _ record R X Z modelRow H F
    data pay test C payBand rankBand K π basePrice price variation ε T tied v a h
    L hL B₀ b Ay W hW hU hY
  have : IsFiniteMeasure (freeRanks D.s) := finiteFreeRankMeasure D.s
  obtain ⟨hpay, hsign⟩ := h.paying_transport
  obtain ⟨_, _, _, _, _, hcMeas, _, hcVar, _⟩ := h.selectors
  have hk : Integrable (Function.uncurry A.coefficient) R.pay := by
    rw [h.family.2.1]
    exact signedRankCoefficientIntegrable _ id measurable_id A.coefficient hcMeas hcVar
  refine ⟨?_, ?_, hpay, hsign, h.precision,
    prefixChronology_of_budget R.model R.modelPrefix C D.N K ε _ h.precision.2.2.2.2, ?_⟩
  · intro iw hiw
    exact ⟨h.actual_separator hiw,
      ((h.designated iw hiw).2.1).trans (h.departure iw hiw).symm,
      h.chart.readout_law hiw⟩
  · intro q
    rw [hL q, R.usualPrefix, h.representative.1]
  · exact transfer J ℝ Ω Γ B R A.base (freeRanks D.s) A.orderPiece C.exteriorDeparture
      F.terminal F.pay F.test v a h.family h.retainedFactor L hL B₀ b Ay W hW hU hY
      (P.paying.coefficient ∘ record) (hk.congr hsign)

theorem receiveProjectionEstimatesReverseFamilyReceiverV3_of_deps
    (transfer : ReceivingRuleWholeSlotTransferStatement) :
    ReceiveProjectionEstimatesReverseFamilyReceiverV3Statement := by
  intro D I J Ω Γ B E _ _ _ _ _ _ k m n c u l row P A _ record R X Z modelRow H F
    data pay test C payBand rankBand K π basePrice price variation ε T tied v a h
    L hL B₀ b Ay W hW hU hY
  have : IsFiniteMeasure (freeRanks D.s) := finiteFreeRankMeasure D.s
  obtain ⟨hpay, hsign⟩ := h.paying_transport
  obtain ⟨_, _, _, _, _, hcMeas, _, hcVar, _⟩ := h.selectors
  have hk : Integrable (Function.uncurry A.coefficient ∘ Prod.swap) R.pay := by
    rw [h.family.2.1]
    exact signedRankCoefficientIntegrable _ Prod.swap measurable_swap A.coefficient hcMeas hcVar
  refine ⟨?_, ?_, hpay, hsign, h.precision,
    prefixChronology_of_budget R.model R.modelPrefix C D.N K ε _ h.precision.2.2.2.2, ?_⟩
  · intro iw hiw
    have hiw' : iw.swap ∈ Prod.swap ⁻¹' A.orderPiece := by
      simpa only [mem_preimage, Prod.swap_swap] using hiw
    exact ⟨h.actual_separator hiw,
      ((h.designated iw.swap hiw').2.1).trans (h.departure iw.swap hiw').symm,
      h.chart.readout_law hiw⟩
  · intro q
    rw [hL q, R.usualPrefix, h.representative.1]
  · exact transfer ℝ J Ω Γ B R (freeRanks D.s) A.base (Prod.swap ⁻¹' A.orderPiece) C.rankDeparture
      F.terminal F.pay F.test v a h.family h.retainedFactor L hL B₀ b Ay W hW hU hY
      (P.paying.coefficient ∘ record ∘ Prod.swap) (hk.congr hsign)

theorem receiveProjectionRawTransfersV3_of_deps
    (fixed : ReceivingRuleFixedTerminalTransferStatement)
    (wholeSlot : ReceivingRuleWholeSlotTransferStatement) : ReceiveProjectionRawTransfersV3Statement :=
  ⟨receivingRuleNamedFixedTerminalTransferV3_of_deps fixed,
    receiveProjectionEstimatesForwardFamilyReceiverV3_of_deps wholeSlot,
    receiveProjectionEstimatesReverseFamilyReceiverV3_of_deps wholeSlot⟩

theorem receiveProjectionRawTransfersV3_of_rule
    (h : ReceivingRuleStatement) : ReceiveProjectionRawTransfersV3Statement :=
  receiveProjectionRawTransfersV3_of_deps h.2.2.1 h.2.2.2.1

end SKUpper
