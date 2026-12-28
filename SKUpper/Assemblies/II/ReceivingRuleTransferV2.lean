module
public import SKUpper.Statements.II.ReceivingRuleTransferPartsV2

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SKUpper

private theorem finiteFreeRanks (s : ℝ) : IsFiniteMeasure (freeRanks s) := by
  constructor
  rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private theorem integrable_rankCoefficient {I : Type} [MeasurableSpace I]
    {μ : Measure I} [IsFiniteMeasure μ] {k : I → ℝ → ℝ} {variation : ℝ}
    (hk : Measurable (Function.uncurry k)) (hv : RankVariationBound k variation)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (S : Set (I × ℝ)) :
    Integrable (Function.uncurry k) ((μ.prod ν).restrict S) := by
  obtain ⟨bound, _, _, _, _, hbound, _⟩ := hv
  exact Integrable.of_bound hk.aestronglyMeasurable bound
    (Filter.Eventually.of_forall fun iw => by simpa only [Real.norm_eq_abs, Function.uncurry] using hbound iw.1 iw.2)

theorem receivingRuleNamedFixedTerminalTransferV2_of_deps
    (transfer : ReceivingRuleFixedTerminalTransferStatement) :
    ReceivingRuleNamedFixedTerminalTransferV2Statement := by
  intro I Ω Γ B _ _ _ _ R S entry departure observe represent terminal Z W w A b
    hnamed hS hpay hterminal hZ K _ Ksep hK hdata hactual hmodel hW hbound c hc
  have hreceiver := Marked.fixedReceiverOn_of_kernels R hS hpay terminal Z hterminal hZ K Ksep hK
    (fun i hi => by simpa only [(hnamed i hi).2.2.1, (hnamed i hi).2.2.2.1] using hdata i hi)
    (fun i hi => by simpa only [(hnamed i hi).2.2.1] using hactual i hi)
    (fun i hi => by simpa only [(hnamed i hi).2.2.2.1] using hmodel i hi)
  exact transfer I Ω Γ B R S terminal Z W (fun i a => ∫ r, r ∂K (i,a)) w A b
    hreceiver hW hbound c hc

theorem receivingRuleNativeForwardTransferV2_of_deps
    (transfer : ReceivingRuleWholeSlotTransferStatement) :
    ReceivingRuleNativeForwardTransferV2Statement := by
  intro D I J Ω Γ B E _ _ _ _ _ _ k m n c u l row P A _ record R X modelRow H F
    data pay test C payBand rankBand K π basePrice price variation ε T tied v a h
    L hL B₀ b Ay W hW hU hY
  have hFinite := finiteFreeRanks D.s
  obtain ⟨hchart, _, _, _, _, hselectors, _, hfamily, hfactor, hgrid⟩ := h
  obtain ⟨_, _, _, _, hlaw, heq⟩ := hchart.1
  obtain ⟨_, _, _, _, _, hcMeas, _, hcVar, _⟩ := hselectors
  have hsign := heq.mono (fun _ he => he.1)
  have hpay := hfamily.2.1
  rw [← hpay] at hlaw hsign
  have hk : Integrable (Function.uncurry A.coefficient) R.pay := by
    rw [hpay]
    exact integrable_rankCoefficient hcMeas hcVar A.orderPiece
  refine ⟨hlaw, hsign, prefixChronology_of_budget R.model R.modelPrefix C D.N K ε _ hgrid.2.2.2.2, ?_⟩
  exact transfer J ℝ Ω Γ B R A.base (freeRanks D.s) A.orderPiece C.exteriorDeparture
    F.terminal F.pay F.test v a hfamily hfactor L hL B₀ b Ay W hW hU hY
    (P.paying.coefficient ∘ record) (hk.congr hsign)

theorem receivingRuleNativeReverseTransferV2_of_deps
    (transfer : ReceivingRuleWholeSlotTransferStatement) :
    ReceivingRuleNativeReverseTransferV2Statement := by
  intro D I J Ω Γ B E _ _ _ _ _ _ k m n c u l row P A _ record R X modelRow H F
    data pay test C payBand rankBand K π basePrice price variation ε T tied v a h
    L hL B₀ b Ay W hW hU hY
  have hFinite := finiteFreeRanks D.s
  obtain ⟨hchart, _, _, _, _, hselectors, _, hfamily, hfactor, hgrid⟩ := h
  obtain ⟨hrecord, _, _, _, hlaw, heq⟩ := hchart.1
  obtain ⟨_, _, _, _, _, hcMeas, _, hcVar, _⟩ := hselectors
  have hsign := heq.mono (fun _ he => he.1)
  have hpay := hfamily.2.1
  have hswap : R.pay.map Prod.swap = (A.base.prod (freeRanks D.s)).restrict A.orderPiece := by
    rw [hpay]
    change (((freeRanks D.s).prod A.base).restrict (Prod.swap ⁻¹' A.orderPiece)).map
      Prod.swap = _
    rw [← Measure.restrict_map measurable_swap A.orderMeasurable, Measure.prod_swap]
  rw [← hswap] at hlaw hsign
  have hs := ae_of_ae_map measurable_swap.aemeasurable hsign
  have hk : Integrable (Function.uncurry A.coefficient) (R.pay.map Prod.swap) := by
    rw [hswap]
    exact integrable_rankCoefficient hcMeas hcVar A.orderPiece
  have hcoeff : Integrable (P.paying.coefficient ∘ record ∘ Prod.swap) R.pay :=
    (hk.comp_measurable measurable_swap).congr hs
  refine ⟨?_, hs, prefixChronology_of_budget R.model R.modelPrefix C D.N K ε _ hgrid.2.2.2.2, ?_⟩
  · rw [← Measure.map_map hrecord measurable_swap, hlaw]
  exact transfer ℝ J Ω Γ B R (freeRanks D.s) A.base
    {wi : ℝ × J | (wi.2, wi.1) ∈ A.orderPiece} C.rankDeparture
    F.terminal F.pay F.test v a hfamily hfactor L hL B₀ b Ay W hW hU hY
    (P.paying.coefficient ∘ record ∘ Prod.swap) hcoeff

end SKUpper
