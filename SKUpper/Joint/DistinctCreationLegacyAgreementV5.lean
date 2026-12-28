module
public import SKUpper.Assemblies.III.SignedDistinctCreationV5
public import SKUpper.Assemblies.III.PairedProtectedSelectionV6
public import SKUpper.Assemblies.VI.ReservedOriginalReferenceClockV14
public import SKUpper.MarkedAdapters.AttachmentRankIntake

@[expose] public section
noncomputable section

open MeasureTheory

namespace SKUpper

private theorem componentClassValue_eq_protectedPacketV14
    (spans : ReservedStrictClassTransportSpanV14Statement)
    (variance : VarianceMapTransportStatement) (matchLaw : MatchLabelledAncestorLevelsStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (trial : SectionFive D K tag)
    {p q : Level} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1)
    (packet : protectedAppendsChoice D p q) (c : Fin 13) :
    componentClassValue D p q c = componentClassValueWith D q packet.val (decide (q < p)) c := by
  have available : Nonempty (protectedAppendsChoice D p q) := ⟨packet⟩
  rw [componentClassValue, dite_eq_left available]
  rcases hqp.eq_or_lt with rfl | sep
  · obtain ⟨transport⟩ := reservedInvertibleTiedClassTransportV14 hq hp
      (Classical.choice available) packet c
    simpa only [lt_irrefl, decide_false] using transport.classValue_of_trialV14 q trial variance matchLaw
  · obtain ⟨span⟩ := spans D hq sep hp (Classical.choice available) packet c
    simpa only [sep, decide_true] using
      (span.fromReference.classValue_of_trialV14 q trial variance matchLaw).trans
        (span.fromPaired.classValue_of_trialV14 q trial variance matchLaw).symm

theorem signedClassAgreementV5_of_protectedChoiceTransports
    (spans : ReservedStrictClassTransportSpanV14Statement)
    (variance : VarianceMapTransportStatement) (matchLaw : MatchLabelledAncestorLevelsStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ} {E : ExtractionInput}
    {Kext Δ Cw Cg : ℝ} (domain : NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg)
    (selection : ProtectedReuseSelectionV2 D) (c : Fin 13) (h11 : c ≠ 11) (h12 : c ≠ 12) :
    (fun z => responseWeight D z * signedClassIntegrand D c z) =ᵐ[orderedTest (extractIndexedV2 D E Kext)]
      (fun z => responseWeight D z * pairedSignedClassV2 selection c z) := by
  obtain ⟨trial, _, _, _, _, _, _, _, _, _, pairs, _, _⟩ := domain.1
  filter_upwards [pairs] with z hz
  have hq : 0 < z.2 := hz.2.1.2.1
  have sep : z.2 < z.1 := hz.2.2.1
  have hp : z.1 < 1 := hz.1.2.2
  have interior := And.intro hq (And.intro sep hp)
  let A := selection z.1 z.2 hq sep hp
  have strict : componentClassValue D z.1 z.2 c = componentClassValueWith D z.2 A.strict.val true c := by
    simpa only [sep, decide_true] using
      componentClassValue_eq_protectedPacketV14 spans variance matchLaw trial hq sep.le hp A.strict c
  have tied : componentClassValue D z.2 z.2 c = componentClassValueWith D z.2 A.tied.val false c := by
    simpa only [lt_irrefl, decide_false] using
      componentClassValue_eq_protectedPacketV14 spans variance matchLaw trial hq le_rfl (sep.trans hp) A.tied c
  simp only [signedClassIntegrand, sep.ne', h11, h12, ite_false, pairedSignedClassV2,
    protectedReuseOnV2, dite_eq_left interior, ProtectedReuseChoiceV2.signedClass, strict, tied, A]

theorem distinctCreationSelectionAgreementV5_of_choiceTransports
    (realize : SourceRealizationStatement) (spans : ReservedStrictClassTransportSpanV14Statement)
    (variance : VarianceMapTransportStatement) (matchLaw : MatchLabelledAncestorLevelsStatement) :
    DistinctCreationSelectionAgreementV5Statement := by
  intro D K tag i E Kext Δ Cw Cg domain
  have trial := domain.1.1
  obtain ⟨source, realized⟩ := Marked.chooseRealizedSource realize K tag ⟨trial.1, trial.2.1, trial⟩
  refine ⟨protectedReuseSelectionOfRealizedV6 D source realized, ?_⟩
  intro c _ hhi
  have h11 : c ≠ 11 := by
    intro h
    subst c
    exact (by decide : ¬ (11 : Fin 13).val ≤ 10) hhi
  have h12 : c ≠ 12 := by
    intro h
    subst c
    exact (by decide : ¬ (12 : Fin 13).val ≤ 10) hhi
  exact signedClassAgreementV5_of_protectedChoiceTransports spans variance matchLaw domain _ c h11 h12

theorem distinctCreationSelectionAgreementV5_of_nativePadding : DistinctCreationSelectionAgreementV5Statement :=
  distinctCreationSelectionAgreementV5_of_choiceTransports Marked.sourceRealizationV2
    reservedStrictClassTransportSpanV14_of_nativePaddingV15 Marked.trialVarianceTransportV4
    Marked.matchLabelledAncestorLevelsV3

end SKUpper
