module
public import SKUpper.Assemblies.III.PairedResponseV5
public import SKUpper.Assemblies.VI.ReservedOriginalReferenceClockV14
public import SKUpper.Assemblies.VI.ReservedScalarResponseRestartV5
public import SKUpper.Joint.DistinctCreationLegacyAgreementV5
public import SKUpper.Statements.VI.HardSelectedExteriorPricesV4

@[expose] public section
noncomputable section

open MeasureTheory FourPapersCommon QuantitativePaper
open scoped BigOperators

namespace SKUpper

theorem ReservedClassTermRelabelV6.rawPhysicalMoment_eq {D : Trial} {strict : Bool} {c : Fin 13}
    {H J : HistoryTree 4} {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (R : ReservedClassTermRelabelV6 D strict c X Y) (q : Level) :
    physicalSourceMoment D X 2 3 (protectedValue q X) =
      physicalSourceMoment D Y 2 3 (protectedValue q Y) := by
  let spinTest (σ : Fin X.arity → Configuration D.N) := protectedValue q X σ *
    physicalRawPair D X.history.original X.first σ * physicalRawPair D X.history.original X.second σ
  let test (y : ObservedTreeSample D.N X.arity 3) := spinTest y.2.1
  have measured : Measurable test := (measurable_of_finite spinTest).comp measurable_snd.fst
  change (∫ y, test y ∂physicalSummandLaw D X 2 3) = _
  rw [← R.physical, integral_map (measurable_reservedObservedRelabelV6 R.spin).aemeasurable
    measured.aestronglyMeasurable]
  have firstMeet := R.meets X.first.1 X.first.2
  have secondMeet := R.meets X.second.1 X.second.2
  change pairMeet X.history.original X.first = _ at firstMeet
  change pairMeet X.history.original X.second = _ at secondMeet
  rw [R.first] at firstMeet
  rw [R.second] at secondMeet
  have firstLeft : R.spin X.first.1 = Y.first.1 := congrArg Prod.fst R.first
  have firstRight : R.spin X.first.2 = Y.first.2 := congrArg Prod.snd R.first
  have secondLeft : R.spin X.second.1 = Y.second.1 := congrArg Prod.fst R.second
  have secondRight : R.spin X.second.2 = Y.second.2 := congrArg Prod.snd R.second
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [Function.comp_apply, test, spinTest, reservedObservedRelabelV6, protectedValue,
    physicalRawPair, R.original, firstMeet, secondMeet, firstLeft, firstRight, secondLeft, secondRight]

set_option maxHeartbeats 600000 in
theorem ReservedInvertibleClassTransportV14.quadraticValue_eq_of_trial {D : Trial}
    {A B : ConnectedAppends D 4} {strict : Bool} {c : Fin 13}
    (R : ReservedInvertibleClassTransportV14 D strict c A B) (q : Level)
    {K : Constants D.β} {tag : TrialClass} (trial : SectionFive D K tag)
    (variance : VarianceMapTransportStatement) (matchLaw : MatchLabelledAncestorLevelsStatement) :
    protectedQuadraticWith D q A = protectedQuadraticWith D q B := by
  have clock := variance D K tag trial
  let payoff {H : HistoryTree 4} (X : ConnectedSummand H) : ℝ :=
    scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 2 3 (protectedValue q X)
  have equalPayoff {H J : HistoryTree 4} {X : ConnectedSummand H} {Y : ConnectedSummand J}
      (relabel : ReservedClassTermRelabelV6 D strict c X Y) : payoff X = payoff Y := by
    have scalar : scalarSourceCumulant D X 0 1 = scalarSourceCumulant D Y 0 1 := by
      cases tag
      · exact relabel.scalar_eq_identityV14 clock matchLaw
      · exact relabel.scalar_eq clock.1 (responseScalarRow_admissibleV5 D clock.1 clock.2) matchLaw
      · exact relabel.scalar_eq clock.1 (responseScalarRow_admissibleV5 D clock.1 clock.2) matchLaw
    simp only [payoff, scalar, relabel.rawPhysicalMoment_eq q]
  exact congrArg (sourcePrefactor D true * ·) (R.integral_eq payoff equalPayoff)

theorem orderedQuadratic_eq_protectedPacketV14
    (spans : ReservedStrictClassTransportSpanV14Statement)
    (variance : VarianceMapTransportStatement) (matchLaw : MatchLabelledAncestorLevelsStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (trial : SectionFive D K tag)
    {p q : Level} (hq : 0 < q) (order : q ≤ p) (hp : p < 1)
    (packet : protectedAppendsChoice D p q) :
    orderedQuadratic D p q = protectedQuadraticWith D q packet.val := by
  have available : Nonempty (protectedAppendsChoice D p q) := ⟨packet⟩
  rw [orderedQuadratic, dite_eq_left available]
  rcases order.eq_or_lt with rfl | sep
  · obtain ⟨R⟩ := reservedInvertibleTiedClassTransportV14 hq hp (Classical.choice available) packet 0
    exact R.quadraticValue_eq_of_trial q trial variance matchLaw
  · obtain ⟨span⟩ := spans D hq sep hp (Classical.choice available) packet 0
    exact (span.fromReference.quadraticValue_eq_of_trial q trial variance matchLaw).trans
      (span.fromPaired.quadraticValue_eq_of_trial q trial variance matchLaw).symm

theorem signedSiteIntegral_eq_pairedSiteIntegralV5_of_protectedChoiceTransports
    (spans : ReservedStrictClassTransportSpanV14Statement)
    (variance : VarianceMapTransportStatement) (matchLaw : MatchLabelledAncestorLevelsStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ} {E : ExtractionInput}
    {precision Δ Cw Cg : ℝ} (domain : NonreservedActualBandDomainV3 D K tag i E precision Δ Cw Cg)
    (selection : ProtectedReuseSelectionV2 D) (tied : Bool) :
    signedSiteIntegral D (orderedTest (extractIndexedV2 D E precision)) tied =
      pairedSiteIntegralV5 selection (orderedTest (extractIndexedV2 D E precision)) tied := by
  obtain ⟨trial, _, _, _, _, _, _, _, _, _, pairs, _, _⟩ := domain.1
  unfold signedSiteIntegral pairedSiteIntegralV5 weightedResponseIntegral
  apply integral_congr_ae
  filter_upwards [pairs] with z hz
  have hq : 0 < z.2 := hz.2.1.2.1
  have sep : z.2 < z.1 := hz.2.2.1
  have hp : z.1 < 1 := hz.1.2.2
  have interior := And.intro hq (And.intro sep hp)
  let packet := selection z.1 z.2 hq sep hp
  have hStrict := orderedQuadratic_eq_protectedPacketV14 spans variance matchLaw trial hq sep.le hp packet.strict
  have hTied := orderedQuadratic_eq_protectedPacketV14 spans variance matchLaw trial hq le_rfl (sep.trans hp) packet.tied
  cases tied
  · simp only [orderedEvaluation, orderedSiteError, pairedSitePhaseV5, pairedQuadraticPhaseV5,
      Bool.false_eq_true, ite_false, hStrict, protectedReuseOnV2, dite_eq_left interior, packet]
  · simp only [orderedEvaluation, orderedSiteError, pairedSitePhaseV5, pairedQuadraticPhaseV5,
      ite_true, hTied, protectedReuseOnV2, dite_eq_left interior, packet]

theorem signedSiteIntegral_eq_pairedSiteIntegralV5_on_saved_test
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ} {E : ExtractionInput}
    {precision Δ Cw Cg : ℝ} {X : IndexedTest}
    (domain : NonreservedActualBandDomainV3 D K tag i E precision Δ Cw Cg)
    (test : ReservedTrialTestV2On D K i E precision X) (selection : ProtectedReuseSelectionV2 D)
    (tied : Bool) : signedSiteIntegral D (orderedTest X) tied =
      pairedSiteIntegralV5 selection (orderedTest X) tied := by
  rw [test.2.1]
  exact signedSiteIntegral_eq_pairedSiteIntegralV5_of_protectedChoiceTransports
    reservedStrictClassTransportSpanV14_of_nativePaddingV15 Marked.trialVarianceTransportV4
    Marked.matchLabelledAncestorLevelsV3 domain selection tied

theorem selectedRecoveryReportAgreementV4_of_exceptionalCore_on_saved_test
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ} {E : ExtractionInput}
    {precision Δ Cw Cg : ℝ} {X : IndexedTest}
    (domain : NonreservedActualBandDomainV3 D K tag i E precision Δ Cw Cg)
    (test : ReservedTrialTestV2On D K i E precision X) (selection : ProtectedReuseSelectionV2 D)
    (signed : signedClassIntegral D 11 (orderedTest X) + signedClassIntegral D 12 (orderedTest X) =
      pairedSignedClassIntegralV2 selection 11 (orderedTest X) +
        pairedSignedClassIntegralV2 selection 12 (orderedTest X))
    (absolute : |signedClassIntegral D 11 (orderedTest X)| + |signedClassIntegral D 12 (orderedTest X)| ≤
      |pairedSignedClassIntegralV2 selection 11 (orderedTest X)| +
        |pairedSignedClassIntegralV2 selection 12 (orderedTest X)|) :
    SelectedRecoveryReportAgreementV4 X selection := by
  let legacy (c : Fin 13) := signedClassIntegral D c (orderedTest X)
  let paired (c : Fin 13) := pairedSignedClassIntegralV2 selection c (orderedTest X)
  let common := (nonreservedClasses.erase 11).erase 12
  have eqClass (c : Fin 13) (h11 : c ≠ 11) (h12 : c ≠ 12) : legacy c = paired c := by
    unfold legacy paired
    rw [test.2.1]
    exact integral_congr_ae (signedClassAgreementV5_of_protectedChoiceTransports
      reservedStrictClassTransportSpanV14_of_nativePaddingV15 Marked.trialVarianceTransportV4
      Marked.matchLabelledAncestorLevelsV3 domain selection c h11 h12)
  have commonEq (f : ℝ → ℝ) : (∑ c ∈ common, f (legacy c)) = ∑ c ∈ common, f (paired c) := by
    apply Finset.sum_congr rfl
    intro c h
    obtain ⟨h12, rest⟩ := Finset.mem_erase.mp h
    exact congrArg f (eqClass c (Finset.mem_erase.mp rest).1 h12)
  have split (f : Fin 13 → ℝ) :
      (∑ c ∈ nonreservedClasses, f c) = (∑ c ∈ common, f c) + (f 11 + f 12) := by
    have h11 := Finset.sum_erase_add (s := nonreservedClasses) f (by decide : 11 ∈ nonreservedClasses)
    have h12 := Finset.sum_erase_add (s := nonreservedClasses.erase 11) f (by decide : 12 ∈ nonreservedClasses.erase 11)
    dsimp only [common]
    linarith only [h11, h12]
  have eqSite := signedSiteIntegral_eq_pairedSiteIntegralV5_on_saved_test domain test selection
  refine ⟨?_, ?_, ?_, fun c hc => ?_⟩
  · have eq : (∑ c ∈ nonreservedClasses, legacy c) = ∑ c ∈ nonreservedClasses, paired c := by
      rw [split legacy, split paired]
      exact congrArg₂ (· + ·) (commonEq id) signed
    unfold signedNonreservedSum pairedSignedNonreservedSumV5
    rw [eqSite true, eqSite false, eq]
  · have bound : (∑ c ∈ nonreservedClasses, |legacy c|) ≤ ∑ c ∈ nonreservedClasses, |paired c| := by
      rw [split (fun c => |legacy c|), split (fun c => |paired c|), commonEq abs]
      exact add_le_add_right absolute _
    unfold nonreservedCoreAbsoluteSum pairedNonreservedCoreAbsoluteSumV5
    exact add_le_add_right bound _
  · unfold nonreservedSiteAbsoluteSum
    rw [eqSite true, eqSite false]
  · exact eqClass c (by rcases hc with rfl | rfl <;> decide) (by rcases hc with rfl | rfl <;> decide)

end SKUpper
