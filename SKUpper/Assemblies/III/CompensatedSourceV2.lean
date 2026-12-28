module
public import SKUpper.Statements.III.CompensatedSourceV2

public section
namespace SKUpper
open FourPapersCommon

private def firstNativeAddress : {depth : ℕ} → (T : FiniteTerminalGenealogy depth) → SpinAddress T
  | _, .leaf => ()
  | _, .advance T => firstNativeAddress T
  | _, .fork T _ => Sum.inl (firstNativeAddress T)

theorem realizedSourceChoices_from_realization
    (realized : SourceRealizationStatement) (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) : ∃ choices : SourceChoices D, RealizedSourceChoices D choices := by
  have positiveArity (k : ℕ) (H : HistoryTree k) : 0 < k :=
    Nat.zero_lt_of_lt (H.original.labels.symm (firstNativeAddress H.original.tree)).isLt
  have supplies (k : ℕ) (H : HistoryTree k) :=
    realized D K tag domain.1 domain.2.1 domain.2.2 k H (positiveArity k H)
  exact ⟨fun k H => Classical.choose (supplies k H), fun k H _ => Classical.choose_spec (supplies k H)⟩

theorem compensatedSourcePrunedRecord_of_deps :
    SkeletonExistenceStatement → SameOriginalTerminalStatement → RowPathCompositionStatement →
    OriginalMarginalStatement → OldObservationLawStatement → ObservedAddressStatement →
    CompensatedSourcePrunedRecordLawStatement :=
  fun skeleton terminal path marginal observe address => ⟨skeleton, terminal, path, marginal, observe, address⟩

theorem compensatedSourceV2_of_deps :
    SourceRealizationStatement →
    CompensatedSourceLabelledRowLikelihoodStatement →
    CompensatedSourceVertexAtomChargesStatement →
    CompensatedSourceIncidentBondHeatStatement →
    CompensatedSourceCompensatingFieldHeatStatement →
    CompensatedSourceOldAndFreshAttachmentsStatement →
    CompensatedSourceStrictFutureAttachmentsStatement →
    CompensatedSourceIndependentNormalizerV2Statement →
    CompensatedSourcePrunedRecordLawStatement →
    CompensatedSourceMarkedLimitWithAtomsStatement →
    CompensatedSourceRepeatedSourceJetStatement →
    CompensatedSourcePositiveTreeComparisonStatement → CompensatedSourceV2Statement :=
  fun realized likelihood charges incident field attach future normalizer prune limit jet positive =>
    ⟨realized, likelihood, charges, incident, field, attach, future, normalizer, prune, limit, jet, positive⟩

end SKUpper
