module
public import SKUpper.Assemblies.III.PairedReservedPriceV5
public import SKUpper.Assemblies.III.ReservedFreshSlotSplitV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper

def reservedPairedReplacementPhaseV5 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (a : ℝ) (raw tied : Bool) (z : Level × Level) : ℝ :=
  protectedReuseOnV2 selection
    (fun A => (if tied then 1 else -1) * responseWeight D z *
      reservedReplacementWith D z.2 a (if tied then A.tied.val else A.strict.val) raw) z.1 z.2

def ReservedActualRow.OnSelectionV5 {D : Trial} {π : Measure (Level × Level)} {a C V : ℝ}
    {raw : Bool} {i precision : ℕ} (R : ReservedActualRow D π a raw i precision C V)
    (selection : ProtectedReuseSelectionV2 D) : Prop :=
  ∀ᵐ y ∂Marked.creationMeasure π D.s R.r R.term.occupied,
    ∀ hy : y ∈ R.term.occupied,
      ∃ h : 0 < y.1.2 ∧ y.1.2 < y.1.1 ∧ y.1.1 < 1,
        let A := selection y.1.1 y.1.2 h.1 h.2.1 h.2.2
        (R.term.calculation ⟨y,hy⟩).val = if R.term.tied then A.tied.val else A.strict.val

structure ReservedPairedActualMeetReplayV5 (D : Trial) (selection : ProtectedReuseSelectionV2 D)
    (X : IndexedTest) (i : ℕ) (C V a : ℝ) : Prop where
  moment : MomentTrial D
  rows : ∀ (raw : Bool) (precision : ℕ), 0 < precision →
    let π := orderedTest X
    ∃ rows : List (ReservedActualRow D π a raw i precision C V),
      (∀ R ∈ rows, R.OnSelectionV5 selection) ∧
      (∀ᵐ z ∂π, ∀ phase : Bool,
        let value := ((rows.filter (fun R => R.term.tied == phase)).map (fun R =>
          ∫ w, R.term.integrand (z,w) ∂Measure.pi (fun _ : Fin R.r => freeRanks D.s))).sum
        reservedActualPhaseValue D a raw phase z = value ∧
          reservedPairedReplacementPhaseV5 selection a raw phase z = value) ∧
      let strict := rows.filter (fun R => !R.term.tied)
      let tied := rows.filter (fun R => R.term.tied)
      let base := fun (L : List (ReservedActualRow D π a raw i precision C V)) =>
        (L.map (fun R => R.term.variation π R.term.occupied)).sum
      reservedOccurrenceBounds D π i C (base strict) (base tied) ∧
      ∀ rankBand depth j,
        let expense := fun (parent : Bool) (L : List (ReservedActualRow D π a raw i precision C V)) =>
          (L.map (fun R => ∑ b : Fin R.count,
            let P := R.piece b
            if P.bands R.term.slot = rankBand then
              (if parent then P.parent depth j else P.variation depth j)
            else 0)).sum
        reservedOccurrenceBounds D π i C (expense false strict) (expense false tied) ∧
        reservedOccurrenceBounds D π i C (expense true strict) (expense true tied)

namespace ReservedPairedActualMeetReplayV5
variable {D : Trial} {selection : ProtectedReuseSelectionV2 D}
  {X : IndexedTest} {i : ℕ} {C V a : ℝ}
  (replay : ReservedPairedActualMeetReplayV5 D selection X i C V a)

include replay

theorem legacyCertificate : ReservedActualMeetCertificate D (orderedTest X) i C V a := by
  refine ⟨replay.moment, ?_⟩
  intro raw precision hprecision
  obtain ⟨rows, _, phases, charges⟩ := replay.rows raw precision hprecision
  exact ⟨rows, phases.mono (fun _ h tied => (h tied).1), charges⟩

theorem replacementPhases (raw : Bool) :
    ∀ᵐ z ∂orderedTest X, ∀ tied : Bool,
      reservedPairedReplacementPhaseV5 selection a raw tied z =
        reservedActualPhaseValue D a raw tied z := by
  obtain ⟨_, _, phases, _⟩ := replay.rows raw 1 Nat.one_pos
  exact phases.mono fun _ h tied => (h tied).2.trans (h tied).1.symm

end ReservedPairedActualMeetReplayV5

def ReservedPrivateForkPhaseAgreementV5 (D : Trial) (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) : Prop :=
  ∀ᵐ z ∂π, reservedPairedComponentPhaseV5 selection 3 false z =
    reservedLegacyComponentPhaseV5 D 3 false z

private theorem legacyTiedClassFour_zero (D : Trial) (q : Level) : componentClassValue D q q 3 = 0 := by
  have noThree (O Q : TestedOrigin) (a b : OverlapPart) (P : ProtectedPart) :
      componentClass false O Q a b P ≠ some (3 : Fin 13) := by
    cases O <;> cases Q <;> cases a <;> cases b <;> cases P <;> simp [componentClass]
  unfold componentClassValue
  split
  · simp [componentClassValueWith, noThree, ConnectedAppends.integral, withinMoveIntegral,
      rankedSourceEvaluation]
  · rfl

private theorem reservedTiedClassFourPhases (D : Trial) (selection : ProtectedReuseSelectionV2 D)
    (z : Level × Level) :
    reservedPairedComponentPhaseV5 selection 3 true z =
      reservedLegacyComponentPhaseV5 D 3 true z := by
  by_cases h : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1
  · simp [reservedPairedComponentPhaseV5, protectedReuseOnV2, h, reservedLegacyComponentPhaseV5,
      legacyTiedClassFour_zero, ProtectedReuseChoiceV2.tiedClassThree_zero]
  · simp [reservedPairedComponentPhaseV5, protectedReuseOnV2, h, reservedLegacyComponentPhaseV5,
      legacyTiedClassFour_zero]

def ReservedLegacySevenPhaseSplitV5 (D : Trial) (π : Measure (Level × Level)) (a : ℝ) : Prop :=
  ∀ᵐ z ∂π, ∀ tied : Bool,
    reservedLegacyComponentPhaseV5 D 6 tied z =
      reservedActualPhaseValue D a false tied z + reservedActualPhaseValue D a true tied z

def ReservedPairedSevenPhaseSplitV5 (D : Trial) (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) (a : ℝ) : Prop :=
  ∀ᵐ z ∂π, ∀ tied : Bool,
    reservedPairedComponentPhaseV5 selection 6 tied z =
      reservedPairedReplacementPhaseV5 selection a false tied z +
        reservedPairedReplacementPhaseV5 selection a true tied z

theorem reservedLegacySevenPhaseSplitV5_of_localSplit
    (split : ReservedClassSeven.LocalSplitStatement) {D : Trial} {K : Constants D.β}
    {tag : TrialClass} {i : ℕ} {π : Measure (Level × Level)} {a C G V : ℝ}
    (domain : ReservedExteriorDomainV2 D K tag i π C G) (ha : signedMesh D ≤ a)
    (cert : ReservedActualMeetCertificate D π i C V (min a 1)) :
    ReservedLegacySevenPhaseSplitV5 D π (min a 1) := by
  filter_upwards [split D K tag i π a C G V domain ha cert] with z h
  intro tied
  by_cases ho : z.2 < z.1
  · have hmarks : (if tied then z.2 else z.1) ∈ ({z.1,z.2} : Set Level) := by cases tied <;> simp
    have hpay := h ho (if tied then z.2 else z.1) hmarks
    simp only [reservedLegacyComponentPhaseV5, reservedActualPhaseValue, ite_eq_left ho,
      hpay, mul_add]
  · simp [reservedLegacyComponentPhaseV5, reservedActualPhaseValue, ho]

theorem reservedPairedSevenPhaseSplitV5_of_freshObservations {D : Trial}
    {selection : ProtectedReuseSelectionV2 D} {π : Measure (Level × Level)} {a : ℝ}
    (fresh : ∀ᵐ z ∂π, ∀ h : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1, ∀ tied : Bool,
      let A := selection z.1 z.2 h.1 h.2.1 h.2.2
      let B := if tied then A.tied.val else A.strict.val
      (∀ u v originalFirst part,
        ReservedClassSeven.FreshSlotSelected (B.summand u v) originalFirst →
          ReservedClassSeven.FreshSlotObservations (D := D) z.2 a
            (B.summand u v) originalFirst part) ∧
      ProtectedReuseChoiceV2.AppendIntegrable B (ReservedClassSeven.replacementPayoff D z.2 a B false) ∧
      ProtectedReuseChoiceV2.AppendIntegrable B (ReservedClassSeven.replacementPayoff D z.2 a B true)) :
    ReservedPairedSevenPhaseSplitV5 D selection π a := by
  filter_upwards [fresh] with z hz
  intro tied
  by_cases h : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1
  · obtain ⟨hm, hf, ht⟩ := hz h tied
    have hs := ReservedClassSeven.classSeven_split_of_freshObservations D z.2 a
      (if tied then (selection z.1 z.2 h.1 h.2.1 h.2.2).tied.val
        else (selection z.1 z.2 h.1 h.2.1 h.2.2).strict.val) (!tied) hm hf ht
    have weighted := congrArg (fun x => (if tied then 1 else -1) * responseWeight D z * x) hs
    rw [mul_add] at weighted
    cases tied <;>
      simpa only [reservedPairedComponentPhaseV5, reservedPairedReplacementPhaseV5,
        protectedReuseOnV2, dite_eq_left h, ite_true, Bool.false_eq_true, ite_false,
        Bool.not_false, Bool.not_true] using weighted
  · simp [reservedPairedComponentPhaseV5, reservedPairedReplacementPhaseV5, protectedReuseOnV2, h]

theorem reservedSignedPhaseAgreementV5_of_replay {D : Trial} {selection : ProtectedReuseSelectionV2 D}
    {X : IndexedTest} {i : ℕ} {C V a : ℝ}
    (replay : ReservedPairedActualMeetReplayV5 D selection X i C V a)
    (privateFork : ReservedPrivateForkPhaseAgreementV5 D selection (orderedTest X))
    (legacySplit : ReservedLegacySevenPhaseSplitV5 D (orderedTest X) a)
    (selectedSplit : ReservedPairedSevenPhaseSplitV5 D selection (orderedTest X) a) :
    ReservedSignedPhaseAgreementV5 D selection (orderedTest X) := by
  filter_upwards [privateFork, legacySplit, selectedSplit,
    replay.replacementPhases false, replay.replacementPhases true] with z h₄ hL hP hw hr
  intro c hc tied
  rcases hc with rfl | rfl
  · cases tied
    · exact h₄
    · exact reservedTiedClassFourPhases D selection z
  · rw [hP tied, hw tied, hr tied, ← hL tied]

def ReservedPrivateForkAppendAgreementV5 (D : Trial) (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) : Prop :=
  ∀ᵐ z ∂π, ∀ h : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1,
    ∃ old : Nonempty (protectedAppendsChoice D z.1 z.2),
      let A := (selection z.1 z.2 h.1 h.2.1 h.2.2).strict.val
      let B := (Classical.choice old).val
      A.integral (ProtectedReuseChoiceV2.componentPayoff D z.2 A true 3) =
        B.integral (ProtectedReuseChoiceV2.componentPayoff D z.2 B true 3)

theorem reservedPrivateForkPhaseAgreementV5_of_appendAgreement {D : Trial}
    {selection : ProtectedReuseSelectionV2 D} {π : Measure (Level × Level)}
    (support : ∀ᵐ z ∂π, IsPrescribed D z.1 ∧ IsPrescribed D z.2)
    (agreement : ReservedPrivateForkAppendAgreementV5 D selection π) :
    ReservedPrivateForkPhaseAgreementV5 D selection π := by
  filter_upwards [support, agreement] with z hPreserved hAgreement
  by_cases hz : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1
  · obtain ⟨old, he⟩ := hAgreement hz
    have hpay :
        componentClassValueWith D z.2 (selection z.1 z.2 hz.1 hz.2.1 hz.2.2).strict.val true 3 =
          componentClassValueWith D z.2 (Classical.choice old).val true 3 :=
      congrArg (fun x => sourcePrefactor D true * x) he
    simp only [reservedPairedComponentPhaseV5, reservedLegacyComponentPhaseV5, protectedReuseOnV2,
      dite_eq_left hz, ite_eq_left hz.2.1, Bool.false_eq_true, ite_false, componentClassValue,
      dite_eq_left old, decide_eq_true hz.2.1, hpay]
  · have hNotStrict : ¬ z.2 < z.1 :=
      fun hs => hz ⟨hPreserved.2.2.1, hs, hPreserved.1.2.2⟩
    simp [reservedPairedComponentPhaseV5, reservedLegacyComponentPhaseV5, protectedReuseOnV2,
      hNotStrict]

theorem pairedReservedWeightedIntegrableV5 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    {i : ℕ} {C G : ℝ} {X : IndexedTest} {selection : ProtectedReuseSelectionV2 D}
    (domain : ReservedExteriorDomainV2 D K tag i (orderedTest X) C G)
    (agreement : ReservedSignedPhaseAgreementV5 D selection (orderedTest X))
    {c : Fin 13} (hc : c = 3 ∨ c = 6) :
    Integrable (fun z => responseWeight D z * pairedSignedClassV2 selection c z) (orderedTest X) := by
  have hmem : c ∈ ({3,6} : Finset (Fin 13)) := by
    rcases hc with rfl | rfl <;> decide
  have hp := domain.2.2.2.2.2.2.1 c hmem
  have hi : Integrable (fun z => responseWeight D z * componentClassValue D z.2 z.2 c -
      responseWeight D z * componentClassValue D z.1 z.2 c) (orderedTest X) := hp.2.2.2.sub hp.2.2.1
  apply hi.congr
  filter_upwards [hp.2.1, agreement] with z hz ha
  rw [reservedPairedComponentPhases_add selection hc z, ha c hc false, ha c hc true]
  rcases hz.1.eq_or_lt with hEq | hLt
  · simp [reservedLegacyComponentPhaseV5, hEq]
  · simp [reservedLegacyComponentPhaseV5, hLt]
    ring

structure PairedReservedSavedInputV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (i : ℕ) (X : IndexedTest) (a C G V : ℝ) (selection : ProtectedReuseSelectionV2 D) : Prop where
  domain : ReservedExteriorDomainV2 D K tag i (orderedTest X) C G
  mesh : signedMesh D ≤ a
  certificate : ReservedActualMeetCertificate D (orderedTest X) i C V (min a 1)
  phases : ReservedSignedPhaseAgreementV5 D selection (orderedTest X)

theorem pairedReservedSavedInputV5_of_replay
    (legacySplit : ReservedClassSeven.LocalSplitStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ}
    {X : IndexedTest} {a C G V : ℝ} {selection : ProtectedReuseSelectionV2 D}
    (domain : ReservedExteriorDomainV2 D K tag i (orderedTest X) C G) (ha : signedMesh D ≤ a)
    (cover : ReservedPairedActualMeetReplayV5 D selection X i C V (min a 1))
    (privateFork : ReservedPrivateForkAppendAgreementV5 D selection (orderedTest X))
    (selectedSplit : ReservedPairedSevenPhaseSplitV5 D selection (orderedTest X) (min a 1)) :
    PairedReservedSavedInputV5 D K tag i X a C G V selection := by
  have support : ∀ᵐ z ∂orderedTest X, IsPrescribed D z.1 ∧ IsPrescribed D z.2 :=
    domain.2.2.2.2.2.1.mono (fun _ h => ⟨h.1, h.2.1⟩)
  exact ⟨domain, ha, cover.legacyCertificate, reservedSignedPhaseAgreementV5_of_replay cover
    (reservedPrivateForkPhaseAgreementV5_of_appendAgreement support privateFork)
    (reservedLegacySevenPhaseSplitV5_of_localSplit legacySplit domain ha cover.legacyCertificate)
    selectedSplit⟩

theorem pairedReservedBoundV5_of_legacyBound {D : Trial} {K : Constants D.β}
    {tag : TrialClass} {i : ℕ} {C G B : ℝ} {X : IndexedTest}
    {selection : ProtectedReuseSelectionV2 D}
    (domain : ReservedExteriorDomainV2 D K tag i (orderedTest X) C G)
    (agreement : ReservedSignedPhaseAgreementV5 D selection (orderedTest X))
    (bound : |signedClassIntegral D 3 (orderedTest X)| +
      |signedClassIntegral D 6 (orderedTest X)| ≤ B) :
    |pairedSignedClassIntegralV2 selection 3 (orderedTest X)| +
      |pairedSignedClassIntegralV2 selection 6 (orderedTest X)| ≤ B := by
  have h6 := domain.2.2.2.2.2.2.1 6 (by decide)
  have ordered : ∀ᵐ z ∂orderedTest X, z.2 ≤ z.1 := h6.2.1.mono fun _ h => h.1
  rwa [reservedClassIntegral_eq_paired_of_phaseAgreement ordered agreement (Or.inl rfl),
    reservedClassIntegral_eq_paired_of_phaseAgreement ordered agreement (Or.inr rfl)]

end SKUpper
