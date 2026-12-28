module
public import SKUpper.Assemblies.III.PairedReservedReplayV5

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace SKUpper

def ReservedReplacementTotalsAgreementV5 (D : Trial) (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) (a : ℝ) : Prop :=
  ∀ raw : Bool, ∀ᵐ z ∂π,
    reservedPairedReplacementPhaseV5 selection a raw false z +
      reservedPairedReplacementPhaseV5 selection a raw true z =
    reservedActualPhaseValue D a raw false z + reservedActualPhaseValue D a raw true z

def ReservedSignedNetAgreementV5 (D : Trial) (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) : Prop :=
  ∀ c : Fin 13, c = 3 ∨ c = 6 →
    (fun z => responseWeight D z * pairedSignedClassV2 selection c z) =ᵐ[π]
      (fun z => responseWeight D z * signedClassIntegrand D c z)

private theorem legacyTiedPrivate_zero (D : Trial) (q : Level) :
    componentClassValue D q q 3 = 0 := by
  classical
  have hz (O Q : TestedOrigin) (a b : OverlapPart) (P : ProtectedPart) :
      componentClass false O Q a b P ≠ some (3 : Fin 13) := by
    cases O <;> cases Q <;> cases a <;> cases b <;> cases P <;> simp [componentClass]
  unfold componentClassValue
  split
  · simp [componentClassValueWith, hz, ConnectedAppends.integral, withinMoveIntegral,
      rankedSourceEvaluation]
  · rfl

private theorem tiedPrivatePhase_eq {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (z : Level × Level) :
    reservedPairedComponentPhaseV5 selection 3 true z =
      reservedLegacyComponentPhaseV5 D 3 true z := by
  by_cases h : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1 <;>
    simp [reservedPairedComponentPhaseV5, reservedLegacyComponentPhaseV5, protectedReuseOnV2,
      h, ProtectedReuseChoiceV2.tiedClassThree_zero, legacyTiedPrivate_zero]

theorem reservedSignedNetAgreementV5_of_replacementTotals {D : Trial}
    {selection : ProtectedReuseSelectionV2 D} {π : Measure (Level × Level)} {a : ℝ}
    (ordered : ∀ᵐ z ∂π, z.2 ≤ z.1)
    (privateFork : ReservedPrivateForkPhaseAgreementV5 D selection π)
    (legacySplit : ReservedLegacySevenPhaseSplitV5 D π a)
    (selectedSplit : ReservedPairedSevenPhaseSplitV5 D selection π a)
    (replacements : ReservedReplacementTotalsAgreementV5 D selection π a) :
    ReservedSignedNetAgreementV5 D selection π := by
  intro c hc
  rcases hc with rfl | rfl
  · filter_upwards [ordered, privateFork] with z ho hp
    rw [reservedPairedComponentPhases_add selection (Or.inl rfl) z,
      reservedLegacyComponentPhases_add D (Or.inl rfl) ho, hp, tiedPrivatePhase_eq selection z]
  · filter_upwards [ordered, legacySplit, selectedSplit, replacements false, replacements true]
      with z ho hl hs hw hr
    rw [reservedPairedComponentPhases_add selection (Or.inr rfl) z,
      reservedLegacyComponentPhases_add D (Or.inr rfl) ho, hl false, hl true, hs false, hs true]
    linarith only [hw, hr]

theorem reservedSignedNetAgreementV5_of_phases {D : Trial}
    {selection : ProtectedReuseSelectionV2 D} {π : Measure (Level × Level)}
    (ordered : ∀ᵐ z ∂π, z.2 ≤ z.1) (agreement : ReservedSignedPhaseAgreementV5 D selection π) :
    ReservedSignedNetAgreementV5 D selection π := by
  intro c hc
  filter_upwards [ordered, agreement] with z ho ha
  rw [reservedPairedComponentPhases_add selection hc z,
    reservedLegacyComponentPhases_add D hc ho, ha c hc false, ha c hc true]

theorem pairedReservedBoundV5_of_signedNet {D : Trial} {X : IndexedTest} {B : ℝ}
    {selection : ProtectedReuseSelectionV2 D}
    (agreement : ReservedSignedNetAgreementV5 D selection (orderedTest X))
    (bound : |signedClassIntegral D 3 (orderedTest X)| +
      |signedClassIntegral D 6 (orderedTest X)| ≤ B) :
    |pairedSignedClassIntegralV2 selection 3 (orderedTest X)| +
      |pairedSignedClassIntegralV2 selection 6 (orderedTest X)| ≤ B := by
  have heq (c : Fin 13) (hc : c = 3 ∨ c = 6) :
      pairedSignedClassIntegralV2 selection c (orderedTest X) = signedClassIntegral D c (orderedTest X) :=
    integral_congr_ae (agreement c hc)
  rwa [heq 3 (Or.inl rfl), heq 6 (Or.inr rfl)]

theorem pairedReservedWeightedIntegrableV5_of_signedNet {D : Trial} {K : Constants D.β}
    {tag : TrialClass} {i : ℕ} {C G : ℝ} {X : IndexedTest} {selection : ProtectedReuseSelectionV2 D}
    (domain : ReservedExteriorDomainV2 D K tag i (orderedTest X) C G)
    (agreement : ReservedSignedNetAgreementV5 D selection (orderedTest X))
    {c : Fin 13} (hc : c = 3 ∨ c = 6) :
    Integrable (fun z => responseWeight D z * pairedSignedClassV2 selection c z) (orderedTest X) := by
  have hmem : c ∈ ({3,6} : Finset (Fin 13)) := by
    rcases hc with rfl | rfl <;> decide
  have hp := domain.2.2.2.2.2.2.1 c hmem
  have hi : Integrable (fun z => responseWeight D z * componentClassValue D z.2 z.2 c -
      responseWeight D z * componentClassValue D z.1 z.2 c) (orderedTest X) := hp.2.2.2.sub hp.2.2.1
  apply hi.congr
  filter_upwards [hp.2.1, agreement c hc] with z hz ha
  rw [ha, reservedLegacyComponentPhases_add D hc hz.1]
  rcases hz.1.eq_or_lt with hEq | hLt
  · simp [reservedLegacyComponentPhaseV5, hEq]
  · simp [reservedLegacyComponentPhaseV5, hLt]
    ring

end SKUpper
