module
public import SKUpper.Assemblies.III.PairedSignedPartition
public import SKUpper.Statements.III.ReservedPriceV2

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace SKUpper

def reservedLegacyComponentPhaseV5 (D : Trial) (c : Fin 13) (tied : Bool)
    (z : Level × Level) : ℝ :=
  if z.2 < z.1 then
    (if tied then 1 else -1) * responseWeight D z *
      componentClassValue D (if tied then z.2 else z.1) z.2 c
  else 0

def reservedPairedComponentPhaseV5 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (c : Fin 13) (tied : Bool) (z : Level × Level) : ℝ :=
  protectedReuseOnV2 selection (fun A => (if tied then 1 else -1) * responseWeight D z *
    (if tied then componentClassValueWith D z.2 A.tied.val false c
      else componentClassValueWith D z.2 A.strict.val true c)) z.1 z.2

theorem reservedPairedComponentPhases_add {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    {c : Fin 13} (hc : c = 3 ∨ c = 6) (z : Level × Level) :
    responseWeight D z * pairedSignedClassV2 selection c z =
      reservedPairedComponentPhaseV5 selection c false z +
        reservedPairedComponentPhaseV5 selection c true z := by
  have h11 : c ≠ 11 := by rcases hc with rfl | rfl <;> decide
  have h12 : c ≠ 12 := by rcases hc with rfl | rfl <;> decide
  by_cases h : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1
  · simp only [pairedSignedClassV2, reservedPairedComponentPhaseV5, protectedReuseOnV2,
      dite_eq_left h, ProtectedReuseChoiceV2.signedClass, h11, h12, ite_false,
      Bool.false_eq_true, ite_true, neg_mul, one_mul]
    ring
  · simp [pairedSignedClassV2, reservedPairedComponentPhaseV5, protectedReuseOnV2, h]

theorem reservedLegacyComponentPhases_add (D : Trial) {c : Fin 13}
    (hc : c = 3 ∨ c = 6) {z : Level × Level} (h : z.2 ≤ z.1) :
    responseWeight D z * signedClassIntegrand D c z =
      reservedLegacyComponentPhaseV5 D c false z + reservedLegacyComponentPhaseV5 D c true z := by
  have h11 : c ≠ 11 := by rcases hc with rfl | rfl <;> decide
  have h12 : c ≠ 12 := by rcases hc with rfl | rfl <;> decide
  rcases h.eq_or_lt with hEq | hLt
  · simp [signedClassIntegrand, reservedLegacyComponentPhaseV5, hEq]
  · simp [signedClassIntegrand, reservedLegacyComponentPhaseV5, hLt, hLt.ne', h11, h12]
    ring

def ReservedSignedPhaseAgreementV5 (D : Trial) (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) : Prop :=
  ∀ᵐ z ∂π, ∀ c : Fin 13, c = 3 ∨ c = 6 → ∀ tied : Bool,
    reservedPairedComponentPhaseV5 selection c tied z = reservedLegacyComponentPhaseV5 D c tied z

theorem reservedClassIntegral_eq_paired_of_phaseAgreement {D : Trial}
    {selection : ProtectedReuseSelectionV2 D} {π : Measure (Level × Level)}
    (horder : ∀ᵐ z ∂π, z.2 ≤ z.1) (agreement : ReservedSignedPhaseAgreementV5 D selection π)
    {c : Fin 13} (hc : c = 3 ∨ c = 6) :
    pairedSignedClassIntegralV2 selection c π = signedClassIntegral D c π := by
  apply integral_congr_ae
  filter_upwards [horder, agreement] with z hz ha
  rw [reservedPairedComponentPhases_add selection hc z,
    reservedLegacyComponentPhases_add D hc hz, ha c hc false, ha c hc true]

def PairedReservedPriceV5Statement : Prop :=
  (∀ (D : Trial) (selection : ProtectedReuseSelectionV2 D),
    pairedSignedClassIntegralV2 selection 3 0 = 0 ∧
    pairedSignedClassIntegralV2 selection 6 0 = 0 ∧ ∀ a : ℝ, orderedOverflow D 0 a = 0) ∧
  ∀ (β C G V P : ℝ), 1 < β → 0 < C → 0 < G → 0 < V → 0 < P →
  ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
      (X : IndexedTest) (a : ℝ) (selection : ProtectedReuseSelectionV2 D), D.β = β →
      let π := orderedTest X
      ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a →
      ReservedActualMeetCertificate D π i C V (min a 1) →
      ReservedSignedPhaseAgreementV5 D selection π →
      |pairedSignedClassIntegralV2 selection 3 π| + |pairedSignedClassIntegralV2 selection 6 π| ≤
        A * logSize D.N ^ k * reservedCone D i π a + A * signedPrecisionError D P

theorem pairedReservedPriceV5_of_v2 (legacy : ReservedPriceV2Statement) :
    PairedReservedPriceV5Statement := by
  refine ⟨?_, ?_⟩
  · intro D selection
    exact ⟨by simp [pairedSignedClassIntegralV2, weightedResponseIntegral],
      by simp [pairedSignedClassIntegralV2, weightedResponseIntegral], (legacy.1 D).2.2⟩
  · intro β C G V P hβ hC hG hV hP
    obtain ⟨A, k, hA, hk, price⟩ := legacy.2 β C G V P hβ hC hG hV hP
    refine ⟨A, k, hA, hk, ?_⟩
    intro D K tag i X a selection hD π domain ha certificate agreement
    have h6 := domain.2.2.2.2.2.2.1 6 (by decide)
    have ordered : ∀ᵐ z ∂π, z.2 ≤ z.1 := h6.2.1.mono fun _ h => h.1
    rw [reservedClassIntegral_eq_paired_of_phaseAgreement ordered agreement (Or.inl rfl),
      reservedClassIntegral_eq_paired_of_phaseAgreement ordered agreement (Or.inr rfl)]
    exact price D K tag i π a hD domain ha certificate

end SKUpper
