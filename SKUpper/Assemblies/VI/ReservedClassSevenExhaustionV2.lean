module
public import SKUpper.Assemblies.VI.ReservedClassSevenRankSplitV2

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace SKUpper

def ReservedClassSevenFreshMarginalV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
    (π : Measure (Level × Level)) (a C G V : ℝ),
    ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a →
    ReservedProjectionCertificateV2 D π i C V (min a 1) →
    ReservedClassSevenAtChosenCopiesV2 D π fun q A => ReservedClassSevenFreshOnV2 q (min a 1) A

def reservedClassSevenReplacementIntegrandV2 (D : Trial) (a : ℝ) (rawError : Bool)
    (z : Level × Level) : ℝ :=
  responseWeight D z *
    (withProtectedAppends D z.2 z.2 (fun A => reservedReplacementWith D z.2 a A rawError) -
      withProtectedAppends D z.1 z.2 (fun A => reservedReplacementWith D z.2 a A rawError))

theorem reservedClassSevenReplacementIntegrableV2 {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C V a : ℝ} (h : ReservedProjectionCertificateV2 D π i C V a) (rawError : Bool) :
    Integrable (reservedClassSevenReplacementIntegrandV2 D a rawError) π := by
  classical
  obtain ⟨C₀, _, _, cover, phases, _, _⟩ := h
  let h := phases rawError 1
  let _ : IsFiniteMeasure π := h.finite
  let _ : IsFiniteMeasure (freeRanks D.s) := by
    constructor
    rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  let pieces := cover.nativePieces rawError 1
  let sections := fun (j : Fin (cover.count rawError 1)) z =>
    ∫ w, reservedPairedPieceIntegrandV3 (pieces j) (z,w)
      ∂Measure.pi (fun _ : Fin (pieces j).key.rankCount => freeRanks D.s)
  have he : (fun z => ∑ j, sections j z) =ᵐ[π] reservedClassSevenReplacementIntegrandV2 D a rawError := by
    filter_upwards [h.phaseAgreement, h.phase] with z hAgree hPhase
    have hs : reservedReplacementPhaseV2 D a rawError true z +
        reservedReplacementPhaseV2 D a rawError false z = ∑ j, sections j z := by
      rw [hAgree, hPhase true, hPhase false, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      cases (cover.nativePieces rawError 1 j).key.tied <;> simp [sections, pieces]
    rw [← hs]
    simp only [reservedClassSevenReplacementIntegrandV2, reservedReplacementPhaseV2,
      Bool.false_eq_true, ite_true, ite_false, one_mul, neg_one_mul]
    ring
  exact (integrable_finsetSum _ (fun j _ => (h.integrable j).integral_prod_left)).congr he

theorem reservedClassSevenSignedExhaustionV2_of_deps
    (marginal : ReservedClassSevenFreshMarginalV2Statement)
    (ranks : ReservedClassSevenRankIntegrabilityV2Statement) :
    ReservedClassSevenSignedExhaustionV2Statement := by
  intro D K tag i π a C G V domain ha certificate
  let b := min a 1
  let R := reservedClassSevenReplacementIntegrandV2 D b
  have hInner := marginal D K tag i π a C G V domain ha certificate
  have hRanks := ranks D K tag i π a C G V domain ha certificate
  have hPoint : (fun z => responseWeight D z * signedClassIntegrand D 6 z) =ᵐ[π]
      fun z => R false z + R true z := by
    filter_upwards [hInner, hRanks] with z hz hRank
    have value (tied : Bool) : componentClassValue D (if tied then z.2 else z.1) z.2 6 =
        withProtectedAppends D (if tied then z.2 else z.1) z.2 (fun A => reservedReplacementWith D z.2 b A false) +
        withProtectedAppends D (if tied then z.2 else z.1) z.2 (fun A => reservedReplacementWith D z.2 b A true) := by
      unfold componentClassValue withProtectedAppends
      by_cases hc : Nonempty (protectedAppendsChoice D (if tied then z.2 else z.1) z.2)
      · simp only [dite_eq_left hc]
        exact reservedClassSevenValueSplitV2 D z.2 b (Classical.choice hc).val _
          (hz tied hc) (hRank tied hc)
      · simp only [dite_eq_right hc, add_zero]
    by_cases heq : z.1 = z.2
    · simp [R, reservedClassSevenReplacementIntegrandV2, signedClassIntegrand, heq]
    · have ht := value true
      have hs := value false
      simp only [Bool.false_eq_true, ite_true, ite_false] at ht hs
      have h11 : (6 : Fin 13) ≠ 11 := by decide
      have h12 : (6 : Fin 13) ≠ 12 := by decide
      simp only [R, reservedClassSevenReplacementIntegrandV2, signedClassIntegrand,
        heq, h11, h12, ite_false, ht, hs]
      ring
  unfold signedClassIntegral weightedResponseIntegral
  rw [integral_congr_ae hPoint]
  have hF : Integrable (R false) π := reservedClassSevenReplacementIntegrableV2 certificate false
  have hT : Integrable (R true) π := reservedClassSevenReplacementIntegrableV2 certificate true
  rw [integral_add hF hT]
  rfl

end SKUpper
