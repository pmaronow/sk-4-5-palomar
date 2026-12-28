module
public import SKUpper.Assemblies.III.SingleForkMixedPriceV4
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Statements.I.PenalizedSlope
public import SKUpper.Statements.II.VarianceMapTransport
import QuantitativeFollowup.CavityTransferredThermalBudget

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal
namespace SKUpper

private theorem momentTrial_of_slope (slope : PenalizedSlopeSupportSlopeStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (htag : tag ≠ .ordinary)
    (hD : SectionFive D K tag) : MomentTrial D := by
  rcases hD with ⟨hβ, hN, hD⟩
  cases tag with
  | ordinary => exact (htag rfl).elim
  | hard =>
    obtain ⟨μ, _, _, hp⟩ := hD.2.2
    exact ⟨hN, hβ, hp.1, (slope D (hardCenter (atProfile D μ)) hp).2⟩
  | middle =>
    obtain ⟨_, μ, _, hp⟩ := hD.2.2
    exact ⟨hN, hβ, hp.1, (slope D (middleCenter (atProfile D μ)) hp).2⟩

private def traceIntegrand (D : Trial) (q : Level) : ℝ :=
  longitudinal D q + physicalThermalSquare D q

private theorem traceIntegrand_nonneg (D : Trial) (q : Level) : 0 ≤ traceIntegrand D q :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

private theorem traceIntegrand_integrable (D : Trial) (hρ : 0 < D.ρ) :
    Integrable (traceIntegrand D) (freeMeasure D) := by
  have ht : oldTime D < 1 := sub_lt_self _ hρ
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let μ := D.profile.val
  let τ := oldTime D
  let a := foundationThermalTrace (n := D.N) μ D.β τ D.s ht.le
  let j := foundationMeanCovariance (n := D.N) μ D.β τ D.s ht.le
  have hj (q : Level) : longitudinal D q = j q := by
    let m := vectorSpinPast D.N (q : ℝ).toNNReal
    let X := spinScore D q
    have h := condExp_vectorMeasureOverlapScore (n := D.N) μ D.β τ D.s D.positiveBeta.ne' ht q
    change (physicalLaw D)[X | m] =ᵐ[physicalLaw D] fun z => selfOverlap D q z / 2 at h
    calc
      longitudinal D q = ∫ z, (X z - (physicalLaw D)[X | m] z) ^ 2 ∂physicalLaw D := by
        apply integral_congr_ae
        filter_upwards [h] with z hz
        change (X z - selfOverlap D q z / 2)^2 = _
        rw [hz]
      _ = ∫ z, condVar m X (physicalLaw D) z ∂physicalLaw D := by
        rw [condVar, integral_condExp (vectorSpinPast_le D.N _)]
        rfl
      _ = j q := integral_congr_ae
        (condVar_vectorMeasureOverlapScore (n := D.N) μ D.β τ D.s D.positiveBeta.ne' ht q)
  have ha (q : Level) : physicalThermalSquare D q = a q + 2 * j q :=
    vectorConditionalReplica_centered_square_thermal D.positiveSize μ D.β τ D.s
      D.positiveBeta.ne' ht q
  obtain ⟨hA, hJ⟩ := integrable_foundationThermalTrace_and_meanCovariance (n := D.N)
    μ D.β τ D.s D.positiveBeta.ne' ht (freeMeasure D)
  apply (hJ.add (hA.add (hJ.const_mul 2))).congr
  exact .of_forall fun q => by
    change j q + (a q + 2 * j q) = traceIntegrand D q
    rw [traceIntegrand, hj, ha]

def SingleForkTaggedThermalTraceV4Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (S : SingleForkRealizedSourceV4 D),
        let η := (freeMeasure D).restrict physicalInterior
        let f := fun q => S.bothOriginal q - S.taggedPrefix q
        AEStronglyMeasurable f η ∧
          ∀ᵐ q ∂η, |f q| ≤ C * physicalThermalSquare D q

def SingleForkNearThermalPriceV4Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (S : SingleForkRealizedSourceV4 D) (j : ℕ) (J : Set Level),
        MeasurableSet J → J ⊆ cdfBand D j ∩ physicalInterior →
        let η := (freeMeasure D).restrict J
        Integrable S.nearRemainder η ∧
        (∫ q, |S.nearRemainder q| ∂η) ≤
          C * logSize D.N ^ k * (clockMass D.N D.β D.ρ * bandValue D.s j)⁻¹

theorem singleForkNearThermalPriceV4_of_parts
    (clock : VarianceMapTransportStatement) (thermal : BandThermalTraceStatement)
    (slope : PenalizedSlopeSupportSlopeStatement) (mixed : SingleForkMixedPriceV4Statement)
    (tagged : SingleForkTaggedThermalTraceV4Statement) : SingleForkNearThermalPriceV4Statement := by
  intro β hβ
  obtain ⟨A, k, hA, hk, N₀, hMixed⟩ := mixed β hβ
  obtain ⟨B, hB, N₁, hTagged⟩ := tagged β hβ
  obtain ⟨C, hC, hThermal⟩ := thermal.2 β (lt_trans zero_lt_one hβ)
  let e := max k C
  refine ⟨A + B * C, e, by positivity, hk.trans (le_max_left _ _), max N₀ N₁, ?_⟩
  intro D K tag hβD hN htag hD S j J hJ hband
  let η := (freeMeasure D).restrict J
  let v := bandValue D.s j
  let M := clockMass D.N D.β D.ρ
  let f := fun q => S.bothOriginal q - S.taggedPrefix q
  have hlog : 1 ≤ logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N] : (1 : ℝ) ≤ 2 + D.N)]
  have hρ : 0 < D.ρ := by
    have h := clock D K tag hD
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact h.1.1.1
    | middle => exact h.1.1.1
  have hM : 0 < M := by
    unfold M clockMass fieldSpeed
    have hN' : (0 : ℝ) < D.N := Nat.cast_pos.mpr D.positiveSize
    have hβ' := D.positiveBeta
    positivity
  have hv : 0 < v := mul_pos (by positivity) D.floorRange.1
  by_cases hEmpty : J = ∅
  · subst J
    simp only [Measure.restrict_empty, integrable_zero_measure, integral_zero_measure, true_and]
    positivity
  have hV : v ≤ 1 := by
    obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
    exact (hband hq).1.1
  have hUpper : J ⊆ {q : Level | v ≤ cdf D q} := fun q hq => (hband hq).1.2.1
  obtain ⟨hfMeas, hfBound⟩ := hTagged D K tag hβD ((le_max_right _ _).trans hN) htag hD S
  have hη : η ≤ (freeMeasure D).restrict physicalInterior :=
    Measure.restrict_mono (fun q hq => (hband hq).2) le_rfl
  have hθ : Integrable (traceIntegrand D) (freeMeasure D) := traceIntegrand_integrable D hρ
  have hfEnv : ∀ᵐ q ∂η, |f q| ≤ B * traceIntegrand D q := by
    filter_upwards [ae_mono hη hfBound] with q h
    exact h.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) hB.le)
  have hfInt : Integrable f η :=
    ((hθ.mono_measure Measure.restrict_le_self).const_mul B).mono' (hfMeas.mono_measure hη)
      (hfEnv.mono fun _ h => by simpa only [Real.norm_eq_abs] using h)
  obtain ⟨hmInt, hmPrice⟩ := hMixed D K tag hβD ((le_max_left _ _).trans hN) htag hD S j J hJ hband
  have hfPrice : (∫ q, |f q| ∂η) ≤ B * (C * logSize D.N ^ C / (M * v)) := by
    calc
      _ ≤ ∫ q, B * traceIntegrand D q ∂η :=
        integral_mono_ae hfInt.abs ((hθ.mono_measure Measure.restrict_le_self).const_mul B) hfEnv
      _ = B * ∫ q, traceIntegrand D q ∂η := integral_const_mul _ _
      _ ≤ B * ∫ q in {q : Level | v ≤ cdf D q}, traceIntegrand D q ∂freeMeasure D := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        exact integral_mono_measure (Measure.restrict_mono hUpper le_rfl)
          (.of_forall (traceIntegrand_nonneg D)) (hθ.mono_measure Measure.restrict_le_self)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((hThermal D hβD.symm (momentTrial_of_slope slope D K tag htag hD)).2 v hv) hB.le
  have hExpr : (fun q => S.mixed q + f q) = S.nearRemainder :=
    funext fun q => (S.nearRemainder_eq q).symm
  have hI : Integrable S.nearRemainder η := hExpr ▸ hmInt.add hfInt
  have hlim : A * logSize D.N ^ k / M ≤ A * logSize D.N ^ e / (M * v) := by
    calc
      _ ≤ A * logSize D.N ^ e / M := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog (le_max_left k C)) hA.le) hM.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos hM hv)
        (mul_le_of_le_one_right hM.le hV)
  have hlim' : B * (C * logSize D.N ^ C / (M * v)) ≤ B * (C * logSize D.N ^ e / (M * v)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)) hC.le) (mul_nonneg hM.le hv.le)) hB.le
  refine ⟨hI, ?_⟩
  change (∫ q, |S.nearRemainder q| ∂η) ≤ (A + B * C) * logSize D.N ^ e * (M * v)⁻¹
  rw [← hExpr]
  calc
    _ ≤ ∫ q, |S.mixed q| + |f q| ∂η :=
      integral_mono (hmInt.add hfInt).abs (hmInt.abs.add hfInt.abs) fun _ => abs_add_le _ _
    _ = (∫ q, |S.mixed q| ∂η) + ∫ q, |f q| ∂η := integral_add hmInt.abs hfInt.abs
    _ ≤ A * logSize D.N ^ e / (M * v) + B * (C * logSize D.N ^ e / (M * v)) :=
      add_le_add (hmPrice.trans hlim) (hfPrice.trans hlim')
    _ = _ := by simp only [div_eq_mul_inv]; ring

end SKUpper
