module
public import SKUpper.Assemblies.III.SingleForkRestoredBindingV4
import all SKUpper.Assemblies.III.SingleForkNearThermalV4
import all SKUpper.Assemblies.III.SingleForkRestoredBindingV4

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal

namespace SKUpper

def SingleForkTaggedThermalPointwiseV5Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (B : SingleForkRestoredBindingV4 D),
        ∀ᵐ q ∂(freeMeasure D).restrict physicalInterior,
          |B.source.bothOriginal q - B.source.taggedPrefix q| ≤ C * physicalThermalSquare D q

theorem singleForkTaggedThermalMeasurableV5
    (raw : SingleForkRawExteriorV4Statement) (factor : SingleForkTwiceTaggedPhysicalFactorStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (htag : tag ≠ .ordinary)
    (domain : SectionFive D K tag) (B : SingleForkRestoredBindingV4 D) :
    AEStronglyMeasurable (fun q => B.source.bothOriginal q - B.source.taggedPrefix q)
      ((freeMeasure D).restrict physicalInterior) :=
  (raw D K tag htag domain B.source).sub
    ((factor D K tag htag domain).2.congr B.prefixAgreement.symm)

theorem singleForkMixedThermalQuadraticPrice_of_boundV5
    (clock : VarianceMapTransportStatement) (thermal : BandThermalTraceStatement)
    (slope : PenalizedSlopeSupportSlopeStatement) (mixed : SingleForkMixedPriceV4Statement)
    (raw : SingleForkRawExteriorV4Statement) (factor : SingleForkTwiceTaggedPhysicalFactorStatement)
    (binding : SingleForkRestoredBindingV4Statement)
    (tagged : SingleForkTaggedThermalPointwiseV5Statement) : SingleForkMixedThermalQuadraticPriceStatement := by
  intro β hβ
  obtain ⟨A, k, hA, hk, N₀, hMixed⟩ := mixed β hβ
  obtain ⟨B, hB, N₁, hTagged⟩ := tagged β hβ
  obtain ⟨C, hC, hThermal⟩ := thermal.2 β (lt_trans zero_lt_one hβ)
  let e := max k C
  refine ⟨A + B * C, e, by positivity, hk.trans (le_max_left _ _), max N₀ N₁, ?_⟩
  intro D K tag hβD hN htag hD j J hJ hband
  obtain ⟨witness⟩ := binding D K tag htag hD
  let S := witness.source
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
  have hfMeas := singleForkTaggedThermalMeasurableV5 raw factor htag hD witness
  have hfBound := hTagged D K tag hβD ((le_max_right _ _).trans hN) htag hD witness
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
  have hOld : S.nearRemainder =ᵐ[η] singleForkNearPhysicalRemainder D :=
    ae_mono hη witness.ae_near
  refine ⟨hI.congr hOld, ?_⟩
  change (∫ q, |singleForkNearPhysicalRemainder D q| ∂η) ≤
    (A + B * C) * logSize D.N ^ e * (M * v)⁻¹
  rw [integral_congr_ae (hOld.symm.mono fun _ h => congrArg abs h), ← hExpr]
  calc
    _ ≤ ∫ q, |S.mixed q| + |f q| ∂η :=
      integral_mono (hmInt.add hfInt).abs (hmInt.abs.add hfInt.abs) fun _ => abs_add_le _ _
    _ = (∫ q, |S.mixed q| ∂η) + ∫ q, |f q| ∂η := integral_add hmInt.abs hfInt.abs
    _ ≤ A * logSize D.N ^ e / (M * v) + B * (C * logSize D.N ^ e / (M * v)) :=
      add_le_add (hmPrice.trans hlim) (hfPrice.trans hlim')
    _ = _ := by simp only [div_eq_mul_inv]; ring

end SKUpper
