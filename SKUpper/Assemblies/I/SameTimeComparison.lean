module
public import SKUpper.Statements.I.SameTimeComparisonParts
public import SKUpper.Assemblies.I.OrdinaryAttainment

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

theorem sameTimeCenterNorm_of_deps : SameTimeCenterNormStatement := by
  intro D C b hC hRadius
  let : IsFiniteMeasure (freeRanks D.s) := by
    unfold freeRanks
    infer_instance
  have hq : Measurable (canonicalFreeRank D) :=
    measurable_subtype_coe.comp (QuantitativeFollowup.parisiFreeQuantile_measurable _ _)
  have hMeas : Measurable (fun w => (canonicalFreeRank D w - C w)^2) :=
    (hq.sub hC.1).pow_const _
  have hBound : ∀ᵐ w ∂freeRanks D.s, (canonicalFreeRank D w - C w)^2 ≤ b^2 := by
    filter_upwards [hRadius.2] with w hw
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hConst : Integrable (fun _ : ℝ => b^2) (freeRanks D.s) := integrable_const _
  have hInt : Integrable (fun w => (canonicalFreeRank D w - C w)^2) (freeRanks D.s) :=
    hConst.mono' hMeas.aestronglyMeasurable (hBound.mono fun w hw =>
      (Real.norm_of_nonneg (sq_nonneg (canonicalFreeRank D w - C w))).trans_le hw)
  have hmass : (freeRanks D.s).real univ = 1 - D.s := by
    change (volume.restrict (Ioo (0 : ℝ) (1 - D.s)) univ).toReal = 1 - D.s
    rw [Measure.restrict_apply_univ, ← Measure.real,
      Real.volume_real_Ioo_of_le (by linarith [D.floorRange.2] : 0 ≤ 1 - D.s), sub_zero]
  unfold rankDistanceSq
  calc
    _ ≤ ∫ _ : ℝ, b^2 ∂freeRanks D.s := integral_mono_ae hInt hConst hBound
    _ = (1 - D.s) * b^2 := by rw [integral_const, smul_eq_mul, hmass]
    _ ≤ b^2 := mul_le_of_le_one_left (sq_nonneg _) (by linarith [D.floorRange.1])

theorem sameTimeComparison_of_deps :
    PenalizedAttainmentContactStatement →
    SameTimeMismatchMeasureStatement →
    SameTimeComparisonStatement := by
  intro contact mismatch D μ C b hordinary hmin hradius
  have hcenter := hmin.2.1
  have hn := sameTimeCenterNorm_of_deps (atProfile D μ) C b hcenter hradius
  change rankDistanceSq D.s (canonicalFreeRank (atProfile D μ)) C ≤ b^2 at hn
  have hspeed : 0 < fieldSpeed D.β D.ρ := mul_pos (sq_pos_of_pos D.positiveBeta) hmin.1
  have hminimum := ordinary_fieldMinimum_eq (atProfile D μ) hordinary
  have hexcess : 0 ≤ trialObjectiveExcess D := sub_nonneg.mpr (fieldMinimum_le_trial D)
  have htest := hmin.2.2 μ
  change trialValue D + fieldSpeed D.β D.ρ / 4 * rankDistanceSq D.s (canonicalFreeRank D) C ≤
    fieldFunctional D.N D.β D.ρ D.s μ.val +
      fieldSpeed D.β D.ρ / 4 * rankDistanceSq D.s (canonicalFreeRank (atProfile D μ)) C at htest
  change fieldMinimum D.N D.β D.ρ D.s = fieldFunctional D.N D.β D.ρ D.s μ.val at hminimum
  rw [← hminimum] at htest
  have hbound : 4 / fieldSpeed D.β D.ρ * trialObjectiveExcess D +
      rankDistanceSq D.s (canonicalFreeRank D) C ≤ b^2 := by
    have ht := mul_le_mul_of_nonneg_left htest (div_nonneg (by norm_num : 0 ≤ (4 : ℝ)) hspeed.le)
    have hprod : 4 / fieldSpeed D.β D.ρ * (fieldSpeed D.β D.ρ / 4) = 1 := by
      field_simp
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hprod, one_mul, one_mul] at ht
    unfold trialObjectiveExcess
    rw [mul_sub]
    linarith only [ht, hn]
  have hcontact := contact.2 D C hmin
  have hdiff : ∀ᵐ w ∂freeRanks D.s, rankMismatch D w = canonicalFreeRank D w - C w := by
    filter_upwards [hcontact] with w hw
    unfold rankMismatch
    linarith only [hw]
  have hnn : 0 ≤ 4 / fieldSpeed D.β D.ρ * trialObjectiveExcess D :=
    mul_nonneg (div_nonneg (by norm_num) hspeed.le) hexcess
  exact ⟨hnn, hbound, hdiff,
    mismatch D C b hcenter hradius.1 hcontact (by linarith only [hbound, hnn])⟩

end SKUpper
