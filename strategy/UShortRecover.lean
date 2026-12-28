module
public import UShortClip
public import UPhysicalRoot
public import URecoveryLedger

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c

def shortOrderedCovariance (D : Trial) (H : ℝ) (w : Level → ℝ) (z : Level × Level) : ℝ :=
  w z.1*clippedCovarianceAt D H z.1 z.2

def shortCovarianceDifference (D : Trial) (H : ℝ) (w : Level → ℝ) (z : Level × Level) : ℝ :=
  w z.2*clippedCovarianceAt D H z.2 z.2-shortOrderedCovariance D H w z

theorem clippedCovarianceAt_abs_le (D : Trial) {H : ℝ} (hH : 0 ≤ H) (p q : Level) :
    |clippedCovarianceAt D H p q| ≤ 2*H := by
  apply absint_le
  intro z
  rw [abs_mul]
  exact (mul_le_mul (actualCenteredSelf_abs_le D p z) (projectedClipAt_abs_le D hH q z)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

set_option maxHeartbeats 900000 in
theorem varianceIntegrand_le_clip_tail (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level) :
    varianceIntegrand D q ≤ H^2+clipTailAt D H q := by
  have hI : Integrable (fun z => centeredSelf D q z^2) (physicalLaw D) :=
    intP D ((mcq D q).pow_const 2) 1 (fun z => by
      rw [← sq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (abs_nonneg _) (actualCenteredSelf_abs_le D q z))
  let f (z : Sample D) := if H/2 < |centeredSelf D q z| then centeredSelf D q z^2 else 0
  have hf : Measurable f := Measurable.ite (measurableSet_lt measurable_const (mcq D q).abs)
    ((mcq D q).pow_const 2) measurable_const
  have hIf : Integrable f (physicalLaw D) := intP D hf 1 (fun z => by
    unfold f
    split_ifs
    · rw [← sq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (abs_nonneg _) (actualCenteredSelf_abs_le D q z)
    · simp)
  have hProb := P_prob D
  change (∫ z, centeredSelf D q z^2 ∂physicalLaw D) ≤ H^2+∫ z, f z ∂physicalLaw D
  rw [← show (∫ _z, H^2 ∂physicalLaw D) = H^2 by simp,
    ← integral_add (integrable_const _) hIf]
  apply integral_mono hI ((integrable_const _).add hIf)
  intro z
  change centeredSelf D q z^2 ≤ H^2+f z
  by_cases h : H/2 < |centeredSelf D q z|
  · simp only [f,ite_eq_left h]
    exact le_add_of_nonneg_left (sq_nonneg H)
  · have he : |centeredSelf D q z| ≤ H := (le_of_not_gt h).trans (by linarith only [hH])
    unfold f
    rw [ite_eq_right h,add_zero,← sq_abs (centeredSelf D q z)]
    exact pow_le_pow_left₀ (abs_nonneg _) he _

private theorem varianceI (D : Trial) (η : Measure Level) [IsFiniteMeasure η] :
    Integrable (varianceIntegrand D) η :=
  intQ (mV D) 1 (V_abs D)

set_option maxHeartbeats 950000 in
theorem survivor_variance_recovery (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H)
    {η : Measure Level} (hη : η ≤ freeMeasure D) (π : Measure (Level × Level)) [IsFiniteMeasure π]
    (hEarlier : π.map Prod.snd ≤ η) {w : Level → ℝ} (hw : Measurable w)
    (hWeight : ∀ᵐ z ∂π, D.ρ/2 ≤ w z.2 ∧ w z.2 ≤ 2*D.ρ ∧ |w z.1| ≤ 2*D.ρ) :
    let omitted := η-π.map Prod.snd
    D.ρ/2*integratedVariance D η ≤
      (∫ z, shortCovarianceDifference D H w z ∂π) +
      |∫ z, shortOrderedCovariance D H w z ∂π| +
      4*D.ρ*(∫ q, physicalThermalSquare D q ∂η) +
      5*D.ρ*(∫ q, clipTailAt D H q ∂η) + D.ρ/2*H^2*omitted.real univ := by
  have hFree : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  have hηfin : IsFiniteMeasure η := isFiniteMeasure_of_le _ hη
  let V := varianceIntegrand D
  let T := physicalThermalSquare D
  let U := clipTailAt D H
  let cov := clippedCovarianceAt D H
  have hV (q : Level) : 0 ≤ V q := integral_nonneg fun _ => sq_nonneg _
  have hT (q : Level) : 0 ≤ T q := integral_nonneg fun _ => sq_nonneg _
  have hU (q : Level) : 0 ≤ U q := clipTailAt_nonneg D H q
  have hVI : Integrable V η := varianceI D η
  have hTI : Integrable T η := (physicalTraceDecompositionV3 D hρ).thermalIntegrable.mono_measure hη
  have hUI : Integrable U η := clipTailAt_integrable D H η
  have hCo : Measurable (fun z : Level × Level => cov z.1 z.2) := clippedCovarianceAt_measurable D hρ H
  exact survivor_variance_ledger (H:=H) hρ η π hEarlier hw hWeight V T U cov hV hT hU hVI hTI hUI hCo
    (clippedCovarianceAt_abs_le D hH) (variance_le_diagonal_clip D hρ hH) (varianceIntegrand_le_clip_tail D hH)

end
end SKSharp.UpperFlank
