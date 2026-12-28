module
public import UPairReplacement
public import UShortLinearPin
public import UShortClipProjection
public import UShortRecover
public import ShortThermalTail

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c (intP c_mean mcq mfix)

def plantedOrderedCovariance (D : Trial) (w : Level → ℝ) (z : Level × Level) : ℝ :=
  w z.1*pairedCovariance (physicalLaw D) (rawPlanted D) (rawPlanted D) z.1 z.2

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency true in
theorem clippedCovarianceAt_eq_pairClip (D : Trial) (hρ : 0 < D.ρ)
    {H : ℝ} (hH : 0 ≤ H) (p q : Level) :
    clippedCovarianceAt D H p q = pairedCovariance (physicalLaw D) (centeredSelf D) (pairClipAt D H) p q := by
  have hMeas : Measurable (pairClipAt D H q) := mfix (pairClipAt_joint D hρ H) q
  have hB : Integrable (centeredSelf D p) (physicalLaw D) := intP D (mcq D p) 1 (actualCenteredSelf_abs_le D p)
  have hF : Measurable (fun z : Sample D => centeredSelf D p z*pairClipAt D H q z) := (mcq D p).mul hMeas
  have hA : Integrable (fun z => centeredSelf D p z*pairClipAt D H q z) (physicalLaw D) := by
    refine intP D hF H (fun z => ?_)
    rw [abs_mul]
    exact (mul_le_mul (actualCenteredSelf_abs_le D p z) (pairClipAt_abs_le D hH q z) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  unfold clippedCovarianceAt projectedClipAt pairedCovariance
  simp_rw [mul_sub]
  rw [integral_sub hA (hB.mul_const _),integral_mul_const,c_mean,zero_mul,sub_zero]

set_option maxHeartbeats 1050000 in
theorem ordered_clip_replacement (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H)
    {η : Measure Level} (hη : η ≤ freeMeasure D) (π : Measure (Level×Level)) [IsFiniteMeasure π]
    (hEarly : π.map Prod.snd ≤ η) (hLate : π.map Prod.fst ≤ (2:ℝ≥0∞) • η)
    {w : Level → ℝ} (hW : ∀ᵐ z ∂π, |w z.1| ≤ 2*D.ρ) :
    |∫ z, shortOrderedCovariance D H w z-plantedOrderedCovariance D w z ∂π| ≤
      D.ρ/16*integratedVariance D η + 1800*D.ρ*(∫ q, physicalThermalSquare D q ∂η) +
        900*D.ρ*(∫ q, clipTailAt D H q ∂η) := by
  let P := physicalLaw D
  let B := centeredSelf D
  let C := pairClipAt D H
  let Y := rawPlanted D
  let a := levelSquare P B
  let b := levelSquare P (fun q z => C q z-B q z)
  let d := levelSquare P (fun q z => Y q z-B q z)
  let K := max 4 H
  have hC : ∀ q z, |C q z| ≤ K := fun q z => (pairClipAt_abs_le D hH q z).trans (le_max_right _ _)
  have hB : ∀ q z, |B q z| ≤ K := fun q z => (actualCenteredSelf_abs_le D q z).trans ((by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _))
  have hY : ∀ q z, |Y q z| ≤ K := fun q z => (rawPlanted_bound D q z).trans (le_max_left _ _)
  let _ : IsProbabilityMeasure P := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D) hη
  have h := paired_covariance_replacement P η π hEarly hLate (by positivity : 0 ≤ 2*D.ρ)
    ((by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)) hW B C Y
    (actualCenteredSelf_joint D) (pairClipAt_joint D hρ H) (rawPlanted_joint D) hB hC hY
  dsimp only at h
  have hEq (z : Level×Level) : shortOrderedCovariance D H w z-plantedOrderedCovariance D w z =
      w z.1*(pairedCovariance P B C z.1 z.2-pairedCovariance P Y Y z.1 z.2) := by
    unfold shortOrderedCovariance plantedOrderedCovariance
    rw [clippedCovarianceAt_eq_pairClip D hρ hH]
    change w z.1*pairedCovariance P B C z.1 z.2-w z.1*pairedCovariance P Y Y z.1 z.2 = _
    ring
  simp_rw [hEq]
  refine h.trans ?_
  change (7*(2*D.ρ)/224)*(∫ q, a q ∂η)+225*(2*D.ρ)*((∫ q,b q ∂η)+(∫ q,d q ∂η)) ≤ _
  let T := physicalThermalSquare D
  let U := clipTailAt D H
  have htI : Integrable T η := (physicalTraceDecompositionV3 D hρ).thermalIntegrable.mono_measure hη
  have huI : Integrable U η := clipTailAt_integrable D H η
  have hBprice : (∫ q, b q ∂η) ≤ 2*(∫ q,T q ∂η)+2*(∫ q,U q ∂η) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add (htI.const_mul 2) (huI.const_mul 2)]
    exact integral_mono_of_nonneg (.of_forall (levelSquare_nonneg P _)) ((htI.const_mul 2).add (huI.const_mul 2))
      (.of_forall (clip_projection_square D hρ hH))
  have hDprice : (∫ q, d q ∂η) ≤ 2*(∫ q,T q ∂η) := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (.of_forall (levelSquare_nonneg P _)) (htI.const_mul 2)
    refine .of_forall fun q => ?_
    have hq : d q = 4*longitudinal D q := by
      unfold d levelSquare Y B P
      simp_rw [rawPlanted_minus_prefix,mul_pow,show (2:ℝ)^2=4 by norm_num,integral_const_mul]
      rfl
    change d q ≤ 2*T q
    rw [hq]
    change 4*longitudinal D q ≤ 2*physicalThermalSquare D q
    rw [(native.thermal.1 D hN hρ).2]
    have h := (Thermal.traceChain D hN hρ q).2.1
    linarith only [h]
  have hF : 225*(2*D.ρ)*((∫ q,b q ∂η)+(∫ q,d q ∂η)) ≤
      1800*D.ρ*(∫ q,T q ∂η)+900*D.ρ*(∫ q,U q ∂η) := by
    have hb := mul_le_mul_of_nonneg_left (add_le_add hBprice hDprice) (by positivity : 0 ≤ 225*(2*D.ρ))
    linarith only [hb]
  change _ ≤ D.ρ/16*(∫ q,a q ∂η)+1800*D.ρ*(∫ q,T q ∂η)+900*D.ρ*(∫ q,U q ∂η)
  linarith only [hF]

end
end SKSharp.UpperFlank
