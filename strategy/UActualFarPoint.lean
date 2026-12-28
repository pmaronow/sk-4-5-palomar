module
public import UActualRoughStationarity
public import UActualBothFresh
public import UActualMixedCauchy
public import UActualOdd
public import UActualRawExterior
public import UActualFarGeometry
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory Filter SKUpper SKUpper.Route
open scoped ENNReal Classical

namespace SKSharp
noncomputable section

open ActualRestoration (actualQuadraticCubeConstant)
open private far_shell_cdf_le measurable_far_shell from SKUpper.Assemblies.III.SingleForkRawParityV4

private theorem fieldClockRatio_le_two {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) : fieldSpeed D.β D.ρ / scalarSpeed D ≤ 2 * D.ρ := by
  have hD : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hN' : (2:ℝ) ≤ D.N := by exact_mod_cast hN
  have hSpeedLower : D.β^2/2 ≤ scalarSpeed D := by
    have hImp : (1/2:ℝ) ≤ ((D.N:ℝ)-1)/D.N := (le_div_iff₀ hD).2 (by linarith only [hN'])
    have hi := mul_le_mul_of_nonneg_left hImp
      (mul_nonneg (sq_nonneg D.β) (sub_nonneg.mpr D.timeRange.2))
    have hi' : D.β^2 * (1-D.ρ) * (1/2) ≤ incidentVariance D := by
      simpa only [incidentVariance,oldTime,mul_div_assoc] using hi
    unfold scalarSpeed fieldSpeed
    nlinarith only [hi',mul_nonneg (sq_nonneg D.β) D.timeRange.1]
  apply (div_le_iff₀ clock.2.2.1).2
  calc
    _ = (2*D.ρ)*(D.β^2/2) := by unfold fieldSpeed; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSpeedLower (by positivity [D.timeRange.1])

theorem actualScalarDisplacement_pointwise {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (htop : freeMeasure D {1} = 0) {p : Level} (hp : prescribedOriginal D p) :
    |scalarDisplacement D (varianceMap D p)| ≤ |quadraticCorner D .oneOriginal p p| +
      (actualQuadraticCubeConstant D.β+2*actualRawCubeConstant D.β) *
        (2*pairCubePrice D p+6*∫ q, pairCubePrice D q ∂freeMeasure D) +
      80000*D.β^4/(D.N:ℝ) + (2*D.ρ)*|expectedSelfOverlap D p-(p:ℝ)| := by
  have hh := actualScalarRoughResponse hN clock mass htop hp
  let a := expectedSelfOverlap D p-(p:ℝ)
  let b := expectedSelfOverlap D p-imageGamma D (varianceMap D p)
  let c := fieldSpeed D.β D.ρ / scalarSpeed D
  have hSpeed := clock.2.2.1
  have hField : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  have hSum : c+incidentVariance D/scalarSpeed D=1 := by
    unfold c
    rw [← add_div]
    exact div_self hSpeed.ne'
  have hMap := (clock.2.2.2.2.2.2.2.2.2.2.1 p hp.2).2.2
  have hEq : scalarDisplacement D (varianceMap D p) = c*a-b := by
    have hMul := congrArg (fun x : ℝ => x*a) hSum
    simp only [add_mul,one_mul] at hMul
    unfold a at hMul
    unfold a b scalarDisplacement
    linarith only [hMap,hMul]
  have hAbs : |c*a| ≤ (2*D.ρ)*|a| := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hField hSpeed.le)]
    exact mul_le_mul_of_nonneg_right (fieldClockRatio_le_two hN clock) (abs_nonneg _)
  have hB := abs_add_le (b-quadraticCorner D .oneOriginal p p) (quadraticCorner D .oneOriginal p p)
  rw [sub_add_cancel] at hB
  change |b-quadraticCorner D .oneOriginal p p| ≤ _ at hh
  rw [hEq]
  linarith only [hAbs,hB,hh,abs_sub (c*a) b]

theorem actualFarPoint_majorant {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (B : SingleForkRestoredBindingV4 D) (htop : freeMeasure D {1} = 0)
    (K : Constants D.β) (hfar : 1 ≤ K.far) (i m : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hOdd : ∀ q : Level, q < 1 → SingleForkOddBlocksOnShellV4 B.source q L) :
    let η := (freeMeasure D).restrict (farShell D i m K.far)
    let C₁ := (singleForkOccupiedRowBound:ℝ)*(384*|sourcePrefactor D false|)
    let C₂ := (D.β^4/8)*(18396*L+44736)
    let C₃ := actualMixedCauchyConstant D.β
    let C₄ := actualQuadraticCubeConstant D.β+2*actualRawCubeConstant D.β
    ∀ᵐ q ∂η, |scalarDisplacement D (varianceMap D q)| ≤
      C₁*defect D+C₂*farRadius m*replicaVariance D q+
        C₃*Real.sqrt (defect D)*Real.sqrt (replicaVariance D q) +
        C₄*(2*pairCubePrice D q+6*∫ z, pairCubePrice D z ∂freeMeasure D) +
        80000*D.β^4/(D.N:ℝ) + (2*D.ρ)*|expectedSelfOverlap D q-(q:ℝ)| := by
  let η := (freeMeasure D).restrict (farShell D i m K.far)
  let C₁ := (singleForkOccupiedRowBound:ℝ)*(384*|sourcePrefactor D false|)
  let C₂ := (D.β^4/8)*(18396*L+44736)
  let C₃ := actualMixedCauchyConstant D.β
  let C₄ := actualQuadraticCubeConstant D.β+2*actualRawCubeConstant D.β
  have hI : farShell D i m K.far ⊆ physicalInterior := fun _ hq => ⟨hq.2.2.1,hq.2.2.2.1⟩
  have hJ : MeasurableSet (farShell D i m K.far) := measurable_far_shell D i m K.far
    mass.2.2.2.1.measurable clock.2.2.2.2.1.monotone.measurable
  have hAt := ae_restrict_mem (μ := freeMeasure D) hJ
  have hSupp := ae_mono (show η ≤ freeMeasure D from Measure.restrict_le_self) Measure.support_mem_ae
  have hFull := ae_mono (Measure.restrict_mono hI (le_refl (freeMeasure D))) B.full
  dsimp only
  filter_upwards [hAt,hSupp,hFull] with q hq hqs hF
  have hR := actualScalarDisplacement_pointwise hN clock mass htop ⟨hI hq,hqs⟩
  have hFresh := (actualBothFreshAmplitude hN clock mass B).2 q (hI hq)
  have hMix := actualMixed_pointwise hN clock mass B.source q
  have hOdd' := hOdd q (show q < 1 from hq.2.2.2.1)
  have hOriginal := twiceTaggedRawBound hN clock mass B.source q hL hOdd'
  have hm : (varianceMap D q : ℝ) ≤ 2*farRadius m := hq.2.2.2.2.2.2.le
  have hC := far_shell_cdf_le D hfar hq
  have hOriginalPrice : |B.source.bothOriginal q| ≤ C₂*farRadius m*replicaVariance D q := by
    refine hOriginal.trans ?_
    have ha := mul_le_mul_of_nonneg_left hm (show 0 ≤ 9198*L by positivity)
    have hb := mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 11184)
    have hh : 9198*L*(varianceMap D q:ℝ)+11184*cdf D q ≤ (18396*L+44736)*farRadius m := by
      unfold farRadius at *
      linarith only [ha,hb]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
      (replicaVariance_nonneg D q)).trans_eq (by unfold C₂; ring)
  have hSum : B.source.full q = B.source.bothFresh q+B.source.bothOriginal q+B.source.mixed q := by
    unfold SingleForkRealizedSourceV4.mixed
    ring
  have hTriangle : |B.source.full q| ≤ |B.source.bothFresh q|+|B.source.bothOriginal q|+|B.source.mixed q| := by
    rw [hSum]
    linarith only [abs_add_le (B.source.bothFresh q) (B.source.bothOriginal q),
      abs_add_le (B.source.bothFresh q+B.source.bothOriginal q) (B.source.mixed q)]
  rw [show quadraticCorner D .oneOriginal q q = B.source.full q from hF.symm] at hR
  change |B.source.bothFresh q| ≤ C₁*defect D at hFresh
  change |B.source.mixed q| ≤ C₃*Real.sqrt (defect D)*Real.sqrt (replicaVariance D q) at hMix
  change |scalarDisplacement D (varianceMap D q)| ≤
    C₁*defect D+C₂*farRadius m*replicaVariance D q+
      C₃*Real.sqrt (defect D)*Real.sqrt (replicaVariance D q) +
      C₄*(2*pairCubePrice D q+6*∫ z, pairCubePrice D z ∂freeMeasure D) +
      80000*D.β^4/(D.N:ℝ) + (2*D.ρ)*|expectedSelfOverlap D q-(q:ℝ)|
  change |scalarDisplacement D (varianceMap D q)| ≤ |B.source.full q| +
    C₄*(2*pairCubePrice D q+6*∫ z, pairCubePrice D z ∂freeMeasure D) +
    80000*D.β^4/(D.N:ℝ) + (2*D.ρ)*|expectedSelfOverlap D q-(q:ℝ)| at hR
  linarith only [hR,hFresh,hMix,hOriginalPrice,hTriangle]

end
end SKSharp
