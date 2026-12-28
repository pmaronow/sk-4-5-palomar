module
public import UActualQuadraticCube
public import UActualRoughKernels
public import UStationarityReceiver

@[expose] public section

open Set MeasureTheory SKUpper SKUpper.Route SKSharp.ActualRestoration
open scoped Classical

namespace SKSharp
noncomputable section

theorem actualScalarRoughResponse {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (htop : freeMeasure D {1} = 0) {p : Level} (hp : prescribedOriginal D p) :
    let E := 2*pairCubePrice D p+6*∫ q, pairCubePrice D q ∂freeMeasure D
    |expectedSelfOverlap D p-imageGamma D (varianceMap D p)-quadraticCorner D .oneOriginal p p| ≤
      (actualQuadraticCubeConstant D.β+2*actualRawCubeConstant D.β)*E +
        80000*D.β^4/(D.N:ℝ) := by
  let I := Icc (0:ℝ) 1
  let J := activePureRow D .oneOriginal p p
  let L := activeMixedRow D .oneOriginal p p
  let E := 2*pairCubePrice D p+6*∫ q, pairCubePrice D q ∂freeMeasure D
  let Q := activeQuadratic D .oneOriginal p p
  have hHeat := actualCompensatedSourceDerivative D hN clock
  obtain ⟨A,hA⟩ := sourceRealization_at_time D clock.1.1
  have hK := actualOneOriginalCubeKernels_price hN clock hHeat htop hp
    (Marked.singleForkRealizedAppendsV4 p A hA)
  have hJ : |∫ t in (0:ℝ)..1, (1-t)^2/2*iteratedDerivWithin 3 J I t| ≤ actualRawCubeConstant D.β*E := by
    apply abs_unitIntervalIntegral_le
    intro t ht
    have hA : (1-t) ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,by linarith only [ht.1]⟩
    rw [abs_mul,abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
    have hOne : (1-t)^2/2 ≤ 1 := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
      ((pow_le_one₀ hA.1 hA.2 (n := 2)).trans (by norm_num))
    exact (mul_le_of_le_one_left (abs_nonneg _) hOne).trans (hK t ht).1
  have hL : |∫ t in (0:ℝ)..1, (1-t)*iteratedDerivWithin 2 L I t| ≤ actualRawCubeConstant D.β*E := by
    apply abs_unitIntervalIntegral_le
    intro t ht
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ht.1])).trans (hK t ht).2
  have hQ := actualSingleQuadraticRestoration_price hN clock mass hHeat htop hp
  rw [abs_sub_comm] at hQ
  have hSite := actualSingleForkQuadraticEndpointCost hN clock mass (q := p) hp
  have hEq := actualSingleForkRoughExpansion D hN clock p hp
  rw [hEq]
  unfold roughSingleForkRemainder
  change |Q 1+(Q 0-Q 1 + (∫ t in (0:ℝ)..1, (1-t)^2/2*iteratedDerivWithin 3 J I t) -
      (∫ t in (0:ℝ)..1, (1-t)*iteratedDerivWithin 2 L I t))-quadraticCorner D .oneOriginal p p| ≤ _
  let A₁ := Q 1-quadraticCorner D .oneOriginal p p
  let A₂ := Q 0-Q 1
  let A₃ := ∫ t in (0:ℝ)..1, (1-t)^2/2*iteratedDerivWithin 3 J I t
  let A₄ := ∫ t in (0:ℝ)..1, (1-t)*iteratedDerivWithin 2 L I t
  have hh : |A₁ + A₂ + A₃-A₄| ≤ |A₁| + |A₂| + |A₃| + |A₄| := by
    linarith only [abs_add_le A₁ A₂,abs_add_le (A₁+A₂) A₃,abs_sub (A₁+A₂+A₃) A₄]
  have e : Q 1+(Q 0-Q 1+A₃-A₄)-quadraticCorner D .oneOriginal p p = A₁+A₂+A₃-A₄ := by
    unfold A₁ A₂
    ring
  rw [e]
  refine hh.trans ?_
  change |A₁| ≤ 80000*D.β^4/(D.N:ℝ) at hSite
  change |A₂| ≤ actualQuadraticCubeConstant D.β*E at hQ
  change |A₃| ≤ actualRawCubeConstant D.β*E at hJ
  change |A₄| ≤ actualRawCubeConstant D.β*E at hL
  linarith only [hSite,hQ,hJ,hL]

end
end SKSharp
