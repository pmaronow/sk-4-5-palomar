module
public import EnergyThermalNativeRow
public import MovingPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def thermalTraceCost (D : Trial) (A C v : ℝ) : ℝ :=
  (4*scalarFieldSquareConstant (thermalBeta D)/A)*(16/clockMass D.N D.β D.ρ)*(2*C/v)

def thermalFutureCost (D : Trial) (A C G v : ℝ) : ℝ :=
  (4*(thermalBeta D)^2)*(4*C^2*resolutionPrice D A G/v)

def thermalOrderedSlope (D : Trial) (A C G v : ℝ) : ℝ :=
  let β := thermalBeta D
  let B := (16/clockMass D.N D.β D.ρ)/A*C*(1+Real.log (1/v))
  let P := 8*(laterScalarConstant β+signedTripleConstant β)*√B
  let R := resolutionPrice D A G
  (P+(4*(laterScalarConstant β+2*signedTripleConstant β))*(4*C*(1+C)*√R))*√(2*C/v) +
    (16*β^2)*(6*C^2*√R/√v)*√C

theorem cutoffTraceEnvelope_integral_le (D : Trial) {A C v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1)
    (hA : 0 < A) (hC : 0 ≤ C) (hν : CutoffMassBound (freeMeasure D) v C) :
    (∫ p in cutoffBand v, cutoffTraceEnvelope D A p ∂freeMeasure D) ≤ thermalTraceCost D A C v := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  unfold cutoffTraceEnvelope thermalTraceCost
  rw [integral_const_mul]
  have hM : 0 ≤ clockMass D.N D.β D.ρ := by unfold clockMass fieldSpeed; positivity [D.timeRange.1]
  exact mul_le_mul_of_nonneg_left (cutoffBand_invSquare hv hv₁ hC hν) (by
    positivity [show 0 ≤ scalarFieldSquareConstant (thermalBeta D) from Real.sqrt_nonneg _])

theorem weightedFutureEnvelope_integral_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {A C G v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (hA : 0 < A) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hν : CutoffMassBound (freeMeasure D) v C)
    (hMean : ∀ p : Level, expectedSelfOverlap D p ≤ G*max (p:ℝ) v)
    (hCDF : ∀ q ∈ Icc (v/2) 1, A*q ≤ cdf D q) :
    (∫ p in cutoffBand v, (4*(thermalBeta D)^2)*(weight v p*diagonalFutureEnvelope D p)
      ∂freeMeasure D) ≤ thermalFutureCost D A C G v := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  unfold thermalFutureCost
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4*(thermalBeta D)^2)
  calc
    _ = ∫ p in cutoffBand v, ∫ u in Ioi p, weight v p*((u:ℝ)-(p:ℝ))*residualVariance D p u
        ∂freeMeasure D ∂freeMeasure D := by
      apply setIntegral_congr_fun (cutoffBand_measurable _)
      intro p _
      unfold diagonalFutureEnvelope
      simp only [mul_assoc, integral_const_mul]
    _ ≤ _ := integratedDiagonalFuture D hN ht hv hv₁ hC hν hA hG hMean hCDF

theorem weightedOrderedResponse_le_of_clock (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hClock : VarianceClockGeometry D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {A C G v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (hA : 0 < A) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hν : CutoffMassBound (freeMeasure D) v C)
    (hMean : ∀ p : Level, expectedSelfOverlap D p ≤ G*max (p:ℝ) v)
    (hCDF : ∀ q ∈ Icc (v/2) 1, A*q ≤ cdf D q) :
    (∫ p in cutoffBand v, weight v p*thermalOrderedResponse D (thermalBeta D) p ∂freeMeasure D) ≤
      thermalOrderedSlope D A C G v*√(cutoffEnergy D (freeMeasure D) v) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let β := thermalBeta D
  let R := resolutionPrice D A G
  let K := 4*(laterScalarConstant β+2*signedTripleConstant β)
  let P := 8*(laterScalarConstant β+signedTripleConstant β)
  let B := (16/clockMass D.N D.β D.ρ)/A*C*(1+Real.log (1/v))
  let I := cutoffEnergy D ν v
  have hβ : β ≠ 0 := thermalBeta_nonzero_of_clock D hClock
  have hK : 0 ≤ K := by unfold K; positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  have hP : 0 ≤ P := by unfold P; positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  have hA' (p : Level) (hp : p ∈ cutoffBand v) : A*(p:ℝ) ≤ cdf D p :=
    hCDF p ⟨(by linarith only [hv.le] : v/2 ≤ v).trans hp,p.property.2⟩
  have hT : ∀ᵐ p ∂ν.restrict (cutoffBand v), meanHessianSquare D p ≤ 16/clockMass D.N D.β D.ρ :=
    ae_mono Measure.restrict_le_self (meanHessianSquare_ae_le_of_clock D ht hClock hAtom)
  have hM : 0 ≤ clockMass D.N D.β D.ρ := by unfold clockMass fieldSpeed; positivity [D.timeRange.1]
  have hB : bandScoreEnergy D v ≤ B := bandScoreEnergy_of_slope D hN ht hv hv₁ hA hC
    (by positivity) hν hA' hT
  have hY (p : Level) (hp : p ∈ cutoffBand v) : |thermalLaterField D β p| ≤
      (P*√B)*max (p:ℝ) v*√(longitudinal D p) := by
    refine (cutoff_laterField_abs_le D hN ht hClock hβ p hp).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) hP) (hv.le.trans (le_max_right _ _))) (Real.sqrt_nonneg _)
  have hYL : (∫ p in cutoffBand v, weight v p*thermalLaterField D β p ∂ν) ≤
      (P*√B)*√I*√(2*C/v) := by
    have h := (le_abs_self (∫ p in cutoffBand v, weight v p*thermalLaterField D β p ∂ν)).trans abs_integral_le_integral_abs
    have he : (∫ p in cutoffBand v, |weight v p*thermalLaterField D β p| ∂ν) =
        ∫ p in cutoffBand v, weight v p*|thermalLaterField D β p| ∂ν := by
      apply setIntegral_congr_fun (cutoffBand_measurable _)
      intro p _
      change |weight v p*thermalLaterField D β p| = _
      rw [abs_mul,abs_of_nonneg (thermalWeight_bound hv p).1]
    rw [he] at h
    exact h.trans (integratedLaterEnvelope D hN ht hv hv₁ hC hν (mul_nonneg hP (Real.sqrt_nonneg B))
      (fun p => |thermalLaterField D β p|) (fun _ _ => abs_nonneg _) hY)
  have hD := (orderedDifference_integrable_le D hN ht hClock hβ hv hv₁).2.2
  have hD' := (integratedDifferenceKernel D hN ht hv hv₁ hC hν hA hG hMean hCDF)
  have hDL := hD.trans (mul_le_mul_of_nonneg_left hD' hK)
  have hC₁ := (orderedCommon_integrable_le D hN ht hClock hβ hv).2.2
  have hC' := integratedCommonKernel D hN ht hv hv₁ hC hν hA hG hMean hCDF
  have hCL := hC₁.trans (mul_le_mul_of_nonneg_left hC' (by positivity : 0 ≤ 16*β^2))
  rw [weightedOrderedResponse_eq D hN ht hClock hβ hv hv₁]
  refine (add_le_add (add_le_add hYL hDL) hCL).trans_eq ?_
  unfold thermalOrderedSlope P B I
  ring

end
end SKSharp.Thermal
