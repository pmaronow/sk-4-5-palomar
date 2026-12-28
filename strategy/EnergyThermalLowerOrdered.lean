module
public import EnergyThermalLowerJoin
public import EnergyThermalLowerFuture
public import EnergyThermalActualAbsorb

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 930000
set_option backward.isDefEq.respectTransparency false

def lowerThermalOrderedSlope (D : Trial) (A C G v Z T : ℝ) : ℝ :=
  let β := thermalBeta D
  let B := T/(A*v)
  let P := 2*Z*(laterScalarConstant β+signedTripleConstant β)*√B
  let R := resolutionPrice D A G
  (P+(Z*(laterScalarConstant β+2*signedTripleConstant β))*(4*C*(1+C)*√R))*√(2*C/v) +
    (16*β^2)*(6*C^2*√R/√v)*√C

theorem weightedOrderedResponse_le_of_span (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hφ : StrictMono (varianceMap D)) (hβ : thermalBeta D ≠ 0)
    {A C G v Z ε T : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (hA : 0 < A) (hC : 0 ≤ C)
    (hG : 0 ≤ G) (hZ : 0 ≤ Z) (hε : 0 ≤ ε)
    (hν : CutoffMassBound (freeMeasure D) v C)
    (hMean : ∀ p : Level, expectedSelfOverlap D p ≤ G*max (p:ℝ) v)
    (hCDF : ∀ q ∈ Icc (v/2) 1, A*q ≤ cdf D q)
    (hSize : ∀ p : Level, (varianceMap D p:ℝ) ≤ Z*max (p:ℝ) v)
    (hSpan : ∀ p u : Level, p ≤ u → (varianceMap D u:ℝ)-(varianceMap D p:ℝ) ≤ 4*((u:ℝ)-(p:ℝ)+ε))
    (hT : (∫ p, meanHessianSquare D p ∂freeMeasure D) ≤ T) :
    let ν := freeMeasure D
    let I := cutoffEnergy D ν v
    (∫ p in cutoffBand v, weight v p*thermalOrderedResponse D (thermalBeta D) p ∂ν) ≤
      lowerThermalOrderedSlope D A C G v Z T*√I+16*(thermalBeta D)^2*ε*(C^2/v^2*I) := by
  intro ν I
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let β := thermalBeta D
  let R := resolutionPrice D A G
  let K := Z*(laterScalarConstant β+2*signedTripleConstant β)
  let P := 2*Z*(laterScalarConstant β+signedTripleConstant β)
  let B := T/(A*v)
  have hK : 0 ≤ K := by unfold K; positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  have hP : 0 ≤ P := by unfold P; positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  have hA' (p : Level) (hp : p ∈ cutoffBand v) : A*(p:ℝ) ≤ cdf D p :=
    hCDF p ⟨(by linarith only [hv.le] : v/2 ≤ v).trans hp,p.property.2⟩
  have hB : bandScoreEnergy D v ≤ B := bandScoreEnergy_of_integratedTrace D hN ht hv hA hA' hT
  have hY (p : Level) (hp : p ∈ cutoffBand v) : |thermalLaterField D β p| ≤
      (P*√B)*max (p:ℝ) v*√(longitudinal D p) := by
    have h := thermalLaterField_abs_le D hN ht β hβ hφ.monotone hp
    have h₀ : 0 ≤ 2*(laterScalarConstant β+signedTripleConstant β) := by
      positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
    have hZ' : 0 ≤ Z*max (p:ℝ) v := mul_nonneg hZ (hv.le.trans (le_max_right _ _))
    refine h.trans ?_
    have hm := mul_le_mul (hSize p) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _) hZ'
    calc
      _ = (2*(laterScalarConstant β+signedTripleConstant β)*
          ((varianceMap D p:ℝ)*√(bandScoreEnergy D v)))*√(longitudinal D p) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm h₀) (Real.sqrt_nonneg _)).trans_eq (by
        unfold P
        ring)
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
  have hD := (orderedDifference_integrable_le_of_size D hN ht hβ hφ.monotone hZ hSize hv hv₁).2.2
  have hD' := integratedDifferenceKernel D hN ht hv hv₁ hC hν hA hG hMean hCDF
  have hDL := hD.trans (mul_le_mul_of_nonneg_left hD' hK)
  have hC₁ := (orderedCommon_integrable_le_of_span D hN ht hφ.monotone hβ hv hε hSpan).2.2
  have hC' := integratedClockEnvelope_le D hN ht hv hv₁ hε hA hC hG hν hMean hCDF
  have hCL := hC₁.trans (mul_le_mul_of_nonneg_left hC' (by positivity : 0 ≤ 16*β^2))
  rw [weightedOrderedResponse_eq_of_span D hN ht hφ hβ hv hv₁ hZ hε hSize hSpan]
  refine (add_le_add (add_le_add hYL hDL) hCL).trans_eq ?_
  unfold lowerThermalOrderedSlope P B I
  ring

end
end SKSharp.Thermal
