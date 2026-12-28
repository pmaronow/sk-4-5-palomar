module
public import WeakClock
public import EnergyThermalOrderedJoin
public import EnergyThermalFuturePrice
public import EnergyThermalSupportSlope
public import ShortThermalUnweightedExact
public import SitesIntegratedRow

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem thermalBeta_nonzero_of_clock (D : Trial) (h : WeakClock D) : thermalBeta D ≠ 0 :=
  (Real.sqrt_pos_of_pos h.2.2.1).ne'

theorem ordinaryRun_div_two_eq (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hClock : WeakClock D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {p : Level} (hp : p < 1) :
    SKSharp.Heat.Sites.ordinaryRun D hClock ht p/2 =
      thermalRetainedUnit D p+thermalOrderedResponse D (thermalBeta D) p := by
  unfold SKSharp.Heat.Sites.ordinaryRun
  rw [run_unweighted_exact D hClock hN ht hAtom hp,thermalLaterRaw_eq_pair_twig D hN ht
    hClock.2.2.2.2.1.monotone (thermalBeta_nonzero_of_clock D hClock) p]
  unfold thermalOrderedResponse
  ring

def cutoffTraceEnvelope (D : Trial) (A : ℝ) (p : Level) : ℝ :=
  (4*scalarFieldSquareConstant (thermalBeta D)/A)*(16/clockMass D.N D.β D.ρ)*((p:ℝ)^2)⁻¹

theorem cutoffTraceEnvelope_integrableOn (D : Trial) {v : ℝ} (hv : 0 < v) (A : ℝ) :
    IntegrableOn (cutoffTraceEnvelope D A) (cutoffBand v) (freeMeasure D) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let B := (4*scalarFieldSquareConstant (thermalBeta D)/A)*(16/clockMass D.N D.β D.ρ)
  apply (((cutoffInvSquareMemLp (ν:=ν) hv 1).integrable le_rfl).const_mul B).integrableOn.congr_fun
    _ (cutoffBand_measurable _)
  intro p hp
  simp only [max_eq_left (show v ≤ (p:ℝ) from hp),cutoffTraceEnvelope,B]

theorem weightedTrace_le_cutoffTraceEnvelope (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hClock : VarianceClockGeometry D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {v A : ℝ} (hv : 0 < v) (hA : 0 < A) {p : Level} (hp : v ≤ (p:ℝ)) (hs : p ∈ freeSupport D)
    (hCDF : A*(p:ℝ) ≤ cdf D p) :
    weight v p*sameLevelTrace D (thermalBeta D) p ≤ cutoffTraceEnvelope D A p := by
  let β := thermalBeta D
  let S := scalarFieldSquareConstant β
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  let φ := S*(varianceMap D p:ℝ)
  have hφ₀ : 0 ≤ φ := mul_nonneg hS (varianceMap D p).property.1
  have hφ₁ : φ ≤ (4*S)*(p:ℝ) :=
    (mul_le_mul_of_nonneg_left (SKSharp.Energy.thermalClock_upper D hClock p) hS).trans_eq (by ring)
  have h := sameLevelTrace_bounds D hN ht hClock.2.2.2.2.1.monotone β (thermalBeta_nonzero_of_clock D hClock) p
  refine (mul_le_mul_of_nonneg_left h.2 (thermalWeight_bound hv p).1).trans ?_
  change weight v p*(φ*meanHessianCovariance D p) ≤ _
  rw [← mul_assoc]
  refine (scalarWeightedTrace_pointwise D hN ht hv hp hA hφ₀ hφ₁ hCDF).trans ?_
  have hb := mul_le_mul_of_nonneg_left (meanHessianSquare_le_of_clock D ht hClock hAtom hs)
    (by positivity : 0 ≤ (4*S/A)*((p:ℝ)^2)⁻¹)
  exact hb.trans_eq (by unfold cutoffTraceEnvelope S β; ring)

end
end SKSharp.Thermal
