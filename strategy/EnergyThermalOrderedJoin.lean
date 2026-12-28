module
public import EnergyThermalOrderedDiff
public import EnergyThermalOrderedCommon
public import EnergyThermalOrderedSides

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def thermalOrderedResponse (D : Trial) (β : ℝ) (p : Level) : ℝ :=
  (∫ q in Ioi p, thermalLaterPair D β p q ∂freeMeasure D) +
  (∫ q in Iio p, thermalEarlierPair D β q p ∂freeMeasure D) +
  thermalTwigField D β p

theorem weightedOrderedResponse_integrableOn (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {β v : ℝ} (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) (hv : 0 < v) :
    IntegrableOn (fun p : Level => weight v p*thermalOrderedResponse D β p) (cutoffBand v) (freeMeasure D) := by
  have hL := weightedLaterPair_integrableOn D hN ht hβ hφ hv
  have hE := weightedEarlierPair_integrableOn D hN ht hβ hφ hv
  have hT := weightedTwig_integrableOn D hN ht hβ hφ hv
  refine ((hL.add hE).add hT).congr ?_
  filter_upwards with p
  simp only [Pi.add_apply,thermalOrderedResponse,mul_add]

theorem weightedOrderedResponse_eq (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hClock : VarianceClockGeometry D) {v : ℝ} (hβ : thermalBeta D ≠ 0) (hv : 0 < v) (hv₁ : v ≤ 1) :
    let ν := freeMeasure D
    let β := thermalBeta D
    (∫ p in cutoffBand v, weight v p * thermalOrderedResponse D β p ∂ν) =
      (∫ p in cutoffBand v, weight v p * thermalLaterField D β p ∂ν) +
      (∫ q in cutoffBand v, ∫ p in Iio q, orderedWeightDiff D β v p q ∂ν ∂ν) +
      (∫ q in cutoffBand v, ∫ p in Iio q, ∫ u in Ioi q, orderedCommon D β v p q u ∂ν ∂ν ∂ν) := by
  intro ν β
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let W := cutoffBand v
  let L := fun p : Level => weight v p*(∫ q in Ioi p, thermalLaterPair D β p q ∂ν)
  let E := fun q : Level => weight v q*(∫ p in Iio q, thermalEarlierPair D β p q ∂ν)
  let T := fun p : Level => weight v p*thermalTwigField D β p
  let A := fun (q p : Level) => orderedPlanted D β v p q
  let B := fun (q p : Level) => orderedWeightDiff D β v p q
  let C := fun (q p : Level) => ∫ u in Ioi q, orderedCommon D β v p q u ∂ν
  have hφ := hClock.2.2.2.2.1
  have hL : IntegrableOn L W ν := weightedLaterPair_integrableOn D hN ht hβ hφ.monotone hv
  have hE : IntegrableOn E W ν := weightedEarlierPair_integrableOn D hN ht hβ hφ.monotone hv
  have hT : IntegrableOn T W ν := weightedTwig_integrableOn D hN ht hβ hφ.monotone hv
  obtain ⟨hBi,hBI,_⟩ := orderedDifference_integrable_le D hN ht hClock hβ hv hv₁
  obtain ⟨hCi,hCI,_⟩ := orderedCommon_integrable_le D hN ht hClock hβ hv
  have hAm : Measurable (fun z : Level × Level => A z.1 z.2) := by
    have hswap : Measurable (fun z : Level × Level => (z.2,z.1)) := measurable_swap
    have hM := (orderedPlanted_measurable D hN ht hβ hφ.monotone hv).comp hswap
    unfold A
    exact hM
  let K := (1/v^2)*((laterScalarConstant β+signedTripleConstant β/2)*8)
  have hK : 0 ≤ K := by unfold K; positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  have hAb (q p : Level) (hp : p < q) : |A q p| ≤ K :=
    orderedPlanted_abs_le D hβ hφ.monotone hv hp.le
  have hAi (q : Level) : IntegrableOn (A q) (Iio q) ν :=
    integrableOn_of_abs_bound measurableSet_Iio (measurable_tail_section hAm q) (hAb q)
  have hAI : IntegrableOn (fun q => ∫ p in Iio q, A q p ∂ν) W ν :=
    integrableOn_before_of_abs_bound (f:=A) (cutoffBand_measurable v) hAm hK (fun q _ => hAb q)
  have hs :
      (∫ p in W, weight v p*thermalOrderedResponse D β p ∂ν) =
      (∫ p in W, L p ∂ν)+(∫ p in W, E p ∂ν)+(∫ p in W, T p ∂ν) := by
    calc
      _ = ∫ p in W, (L p+E p)+T p ∂ν :=
        setIntegral_congr_fun (cutoffBand_measurable _) fun p _ => by simp only [thermalOrderedResponse,L,E,T,mul_add,ν]
      _ = _ := (integral_add (hL.add hE) hT).trans (congrArg (fun a : ℝ => a+(∫ p in W, T p ∂ν)) (integral_add hL hE))
  have hEq :=
    nativeWeightedTwoOrders_actual D β hN ht hβ hφ hv
  have hAB :
      (∫ p in W, L p ∂ν)+(∫ p in W, E p ∂ν) =
      ∫ q in W, ∫ p in Iio q, A q p+B q p+C q p ∂ν ∂ν := by
    refine hEq.trans ?_
    apply setIntegral_congr_fun (cutoffBand_measurable _)
    intro q _
    apply setIntegral_congr_fun measurableSet_Iio
    intro p _
    unfold A B C orderedPlanted orderedWeightDiff orderedCommon
    simp only [ν,neg_mul,sub_eq_add_neg]
    congr 1
    rw [integral_neg,integral_const_mul]
  have hSum :
      (∫ q in W, ∫ p in Iio q, A q p+B q p+C q p ∂ν ∂ν) =
      (∫ q in W, ∫ p in Iio q, A q p ∂ν ∂ν)+(∫ q in W, ∫ p in Iio q, B q p ∂ν ∂ν)+
      (∫ q in W, ∫ p in Iio q, C q p ∂ν ∂ν) := by
    calc
      _ = ∫ q in W, ((∫ p in Iio q, A q p ∂ν)+(∫ p in Iio q, B q p ∂ν))+(∫ p in Iio q, C q p ∂ν) ∂ν := by
        apply setIntegral_congr_fun (cutoffBand_measurable _)
        intro q hq
        exact (integral_add ((hAi q).add (hBi q)) (hCi q hq)).trans
          (congrArg (fun a : ℝ => a+(∫ p in Iio q, C q p ∂ν)) (integral_add (hAi q) (hBi q)))
      _ = _ := (integral_add (hAI.add hBI) hCI).trans
        (congrArg (fun a : ℝ => a+(∫ q in W, ∫ p in Iio q, C q p ∂ν ∂ν)) (integral_add hAI hBI))
  let P := fun p : Level => weight v p*(∫ q in Ioi p, laterScalarWeight D β p q*laterCovariance D p q ∂ν)
  have hPI : IntegrableOn P W ν := by
    have hM := orderedPlanted_measurable D hN ht hβ hφ.monotone hv
    have hh : IntegrableOn (fun p => ∫ q in Ioi p, orderedPlanted D β v p q ∂ν) W ν :=
      integrableOn_after_of_abs_bound (f:=orderedPlanted D β v) (cutoffBand_measurable v) hM hK
        (fun p _ q hq => orderedPlanted_abs_le D hβ hφ.monotone hv hq.le)
    simpa only [P,orderedPlanted,integral_const_mul] using hh
  have hP : (∫ q in W, ∫ p in Iio q, A q p ∂ν ∂ν) = ∫ p in W, P p ∂ν :=
    orderedPlanted_fubini D hN ht hβ hφ.monotone hv
  have hFinal : (∫ p in W, weight v p*thermalLaterField D β p ∂ν) =
      (∫ p in W, P p ∂ν)+(∫ p in W, T p ∂ν) := by
    calc
      _ = ∫ p in W, P p+T p ∂ν :=
        setIntegral_congr_fun (cutoffBand_measurable _) fun p _ => by
          simp only [P,T,thermalLaterField,thermalTwigField,mul_add,ν]
      _ = _ := integral_add hPI hT
  rw [hs,hAB,hSum,hP,hFinal]
  change _ = (∫ p in W, P p ∂ν)+(∫ p in W, T p ∂ν)+(∫ q in W, ∫ p in Iio q, B q p ∂ν ∂ν)+
    (∫ q in W, ∫ p in Iio q, C q p ∂ν ∂ν)
  ring

end
end SKSharp.Thermal
