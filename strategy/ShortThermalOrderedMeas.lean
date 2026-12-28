module
public import ShortThermalWeightedRows
public import ShortThermalContinuity

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper

namespace SKSharp.Thermal
noncomputable section

theorem measure_tail_measurable {Y : Type*} [MeasurableSpace Y] (ν : Measure Level) [SigmaFinite ν]
    (q : Y → Level) (hq : Measurable q) (f : Y × Level → ℝ) (hf : Measurable f) :
    Measurable (fun y => ∫ u in Ioi (q y), f (y,u) ∂ν) := by
  let E : Set (Y × Level) := {z | q z.1 < z.2}
  have hE : MeasurableSet E := measurableSet_lt (hq.comp measurable_fst) measurable_snd
  have hF := (hf.indicator hE).stronglyMeasurable.integral_prod_right' (ν := ν)
  have he (y : Y) : (∫ u in Ioi (q y), f (y,u) ∂ν) = ∫ u, E.indicator f (y,u) ∂ν := by
    rw [← integral_indicator measurableSet_Ioi]
    rfl
  simp_rw [he]
  exact hF.measurable

theorem responseTriangle_measurable : MeasurableSet responseTriangle :=
  measurableSet_lt measurable_fst measurable_snd

theorem triangular_integrable_of_bounded {ν : Measure Level} [IsFiniteMeasure ν]
    {f : Level × Level → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : Measurable (responseTriangle.indicator f))
    (hb : ∀ z ∈ responseTriangle, |f z| ≤ K) :
    Integrable (responseTriangle.indicator f) (ν.prod ν) := by
  apply Integrable.of_bound hf.aestronglyMeasurable K
  filter_upwards with z
  by_cases hz : z ∈ responseTriangle
  · rw [indicator_of_mem hz,Real.norm_eq_abs]
    exact hb z hz
  · rwa [indicator_of_notMem hz,norm_zero]

def algebraicLaterResponse (D : Trial) (ν : Measure Level) (a A B : ℝ)
    (F : Level → ℝ) (p q : Level) : ℝ :=
  let Y := laterCovariance D p q
  let L := residualCovariance D p q q
  (-A) * (Y - L) + a / 2 * B * (Y - 2 * L) +
    (∫ u in Ioi q, F u * (Y - 2 * L + (L - residualCovariance D p q u)) ∂ν)

theorem laterResponse_eq_algebraic (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (ν : Measure Level) (a A B : ℝ) (F : Level → ℝ) {p q : Level} (hpq : p ≤ q) :
    laterResponse D ν a A B F p q = algebraicLaterResponse D ν a A B F p q := by
  unfold laterResponse algebraicLaterResponse
  rw [laterOldNew_eq D hN ht hpq,centeredCovariance_eq D hN ht hpq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change F u * laterTwoNew D p q u = _
  rw [laterTwoNew_eq D hN ht hpq hu.le]

theorem residualCovariance_diagonal_measurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Measurable (fun z : Level × Level => residualCovariance D z.1 z.2 z.2) := by
  let m : Level × Level → Level × Level × Level := fun z => (z.1,z.2,z.2)
  have hm : Continuous m := continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)
  exact ((residualCovariance_continuous D hN ht).comp hm).measurable

theorem residualCovariance_leftProduct_measurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Measurable (fun z : (Level × Level) × Level => residualCovariance D z.1.1 z.1.2 z.2) := by
  let m : (Level × Level) × Level → Level × Level × Level := fun z => (z.1.1,z.1.2,z.2)
  have hm : Continuous m := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact ((residualCovariance_continuous D hN ht).comp hm).measurable

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
theorem laterResponse_triangle_measurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (ν : Measure Level) [SigmaFinite ν] (a : Level → ℝ) (A B : Level → Level → ℝ)
    (F : Level → Level → Level → ℝ) (v : Level → ℝ)
    (ha : Measurable a) (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (hF : Measurable (fun z : (Level × Level) × Level => F z.1.1 z.1.2 z.2)) (hv : Measurable v) :
    Measurable (responseTriangle.indicator (fun z => v z.1 *
      laterResponse D ν (a z.2) (A z.1 z.2) (B z.1 z.2) (F z.1 z.2) z.1 z.2)) := by
  let Y := fun z : Level × Level => laterCovariance D z.1 z.2
  let L := fun z : Level × Level => residualCovariance D z.1 z.2 z.2
  let T := fun z : (Level × Level) × Level => residualCovariance D z.1.1 z.1.2 z.2
  have hY : Measurable Y := (laterCovariance_continuous D hN ht).measurable
  have hL : Measurable L := residualCovariance_diagonal_measurable D hN ht
  have hT : Measurable T := residualCovariance_leftProduct_measurable D hN ht
  have hU : Measurable (fun z : (Level × Level) × Level =>
      F z.1.1 z.1.2 z.2*(Y z.1-2*L z.1+(L z.1-T z))) :=
    hF.mul (((hY.comp measurable_fst).sub ((hL.comp measurable_fst).const_mul 2)).add
      ((hL.comp measurable_fst).sub hT))
  have hFirst : Measurable (fun z : Level × Level => -(A z.1 z.2) * (Y z - L z)) :=
    hA.neg.mul (hY.sub hL)
  have hSecond : Measurable (fun z : Level × Level => a z.2 / 2 * B z.1 z.2 * (Y z-2*L z)) :=
    (((ha.comp measurable_snd).div_const 2).mul hB).mul (hY.sub (hL.const_mul 2))
  have hTail : Measurable (fun z : Level × Level =>
      ∫ u in Ioi z.2, F z.1 z.2 u*(Y z-2*L z+(L z-T (z,u))) ∂ν) :=
    measure_tail_measurable ν Prod.snd measurable_snd _ hU
  have hm : Measurable (fun z : Level × Level => v z.1 *
      algebraicLaterResponse D ν (a z.2) (A z.1 z.2) (B z.1 z.2) (F z.1 z.2) z.1 z.2) := by
    change Measurable (fun z : Level × Level => v z.1 *
      ((-A z.1 z.2) * (Y z - L z) + a z.2/2*B z.1 z.2*(Y z-2*L z) +
        (∫ u in Ioi z.2, F z.1 z.2 u*(Y z-2*L z+(L z-T (z,u))) ∂ν)))
    exact (hv.comp measurable_fst).mul (hFirst.add hSecond |>.add hTail)
  convert hm.indicator responseTriangle_measurable using 1
  funext z
  by_cases hz : z ∈ responseTriangle
  · rw [indicator_of_mem hz,indicator_of_mem hz,laterResponse_eq_algebraic D hN ht ν _ _ _ _
      (show z.1 ≤ z.2 from hz.le)]
  · rw [indicator_of_notMem hz,indicator_of_notMem hz]

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
theorem earlierResponse_joint_measurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (ν : Measure Level) [SigmaFinite ν] (H : Level → Level → ℝ)
    (E : Level → Level → Level → ℝ)
    (hH : Measurable (Function.uncurry H))
    (hE : Measurable (fun z : (Level × Level) × Level => E z.1.1 z.1.2 z.2)) :
    Measurable (fun z : Level × Level => earlierResponse D ν (H z.1 z.2) (E z.1 z.2) z.1 z.2) := by
  have hL := residualCovariance_diagonal_measurable D hN ht
  have hT := residualCovariance_leftProduct_measurable D hN ht
  have hA : Measurable (fun z : Level × Level => -(H z.1 z.2) * residualCovariance D z.1 z.2 z.2) :=
    hH.neg.mul hL
  have hR : Measurable (fun z : Level × Level =>
      ∫ u in Ioi z.2, E z.1 z.2 u * residualCovariance D z.1 z.2 u ∂ν) :=
    measure_tail_measurable ν Prod.snd measurable_snd _ (hE.mul hT)
  unfold earlierResponse
  exact hA.sub hR

end
end SKSharp.Thermal
