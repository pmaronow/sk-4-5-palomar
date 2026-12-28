module
public import ShortThermalGeometry
public import ShortThermalLaterRows

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper

namespace SKSharp.Thermal
noncomputable section

def laterResponse (D : Trial) (ν : Measure Level) (a A B : ℝ)
    (F : Level → ℝ) (p q : Level) : ℝ :=
  -A*laterOldNew D p q+a/2*B*centeredCovariance D p q+
    ∫ u in Ioi q, F u*laterTwoNew D p q u ∂ν

def earlierResponse (D : Trial) (ν : Measure Level) (H : ℝ)
    (E : Level → ℝ) (p q : Level) : ℝ :=
  -H*residualCovariance D p q q-
    ∫ u in Ioi q, E u*residualCovariance D p q u ∂ν

def responseTriangle : Set (Level × Level) := {z | z.1 < z.2}

theorem weight_zero_below {v : ℝ} (hv : 0 < v) {p : Level} (hp : (p:ℝ) < v) :
    weight v p = 0 := by
  unfold weight taper
  rw [max_eq_right hp.le, div_self hv.ne', sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div]

theorem integrateResponse_onBand {ν : Measure Level} {v : ℝ} (hv : 0 < v)
    (f : Level → ℝ) : (∫ p, weight v p * f p ∂ν) =
      ∫ p in cutoffBand v, weight v p * f p ∂ν := by
  rw [← integral_indicator (cutoffBand_measurable _)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ cutoffBand v
  · rw [indicator_of_mem hp]
  · rw [indicator_of_notMem hp, weight_zero_below hv (lt_of_not_ge hp), zero_mul]

set_option maxHeartbeats 400000 in
theorem weightedTwoOrders_integral {ν : Measure Level} [IsFiniteMeasure ν]
    {v : ℝ} (hv : 0 < v) {L E : Level → Level → ℝ}
    (hL : Integrable (responseTriangle.indicator (fun z => weight v z.1 * L z.1 z.2))
      (ν.prod ν))
    (hE : Integrable (responseTriangle.indicator (fun z => weight v z.2 * E z.1 z.2))
      (ν.prod ν)) :
    (∫ p in cutoffBand v, weight v p * (∫ q in Ioi p, L p q ∂ν) ∂ν) +
      (∫ q in cutoffBand v, weight v q * (∫ p in Iio q, E p q ∂ν) ∂ν) =
      ∫ q in cutoffBand v, ∫ p in Iio q, weight v p * L p q + weight v q * E p q ∂ν ∂ν := by
  let F := fun p q : Level => weight v p*L p q
  let G := fun p q : Level => weight v q*E p q
  have hL' : Integrable (fun q => ∫ p in Iio q, F p q ∂ν) ν := by
    refine hL.integral_prod_right.congr ?_
    filter_upwards with q
    rw [← integral_indicator measurableSet_Iio]
    rfl
  have hE' : Integrable (fun q => ∫ p in Iio q, G p q ∂ν) ν := by
    refine hE.integral_prod_right.congr ?_
    filter_upwards with q
    rw [← integral_indicator measurableSet_Iio]
    rfl
  have hLeft : (∫ p in cutoffBand v, weight v p * (∫ q in Ioi p, L p q ∂ν) ∂ν) =
      ∫ q, ∫ p in Iio q, F p q ∂ν ∂ν := by
    rw [← integrateResponse_onBand hv]
    simp_rw [← integral_const_mul]
    exact (timeTriangle_swap (ν := ν) (f := F) hL).symm
  have hRight : (∫ q in cutoffBand v, weight v q * (∫ p in Iio q, E p q ∂ν) ∂ν) =
      ∫ q, ∫ p in Iio q, G p q ∂ν ∂ν := by
    rw [← integrateResponse_onBand hv]
    simp_rw [← integral_const_mul]
    rfl
  rw [hLeft, hRight, ← integral_add hL' hE']
  have hInner : ∀ᵐ q ∂ν, IntegrableOn (fun p => F p q) (Iio q) ν ∧
      IntegrableOn (fun p => G p q) (Iio q) ν := by
    filter_upwards [hL.prod_left_ae, hE.prod_left_ae] with q hq hq'
    exact ⟨(integrable_indicator_iff measurableSet_Iio).mp hq,
      (integrable_indicator_iff measurableSet_Iio).mp hq'⟩
  calc
    _ = ∫ q, ∫ p in Iio q, F p q + G p q ∂ν ∂ν := by
      apply integral_congr_ae
      filter_upwards [hInner] with q hq
      change (∫ p in Iio q, F p q ∂ν) + (∫ p in Iio q, G p q ∂ν) = _
      exact (integral_add hq.1 hq.2).symm
    _ = _ := by
      rw [← integral_indicator (cutoffBand_measurable _)]
      apply integral_congr_ae
      filter_upwards with q
      by_cases hq : q ∈ cutoffBand v
      · rw [indicator_of_mem hq]
      · rw [indicator_of_notMem hq, ← integral_zero (μ := ν.restrict (Iio q)) (G := ℝ)]
        apply setIntegral_congr_fun measurableSet_Iio
        intro p hp
        have hqb : (q:ℝ) < v := lt_of_not_ge hq
        have hpb : (p:ℝ) < v := hp.trans hqb
        simp only [F,G,weight_zero_below hv hpb,weight_zero_below hv hqb,zero_mul,add_zero]

theorem nativeWeightedTwoOrders (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {ν : Measure Level} [IsFiniteMeasure ν] {v : ℝ} (hv : 0 < v)
    (a : Level → ℝ) (A B H : Level → Level → ℝ) (F E : Level → Level → Level → ℝ)
    (hF : ∀ p q, p < q → IntegrableOn (F p q) (Ioi q) ν)
    (hFR : ∀ p q, p < q → IntegrableOn (fun u => F p q u*residualCovariance D p q u) (Ioi q) ν)
    (hER : ∀ p q, p < q → IntegrableOn (fun u => E p q u*residualCovariance D p q u) (Ioi q) ν)
    (hBalance : ∀ p q, p < q → A p q-a q*B p q-(∫ u in Ioi q, F p q u ∂ν) = H p q)
    (hL : Integrable (responseTriangle.indicator (fun z => weight v z.1 *
      laterResponse D ν (a z.2) (A z.1 z.2) (B z.1 z.2) (F z.1 z.2) z.1 z.2)) (ν.prod ν))
    (hE : Integrable (responseTriangle.indicator (fun z => weight v z.2 *
      earlierResponse D ν (H z.1 z.2) (E z.1 z.2) z.1 z.2)) (ν.prod ν)) :
    (∫ p in cutoffBand v, weight v p * (∫ q in Ioi p,
      laterResponse D ν (a q) (A p q) (B p q) (F p q) p q ∂ν) ∂ν) +
      (∫ q in cutoffBand v, weight v q * (∫ p in Iio q,
        earlierResponse D ν (H p q) (E p q) p q ∂ν) ∂ν) =
      ∫ q in cutoffBand v, ∫ p in Iio q,
        weight v p *((-H p q-a q/2*B p q)*laterCovariance D p q)+
          (weight v p-weight v q)*(H p q*residualCovariance D p q q+
            ∫ u in Ioi q, E p q u*residualCovariance D p q u ∂ν)-
          weight v p*(∫ u in Ioi q, (F p q u+E p q u)*residualCovariance D p q u ∂ν) ∂ν ∂ν := by
  rw [weightedTwoOrders_integral hv hL hE]
  apply setIntegral_congr_fun (cutoffBand_measurable _)
  intro q _
  apply setIntegral_congr_fun measurableSet_Iio
  intro p hp
  exact pairReassembly D hN ht hp (hF p q hp) (hFR p q hp) (hER p q hp)
    (hBalance p q hp) (weight v p) (weight v q)

end
end SKSharp.Thermal
