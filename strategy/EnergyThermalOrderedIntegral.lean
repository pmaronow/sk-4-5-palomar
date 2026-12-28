module
public import EnergyThermalLaterRegroup
public import EnergyThermalPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem measure_before_measurable {Y : Type*} [MeasurableSpace Y] (ν : Measure Level) [SigmaFinite ν]
    (q : Y → Level) (hq : Measurable q) (f : Y × Level → ℝ) (hf : Measurable f) :
    Measurable (fun y => ∫ u in Iio (q y), f (y,u) ∂ν) := by
  let E : Set (Y × Level) := {z | z.2 < q z.1}
  have hE : MeasurableSet E := measurableSet_lt measurable_snd (hq.comp measurable_fst)
  have hF := (hf.indicator hE).stronglyMeasurable.integral_prod_right' (ν := ν)
  have he (y : Y) : (∫ u in Iio (q y), f (y,u) ∂ν) = ∫ u, E.indicator f (y,u) ∂ν := by
    rw [← integral_indicator measurableSet_Iio]
    rfl
  simp_rw [he]
  exact hF.measurable

theorem integrableOn_of_abs_bound {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {s : Set X} (hs : MeasurableSet s) {f : X → ℝ} (hf : Measurable f) {K : ℝ}
    (hb : ∀ x ∈ s, |f x| ≤ K) : IntegrableOn f s ν := by
  apply Integrable.of_bound hf.aestronglyMeasurable K
  filter_upwards [ae_restrict_mem hs] with x hx
  exact (Real.norm_eq_abs _).trans_le (hb x hx)

theorem absolute_setIntegral_of_bound {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {s : Set X} (hs : MeasurableSet s) {f : X → ℝ} {K : ℝ}
    (hb : ∀ x ∈ s, |f x| ≤ K) : |∫ x in s, f x ∂ν| ≤ K*ν.real s := by
  have hb' : ∀ᵐ x ∂ν.restrict s, ‖f x‖ ≤ K := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact (Real.norm_eq_abs _).trans_le (hb x hx)
  have h := norm_integral_le_of_norm_le_const hb'
  rwa [Real.norm_eq_abs,measureReal_restrict_apply_univ] at h

theorem integrableOn_before_of_abs_bound {ν : Measure Level} [IsFiniteMeasure ν]
    {b : Set Level} (hb : MeasurableSet b) {f : Level → Level → ℝ}
    (hf : Measurable (fun z : Level × Level => f z.1 z.2)) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ q ∈ b, ∀ p < q, |f q p| ≤ K) :
    IntegrableOn (fun q => ∫ p in Iio q, f q p ∂ν) b ν := by
  refine integrableOn_of_abs_bound (K:=K*ν.real univ) hb (measure_before_measurable ν id measurable_id _ hf) ?_
  intro q hq
  exact (absolute_setIntegral_of_bound (ν:=ν) measurableSet_Iio (fun p hp => hF q hq p hp)).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hK)

theorem integrableOn_after_of_abs_bound {ν : Measure Level} [IsFiniteMeasure ν]
    {b : Set Level} (hb : MeasurableSet b) {f : Level → Level → ℝ}
    (hf : Measurable (fun z : Level × Level => f z.1 z.2)) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ p ∈ b, ∀ q > p, |f p q| ≤ K) :
    IntegrableOn (fun p => ∫ q in Ioi p, f p q ∂ν) b ν := by
  refine integrableOn_of_abs_bound (K:=K*ν.real univ) hb (measure_tail_measurable ν id measurable_id _ hf) ?_
  intro p hp
  exact (absolute_setIntegral_of_bound (ν:=ν) measurableSet_Ioi (fun q hq => hF p hp q hq)).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hK)

theorem ordered_setIntegral_mono {ν : Measure Level} [IsFiniteMeasure ν] {b : Set Level}
    (hb : MeasurableSet b) {f g : Level → Level → ℝ}
    (hFi : IntegrableOn (fun q => ∫ p in Iio q, f q p ∂ν) b ν)
    (hGi : IntegrableOn (fun q => ∫ p in Iio q, g q p ∂ν) b ν)
    (hF : ∀ q ∈ b, IntegrableOn (f q) (Iio q) ν)
    (hG : ∀ q ∈ b, IntegrableOn (g q) (Iio q) ν)
    (hle : ∀ q ∈ b, ∀ p < q, f q p ≤ g q p) :
    (∫ q in b, ∫ p in Iio q, f q p ∂ν ∂ν) ≤ ∫ q in b, ∫ p in Iio q, g q p ∂ν ∂ν :=
  setIntegral_mono_on hFi hGi hb (fun q hq =>
    setIntegral_mono_on (hF q hq) (hG q hq) measurableSet_Iio (fun p hp => hle q hq p hp))

theorem ordered_three_swap {ν : Measure Level} [IsFiniteMeasure ν]
    (q : Level) {f : Level → Level → ℝ}
    (hf : Measurable (fun z : Level × Level => f z.1 z.2)) {K : ℝ}
    (hF : ∀ p < q, ∀ u > q, |f p u| ≤ K) :
    (∫ p in Iio q, ∫ u in Ioi q, f p u ∂ν ∂ν) =
      ∫ u in Ioi q, ∫ p in Iio q, f p u ∂ν ∂ν := by
  let before := ν.restrict (Iio q)
  let after := ν.restrict (Ioi q)
  have hE : ∀ᵐ z ∂before.prod after, z.1 ∈ Iio q ∧ z.2 ∈ Ioi q := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Iio.prod measurableSet_Ioi)).mpr
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_Iio : MeasurableSet (Iio q))] with p hp
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_Ioi : MeasurableSet (Ioi q))] with u hu
    exact ⟨hp,hu⟩
  have hi : Integrable (fun z : Level × Level => f z.1 z.2) (before.prod after) := by
    apply Integrable.of_bound hf.aestronglyMeasurable K
    filter_upwards [hE] with z hz
    exact (Real.norm_eq_abs _).trans_le (hF z.1 hz.1 z.2 hz.2)
  exact integral_integral_swap hi

theorem ordered_three_integrable {ν : Measure Level} [IsFiniteMeasure ν] {b : Set Level}
    (hb : MeasurableSet b) {f : Level → Level → Level → ℝ}
    (hf : Measurable (fun z : (Level × Level) × Level => f z.1.1 z.1.2 z.2)) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ q ∈ b, ∀ p < q, ∀ u > q, |f q p u| ≤ K) :
    (∀ q ∈ b, IntegrableOn (fun p => ∫ u in Ioi q, f q p u ∂ν) (Iio q) ν) ∧
    IntegrableOn (fun q => ∫ p in Iio q, ∫ u in Ioi q, f q p u ∂ν ∂ν) b ν := by
  let F := fun q p : Level => ∫ u in Ioi q, f q p u ∂ν
  have hfm : Measurable (fun z : Level × Level => F z.1 z.2) :=
    measure_tail_measurable ν Prod.fst measurable_fst _ hf
  have hFb (q : Level) (hq : q ∈ b) (p : Level) (hp : p < q) : |F q p| ≤ K*ν.real univ :=
    (absolute_setIntegral_of_bound (ν:=ν) measurableSet_Ioi (fun u hu => hF q hq p hp u hu)).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hK)
  exact ⟨fun q hq => integrableOn_of_abs_bound measurableSet_Iio (measurable_tail_section hfm q) (hFb q hq),
    integrableOn_before_of_abs_bound hb hfm (mul_nonneg hK measureReal_nonneg) hFb⟩

theorem ordered_three_integral_le {ν : Measure Level} [IsFiniteMeasure ν] {b : Set Level}
    (hb : MeasurableSet b) {f g : Level → Level → Level → ℝ}
    (hf : Measurable (fun z : (Level × Level) × Level => f z.1.1 z.1.2 z.2))
    (hg : Measurable (fun z : (Level × Level) × Level => g z.1.1 z.1.2 z.2)) {K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hF : ∀ q ∈ b, ∀ p < q, ∀ u > q, |f q p u| ≤ K)
    (hG : ∀ q ∈ b, ∀ p < q, ∀ u > q, |g q p u| ≤ L)
    (hLe : ∀ q ∈ b, ∀ p < q, ∀ u > q, f q p u ≤ g q p u) :
    (∫ q in b, ∫ p in Iio q, ∫ u in Ioi q, f q p u ∂ν ∂ν ∂ν) ≤
      ∫ q in b, ∫ u in Ioi q, ∫ p in Iio q, g q p u ∂ν ∂ν ∂ν := by
  obtain ⟨hFi,hFI⟩ := ordered_three_integrable (ν:=ν) hb hf hK hF
  obtain ⟨hGi,hGI⟩ := ordered_three_integrable (ν:=ν) hb hg hL hG
  have hE : (∫ q in b, ∫ p in Iio q, ∫ u in Ioi q, g q p u ∂ν ∂ν ∂ν) =
      ∫ q in b, ∫ u in Ioi q, ∫ p in Iio q, g q p u ∂ν ∂ν ∂ν := by
    apply setIntegral_congr_fun hb
    intro q hq
    have hT : Measurable (fun z : Level × Level => ((q,z.1),z.2)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact ordered_three_swap (ν:=ν) q (hg.comp hT) (hG q hq)
  rw [← hE]
  refine ordered_setIntegral_mono hb hFI hGI hFi hGi fun q hq p hp => ?_
  exact setIntegral_mono_on
    (integrableOn_of_abs_bound measurableSet_Ioi (measurable_tail_section hf (q,p)) (hF q hq p hp))
    (integrableOn_of_abs_bound measurableSet_Ioi (measurable_tail_section hg (q,p)) (hG q hq p hp))
    measurableSet_Ioi (hLe q hq p hp)

end
end SKSharp.Thermal
