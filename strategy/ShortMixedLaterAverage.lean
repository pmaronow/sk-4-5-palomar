module
public import ShortMixedFluctuation
public import ShortThermalLater
public import EnergyPhysicalWeak
public import ShortMixedProductMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology ENNReal

namespace SKSharp.Moving
noncomputable section

open SKSharp.Path SKSharp.Energy

set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

variable {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν]

def signedConditionalOverlap (D : Trial) (ν : Measure Level) (f : Level → ℝ) (ω : Sample D) : ℝ :=
  ∫ q, f q*fluctuation D q ω ∂ν

theorem fluctuation_measurable_physical (hN : 2≤D.N) (ht : 0<D.ρ) :
    Measurable (fun z : Level × Sample D => fluctuation D z.1 z.2) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro ω
    exact centeredSelf_cont D hN ht ω
  · intro q
    exact (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).sub measurable_const

theorem signedConditionalOverlap_measurable (hN : 2≤D.N) (ht : 0<D.ρ)
    {f : Level → ℝ} (hf : Measurable f) : Measurable (signedConditionalOverlap D ν f) := by
  have h : Measurable (fun z : Level × Sample D => f z.1*fluctuation D z.1 z.2) :=
    (hf.comp measurable_fst).mul (fluctuation_measurable_physical hN ht)
  exact h.stronglyMeasurable.integral_prod_left'.measurable

theorem signedConditionalOverlap_bound {f : Level → ℝ} {K : ℝ} (hF : ∀ q,|f q|≤K) (ω : Point D) :
    ‖signedConditionalOverlap D ν f ω‖≤K*ν.real univ := by
  have h : ∀ᵐ q ∂ν, ‖f q * fluctuation D q ω‖ ≤ K := .of_forall fun q => by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (fluctuation_bound D q ω) (abs_nonneg (f q))).trans_eq (mul_one _) |>.trans (hF q)
  exact norm_integral_le_of_norm_le_const h

theorem signedConditionalOverlap_mem (hN : 2≤D.N) (ht : 0<D.ρ)
    {f : Level → ℝ} (hf : Measurable f) {K : ℝ} (hF : ∀ q,|f q|≤K) :
    MemLp (signedConditionalOverlap D ν f) ⊤ (physicalLaw D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact MemLp.of_bound (signedConditionalOverlap_measurable hN ht hf).aestronglyMeasurable _
    (.of_forall (signedConditionalOverlap_bound hF))

theorem signedConditionalOverlap_sq_physical (hN : 2≤D.N) (ht : 0<D.ρ)
    (hν : ν≤freeMeasure D) {f : Level → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0≤K) (hF : ∀ q,|f q|≤K) :
    (∫ ω, (signedConditionalOverlap D ν f ω)^2 ∂physicalLaw D) ≤
      4*K^2*(16*(∫ q,meanEnergy D q ∂ν)+8*(∫ q,longitudinal D q ∂ν)) := by
  rw [←integral_measure_completion (physicalLaw D) _ ((signedConditionalOverlap_measurable hN ht hf).pow_const 2)]
  exact fluctuation_signed_square hN ht hν hf hK hF

theorem signedConditionalOverlap_pair_price {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {path : Ω → Sample D} (hp : MeasurePreserving path P (physicalLaw D))
    (hN : 2≤D.N) (ht : 0<D.ρ) (hν : ν≤freeMeasure D) {f : Level → ℝ} (hf : Measurable f)
    {K : ℝ} (hK : 0≤K) (hF : ∀ q,|f q|≤K) {Z : Ω → ℝ} (hZ₂ : MemLp Z 2 P)
    (hjoint : Integrable (fun z : Level×Ω => Z z.2*(f z.1*fluctuation D z.1 (path z.2))) (ν.prod P)) :
    |∫ q, f q*(∫ ω,Z ω*fluctuation D q (path ω) ∂P) ∂ν| ≤
      (2*K)*Real.sqrt (∫ ω,Z ω^2 ∂P)*Real.sqrt (16*(∫ q,meanEnergy D q ∂ν)+8*(∫ q,longitudinal D q ∂ν)) := by
  rw [Heat.integral_weighted_pair_swap f Z (fun q ω => fluctuation D q (path ω)) hjoint]
  change |∫ ω,Z ω*signedConditionalOverlap D ν f (path ω) ∂P|≤_
  have hY := (signedConditionalOverlap_mem (ν:=ν) hN ht hf hF).comp_measurePreserving hp
  refine (Thermal.abs_product_integral hZ₂ (hY.mono_exponent le_top)).trans ?_
  have he : (∫ ω,(signedConditionalOverlap D ν f ∘ path) ω^2 ∂P)=
      ∫ ω,signedConditionalOverlap D ν f ω^2 ∂physicalLaw D := by
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
      ((signedConditionalOverlap_measurable hN ht hf).pow_const 2).aestronglyMeasurable]
    rfl
  rw [he]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (signedConditionalOverlap_sq_physical hN ht hν hf hK hF))
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [show 4*K^2=(2*K)^2 by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (by norm_num) hK)]
  ring

end
end SKSharp.Moving
