module
public import ShortThermalBranchRead

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

private instance : IsFiniteMeasure (freeMeasure D) :=
  parisiFreeMeasure_finite D.profile.val D.s

def laterTwig (p t q : Level) : ℝ :=
  ∫ ω, (Path.law D)[longitudinalResidual D p | Path.past D t] ω * planted D q ω ∂Path.law D

theorem plantedPairing_tail_eq (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {r : Level}
    {f : Level → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ q, |f q| ≤ K)
    {Z : Path.Point D → ℝ} (hZ : Integrable Z (Path.law D)) :
    (∫ q in Ioi r, f q * (∫ ω, Z ω * planted D q ω ∂Path.law D) ∂freeMeasure D) =
      ∫ ω, Z ω * weightedPlantedScore D ((Ioi r).indicator f) ω ∂Path.law D := by
  let e := (Ioi r).indicator f
  have hem : Measurable e := hf.indicator measurableSet_Ioi
  have heb (q : Level) : |e q| ≤ K := by
    by_cases hq : q ∈ Ioi r
    · simpa only [e, indicator_of_mem hq] using hb q
    · simpa only [e, indicator_of_notMem hq, abs_zero] using hK
  rw [← integrate_planted_pairing D hN ht hem hK heb hZ, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : q ∈ Ioi r <;> simp [e, hq]

theorem laterCovariance_tail_price (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v : ℝ} {p : Level} (hp : p ∈ cutoffBand v)
    {f : Level → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ q, |f q| ≤ K) :
    |∫ q in Ioi p, f q * laterCovariance D p q ∂freeMeasure D| ≤
      2*K*√(longitudinal D p)*√(bandScoreEnergy D v) := by
  let e := (Ioi p).indicator f
  have hem : Measurable e := hf.indicator measurableSet_Ioi
  have heb (q : Level) : |e q| ≤ K := by
    by_cases hq : q ∈ Ioi p
    · simpa only [e, indicator_of_mem hq] using hb q
    · simpa only [e, indicator_of_notMem hq, abs_zero] using hK
  have he0 (q : Level) (hq : q ∉ cutoffBand v) : e q = 0 := by
    refine indicator_of_notMem ?_ _
    exact fun (h : q ∈ Ioi p) => hq ((show v ≤ (p:ℝ) from hp).trans h.le)
  change |∫ q in Ioi p, f q * (∫ ω, longitudinalResidual D p ω * planted D q ω ∂Path.law D)
    ∂freeMeasure D| ≤ _
  rw [plantedPairing_tail_eq D hN ht hf hK hb ((directionMemLp hN ht p p 2).integrable (by norm_num))]
  exact plantedPairing_longitudinal_bound D hN ht hem hK heb he0 p

theorem laterTwig_tail_price (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v : ℝ} {p t : Level} (hpt : p ≤ t) (hp : p ∈ cutoffBand v)
    {f : Level → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ q, |f q| ≤ K) :
    |∫ q in Ioi t, f q * laterTwig D p t q ∂freeMeasure D| ≤
      2*K*√(longitudinal D p)*√(bandScoreEnergy D v) := by
  let e := (Ioi t).indicator f
  have hem : Measurable e := hf.indicator measurableSet_Ioi
  have heb (q : Level) : |e q| ≤ K := by
    by_cases hq : q ∈ Ioi t
    · simpa only [e, indicator_of_mem hq] using hb q
    · simpa only [e, indicator_of_notMem hq, abs_zero] using hK
  have he0 (q : Level) (hq : q ∉ cutoffBand v) : e q = 0 := by
    refine indicator_of_notMem ?_ _
    exact fun (h : q ∈ Ioi t) => hq ((show v ≤ (p:ℝ) from hp).trans (hpt.trans h.le))
  have hZ := (directionMemLp hN ht p p 2).condExp (m := Path.past D t) (by norm_num)
  unfold laterTwig
  rw [plantedPairing_tail_eq D hN ht hf hK hb (hZ.integrable (by norm_num))]
  exact plantedPairing_projection_bound D hN ht hem hK heb he0 hpt

theorem laterRows_price (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v : ℝ} {p : Level} (hp : p ∈ cutoffBand v)
    {f : Level → ℝ} (hf : Measurable f) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hb₁ : ∀ q, |f q| ≤ K₁)
    {k : Level → Level → ℝ} (hk : ∀ t, Measurable (k t))
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂) (hb₂ : ∀ t q, |k t q| ≤ K₂) :
    |(∫ q in Ioi p, f q * laterCovariance D p q ∂freeMeasure D) +
      (1/2:ℝ)*(∫ t in Ioi p, ∫ q in Ioi t, k t q * laterTwig D p t q ∂freeMeasure D ∂freeMeasure D)| ≤
      (2*K₁+K₂*(freeMeasure D).real (Ioi p))*√(longitudinal D p)*√(bandScoreEnergy D v) := by
  let R := √(longitudinal D p)*√(bandScoreEnergy D v)
  let W := fun t => ∫ q in Ioi t, k t q * laterTwig D p t q ∂freeMeasure D
  have h1 := laterCovariance_tail_price D hN ht hp hf hK₁ hb₁
  have h2 : |∫ t in Ioi p, W t ∂freeMeasure D| ≤ 2*K₂*R*(freeMeasure D).real (Ioi p) := by
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ _ in Ioi p, 2*K₂*R ∂freeMeasure D :=
        setIntegral_mono_of_nonneg (fun _ _ => abs_nonneg _)
          (fun t ht' => (laterTwig_tail_price D hN ht ht'.le hp (hk t) hK₂ (hb₂ t)).trans_eq (by
            unfold R; ring)) (integrable_const _)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  exact (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_eq (by unfold R; ring)

end
end SKSharp.Thermal
