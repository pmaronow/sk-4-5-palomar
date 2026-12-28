module
public import EnergyThermalWeightedLater
public import EnergyThermalMovement

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

theorem thermal_planted_eq_Y (D : Trial) (q : Level) (ω : Path.Point D) :
    planted D q ω = Path.Y D q ω := by
  rw [Path.Y_eq]
  rfl

theorem freeTail_eq_cutoffTail (D : Trial) {v : ℝ} {t : Level} (ht : t ∈ cutoffBand v) :
    ((freeMeasure D).restrict (cutoffBand v)).restrict (Ioc t 1) = (freeMeasure D).restrict (Ioi t) := by
  rw [Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  ext q
  constructor
  · exact fun h => h.1.1
  · intro hq
    exact ⟨⟨hq,q.property.2⟩,(show v ≤ (t:ℝ) from ht).trans hq.le⟩

theorem weightedLaterPlant_read (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) {H : Sample D → ℝ} (hH : MemLp (fun z : Path.Point D => H z) ⊤ (Path.law D))
    {v B : ℝ} (hp : p ∈ cutoffBand v) {L : StieltjesFunction Level}
    (ha : Moving.Change L B (fun q => laterScalarWeight D (thermalBeta D) p (max p q))) :
    weightedLaterPlant D p H =
      ∫ ω, H ω*longitudinalResidual D p ω*
        Moving.later ((freeMeasure D).restrict (cutoffBand v)) (Path.Y D)
          (fun q => laterScalarWeight D (thermalBeta D) p (max p q)) p 1 ω ∂Path.law D := by
  let a := fun q : Level => laterScalarWeight D (thermalBeta D) p (max p q)
  let G := fun ω : Path.Point D => H ω*longitudinalResidual D p ω
  have hG : Integrable G (Path.law D) := (hH.fun_mul (directionMemLp hN ht p p ⊤)).integrable le_top
  have hEq : weightedLaterPlant D p H =
      ∫ q in Ioi p, a q*(∫ ω, G ω*planted D q ω ∂Path.law D) ∂freeMeasure D := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    simp only [a,G,weightedLaterCov,weightedPathPair,max_eq_right (show p ≤ q from hq.le)]
  rw [hEq,plantedPairing_tail_eq D hN ht ha.measurable ha.pos ha.size hG]
  apply integral_congr_ae
  filter_upwards with ω
  congr 1
  unfold Moving.later
  rw [freeTail_eq_cutoffTail D hp]
  unfold weightedPlantedScore
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : q ∈ Ioi p
  · rw [indicator_of_mem hq,indicator_of_mem hq,Path.Y_eq]
  · rw [indicator_of_notMem hq,indicator_of_notMem hq,zero_mul]

theorem weightedLaterTwig_inner_read (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p t : Level} (hpt : p ≤ t) {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H)
    {K : ℝ} (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ K)
    {v B : ℝ} (htv : t ∈ cutoffBand v) {L : StieltjesFunction Level}
    (ha : Moving.Change L B (fun q => twigScalarWeight D (thermalBeta D) p t (max t q))) :
    (∫ q in Ioi t, twigScalarWeight D (thermalBeta D) p t q*prefixTwig D p t q H ∂freeMeasure D) =
      ∫ ω, H ω*(Path.law D)[longitudinalResidual D p|Path.past D t] ω*
        Moving.later ((freeMeasure D).restrict (cutoffBand v)) (Path.Y D)
          (fun q => twigScalarWeight D (thermalBeta D) p t (max t q)) t 1 ω ∂Path.law D := by
  let a := fun q : Level => twigScalarWeight D (thermalBeta D) p t (max t q)
  let F := (Path.law D)[longitudinalResidual D p|Path.past D t]
  let G := fun ω : Path.Point D => H ω*F ω
  have hp := (rawPrefixWeight_memLp D hN ht hH hHb).1
  have hF : MemLp F ⊤ (Path.law D) := (directionMemLp hN ht p p ⊤).condExp le_top
  have hG : Integrable G (Path.law D) := (hp.fun_mul hF).integrable le_top
  have hEq :
      (∫ q in Ioi t, twigScalarWeight D (thermalBeta D) p t q*prefixTwig D p t q H ∂freeMeasure D) =
      ∫ q in Ioi t, a q*(∫ ω, G ω*planted D q ω ∂Path.law D) ∂freeMeasure D := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    simp only [prefixTwig_projected D hN ht hpt hq.le hH hHb,a,G,F,max_eq_right (show t ≤ q from hq.le)]
  rw [hEq,plantedPairing_tail_eq D hN ht ha.measurable ha.pos ha.size hG]
  apply integral_congr_ae
  filter_upwards with ω
  congr 1
  unfold Moving.later
  rw [freeTail_eq_cutoffTail D htv]
  unfold weightedPlantedScore
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : q ∈ Ioi t
  · rw [indicator_of_mem hq,indicator_of_mem hq,Path.Y_eq]
  · rw [indicator_of_notMem hq,indicator_of_notMem hq,zero_mul]

end
end SKSharp.Energy
