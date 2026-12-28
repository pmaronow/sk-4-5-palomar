module
public import EnergyRankCost
public import EnergyThermalConditional
public import ShortThermalTrace

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

theorem physicalThermalSquare_measurable (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) : Measurable (physicalThermalSquare D) := by
  rw [funext ((native.thermal.1 D hN hρ).2)]
  exact (Thermal.meanCovarianceSquare_measurable D hN hρ).add
    ((Thermal.native_longitudinal_continuous D hN hρ).measurable.const_mul 2)

theorem physicalThermalSquare_mem (D : Trial) (q : Level) : physicalThermalSquare D q ∈ Icc (0:ℝ) 4 := by
  have : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  refine ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  have hV (z : Sample D × (Configuration D.N × Configuration D.N)) :
      |QuantitativePaper.overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1| ≤ 2 := by
    have hs := Path.selfOverlap_eq_normSq D q (show Path.Point D from z.1)
    have hx := Path.meanNorm D q (show Path.Point D from z.1)
    rw [hs]
    have h := abs_sub (QuantitativePaper.overlap D.N z.2.1 z.2.2) (‖Path.x D q z.1‖^2)
    have hX : |‖Path.x D q z.1‖^2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (one_pow _)
    exact h.trans ((add_le_add (abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2) hX).trans_eq (by norm_num))
  unfold physicalThermalSquare
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const 4) (.of_forall fun z => ?_)).trans_eq (by simp)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hV z) 2).trans_eq (by norm_num)

theorem physicalThermalSquare_integrable (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (ν : Measure Level) [IsFiniteMeasure ν] :
    Integrable (physicalThermalSquare D) ν := by
  refine Integrable.of_bound (physicalThermalSquare_measurable D hN hρ).aestronglyMeasurable 4 (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (physicalThermalSquare_mem D q).1]
  exact (physicalThermalSquare_mem D q).2

theorem freeRank_sublevel_mass (D : Trial) (u : ℝ) :
    (freeMeasure D).real {q : Level | cdf D q ≤ u} ≤ max 0 (u-D.s) := by
  let Q := freeQuantile D
  let η := freeRanks D.s
  let E := {q : Level | cdf D q ≤ u}
  have hQ : Measurable Q := parisiFreeQuantile_measurable _ _
  have hE : MeasurableSet E := measurableSet_le
    ((Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe) measurable_const
  have hmap : η.map Q = freeMeasure D := parisiFreeQuantile_printed_open_map _ _
  have hs := D.floorRange.1
  have hs₁ : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
  have hS : (Q ⁻¹' E) ∩ Ioo (0:ℝ) (1-D.s) ⊆ Ioc (0:ℝ) (max 0 (u-D.s)) := by
    intro w hw
    have hc := parisiFreeQuantile_printed_cumulative D.profile.val D.s ⟨hs.le,hs₁⟩ hw.2
    change D.s+w ≤ cdf D (Q w) at hc
    have hU : cdf D (Q w) ≤ u := hw.1
    exact ⟨hw.2.1,(show w ≤ u-D.s by linarith only [hc,hU]).trans (le_max_right _ _)⟩
  change (freeMeasure D).real E ≤ _
  rw [← hmap,Measure.real,Measure.map_apply hQ hE]
  unfold η freeRanks
  rw [Measure.restrict_apply (hQ hE)]
  exact (measureReal_mono (μ:=volume) hS (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).trans_eq
    (by rw [Real.volume_real_Ioc_of_le (le_max_left _ _),sub_zero])

theorem sqrtThermal_rank_cover {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {ν : Measure Level} (hν : ν ≤ freeMeasure D)
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i)
    (hcover : ∀ᵐ q : Level ∂ν, ∃ i ∈ s, a i ≤ cdf D q ∧ cdf D q ≤ 2*a i)
    {B : ℝ} (hB : 0 ≤ B)
    (hThermal : ∀ i ∈ s, (∫ q in {q : Level | a i ≤ cdf D q}, physicalThermalSquare D q ∂freeMeasure D) ≤ B/a i) :
    (∫ q, Real.sqrt (physicalThermalSquare D q) ∂ν) ≤ (s.card:ℝ)*Real.sqrt (2*B) := by
  have : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
  have hC : Measurable (fun q : Level => cdf D q) := (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  let E (i : ι) := {q : Level | a i ≤ cdf D q ∧ cdf D q ≤ 2*a i}
  refine sqrtCost_of_cover (physicalThermalSquare_integrable D hN hρ ν) (.of_forall fun q => (physicalThermalSquare_mem D q).1)
    s E (fun i _ => (measurableSet_le measurable_const hC).inter (measurableSet_le hC measurable_const))
    hcover (fun i => 2*a i) (mul_nonneg (by norm_num) hB) (fun i hi => mul_pos (by norm_num) (ha i hi)) ?_ ?_
  · intro i hi
    have hM : ν.real (E i) ≤ (freeMeasure D).real (E i) := ENNReal.toReal_mono (measure_ne_top _ _) (hν _)
    have hS := measureReal_mono (μ:=freeMeasure D) (show E i ⊆ {q | cdf D q ≤ 2*a i} from fun _ h => h.2)
    refine hM.trans (hS.trans ((freeRank_sublevel_mass D (2*a i)).trans (max_le ?_ ?_)))
    · positivity [ha i hi]
    · exact sub_le_self _ D.floorRange.1.le
  · intro i hi
    have hR : ν.restrict (E i) ≤ (freeMeasure D).restrict {q : Level | a i ≤ cdf D q} :=
      Measure.restrict_mono (fun _ h => h.1) hν
    have h := integral_mono_measure hR (.of_forall fun q => (physicalThermalSquare_mem D q).1)
      (physicalThermalSquare_integrable D hN hρ _).integrableOn
    refine h.trans ((hThermal i hi).trans_eq ?_)
    field_simp [(ha i hi).ne']

end
end SKSharp.Energy
