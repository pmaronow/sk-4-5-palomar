module
public import EnergyThermalMovement
public import EnergyThermalCutObservable

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Moving
noncomputable section

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

theorem Control.cutIic_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure Level} [IsFiniteMeasure ν] {Y : Level → Ω → ℝ} {Q : Level → ℝ}
    (d : Control P ν Y Q) :
    Measurable (fun z : Level × Ω => cut ν Y (Iic z.1) z.2) := by
  let E : Set ((Level × Ω) × Level) := {z | z.2 ≤ z.1.1}
  let F : (Level × Ω) × Level → ℝ := fun z => Y z.2 z.1.2
  have hM : Measurable F := d.measurable.comp (measurable_snd.prodMk measurable_fst.snd)
  have hE : MeasurableSet E := measurableSet_le measurable_snd measurable_fst.fst
  have hG := (hM.indicator hE).stronglyMeasurable.integral_prod_right' (ν:=ν)
  have he (z : Level × Ω) : cut ν Y (Iic z.1) z.2 = ∫ u, E.indicator F (z,u) ∂ν := by
    unfold cut
    rw [← integral_indicator measurableSet_Iic]
    rfl
  simp_rw [he]
  exact hG.measurable

theorem Control.total_fixedRight_measurable {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν]
    {Y : Level → Path.Point D → ℝ} {Q : Level → ℝ} (d : Control (Path.law D) ν Y Q)
    (L : StieltjesFunction Level) (b : Level) :
    Measurable (fun z : Level × Path.Point D => total ν L Y z.1 b z.2) := by
  have h₁ := d.cutIic_measurable.abs
  have h₂ : Measurable (fun z : Level × Path.Point D => |cut ν Y (Iic b) z.2|) :=
    ((d.meas (Iic b)).comp measurable_snd).abs
  have h₃ : Measurable (fun z : Level × Path.Point D => 2*variationValue ν L Y z.2) :=
    ((d.variation_meas L).comp measurable_snd).const_mul 2
  exact (h₁.add h₂).add h₃

theorem Control.total_abs_le {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν]
    {Y : Level → Path.Point D → ℝ} {Q : Level → ℝ} (d : Control (Path.law D) ν Y Q)
    {L : StieltjesFunction Level} (hL : L.measure.real univ ≤ 1) (a b : Level) (ω : Path.Point D) :
    |total ν L Y a b ω| ≤ 16 := by
  have he : 0 ≤ total ν L Y a b ω := envelope_nonneg L ν _ a b
  rw [abs_of_nonneg he]
  change |cut ν Y (Iic a) ω|+|cut ν Y (Iic b) ω|+2*variationValue ν L Y ω ≤ 16
  linarith only [d.cut_bound (Iic a) ω,d.cut_bound (Iic b) ω,(le_abs_self _).trans (d.variation_bound hL ω)]

theorem Control.total_mean_le {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν]
    {Y : Level → Path.Point D → ℝ} {Q : Level → ℝ} (d : Control (Path.law D) ν Y Q)
    {L : StieltjesFunction Level} (hL : L.measure.real univ ≤ 1) (a b : Level) :
    (∫ ω, total ν L Y a b ω^2 ∂Path.law D) ≤ 24*(∫ q, Q q ∂ν) := by
  have h := d.total_step hL a b (F:=fun _ => 1) (memLp_const _) (.of_forall fun _ => zero_le_one)
  simp only [one_mul] at h
  linarith only [h,d.cut_energy (Iic a),d.cut_energy (Iic b),d.variation_energy hL]

theorem Control.total_mean_average_le {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν]
    {Y : Level → Path.Point D → ℝ} {Q : Level → ℝ} (d : Control (Path.law D) ν Y Q)
    {L : StieltjesFunction Level} (hL : L.measure.real univ ≤ 1) (b : Level)
    (η : Measure Level) [IsFiniteMeasure η] (hη : η.real univ ≤ 1) :
    (∫ t, ∫ ω, total ν L Y t b ω^2 ∂Path.law D ∂η) ≤ 24*(∫ q, Q q ∂ν) := by
  have hQ : 0 ≤ ∫ q, Q q ∂ν := integral_nonneg d.nonneg
  have h := integral_mono_of_nonneg (μ:=η)
    (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg (total ν L Y _ b _))
    (integrable_const (24*(∫ q, Q q ∂ν))) (.of_forall fun t => d.total_mean_le hL t b)
  rw [integral_const,smul_eq_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hη (by positivity)).trans_eq (one_mul _))

end
end SKSharp.Moving
