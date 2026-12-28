module
public import HeatCubicMovingArm
public import HeatCubicCrossPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal Topology

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine

variable {X : Type} (D : Trial)

theorem movingArm_energy_integrable (T : CompactTree X) (F : ForkChild D T → ℝ)
    {u : Level} (W : Sample D → ℝ) (hW : StronglyMeasurable[brownianPast D u] W)
    (hWb : MemLp W ⊤ (physicalLaw D)) (hW₀ : 0 ≤ᵐ[physicalLaw D] W)
    {s h : ℝ} (hh : 0≤h) {χ : Measure ℝ} [IsFiniteMeasure χ]
    (hSupport : ∀ᵐ x ∂χ, u≤level (x+s) ∧
      clockOrdered (level (x+s)) (shapeOf T).1 (shapeOf T).2 ∧
      clockOrdered (level (x+s+h)) (shapeOf T).1 (shapeOf T).2) :
    Integrable (fun x => armEnergy D W T F (level (x+s)) (level (x+s+h))) χ := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let M (v : ℝ) := brownianPast D (max u (level v))
  have hM (v : ℝ) : M v ≤ (Prod.instMeasurableSpace : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
  have hMono : Monotone M := fun _ _ hv => vectorSpinPast_mono (max_le_max le_rfl (level_mono hv))
  have hMW (v : ℝ) : StronglyMeasurable[M v] W := hW.mono (vectorSpinPast_mono (le_max_left _ _))
  let Pterm := armTerminal D (shapeOf T).1 (shapeOf T).2 F
  have hTerm : MemLp Pterm ⊤ P := armTerminal_memLp D _ _ _
  let J := projectionEnergy P M Pterm W
  have hJ := projectionEnergy_mono M hM hMono hTerm hMW hWb hW₀
  have hJ₀ := projectionEnergy_nonneg M Pterm hW₀
  have hJ₁ := projectionEnergy_le M hM hTerm hMW hWb hW₀
  have hInt : Integrable (fun x => J (x+s+h)-J (x+s)) χ := by
    have hMeas : Measurable (fun x => J (x+s+h)-J (x+s)) :=
      (hJ.measurable.comp ((measurable_id.add_const s).add_const h)).sub
        (hJ.measurable.comp (measurable_id.add_const s))
    apply Integrable.of_bound hMeas.aestronglyMeasurable (∫ ω,W ω*(Pterm ω)^2 ∂P)
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hJ (le_add_of_nonneg_right hh)))]
    exact (sub_le_self _ (hJ₀ (x+s))).trans (hJ₁ (x+s+h))
  refine hInt.congr ?_
  filter_upwards [hSupport] with x hx
  have hx' : u≤level (x+s+h) := hx.1.trans (level_mono (le_add_of_nonneg_right hh))
  have hEq : M (x+s)=brownianPast D (level (x+s)) := by unfold M; rw [max_eq_right hx.1]
  have hEq' : M (x+s+h)=brownianPast D (level (x+s+h)) := by unfold M; rw [max_eq_right hx']
  change J (x+s+h)-J (x+s)=_
  rw [←projectionEnergy_increment M hM hMono hTerm hMW hWb (le_add_of_nonneg_right hh),hEq,hEq']
  obtain ⟨C,hC⟩ := (finite_range (fun z : ForkChild D T => ‖F z‖)).bddAbove
  have hbF (z : ForkChild D T) : ‖F z‖ ≤ C := hC (mem_range_self z)
  have hp := armProjection_condExp D (level (x+s)) _ _ hx.2.1 F hbF
  have hq := armProjection_condExp D (level (x+s+h)) _ _ hx.2.2 F hbF
  apply integral_congr_ae
  filter_upwards [hp,hq] with ω hP hQ
  rw [hP,hQ]

end
end SKSharp.Heat.Cubic
