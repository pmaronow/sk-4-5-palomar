module
public import HeatShiftOccupation

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal Topology

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Moving SKSharp.Heat.Placement

variable {X Z : Type} [MeasurableSpace Z] (D : Trial)

set_option maxHeartbeats 1550000 in
theorem armEnergy_shift (T : CompactTree X) (F : ForkChild D T → ℝ)
    {u v : Level} (huv : u≤v) (hv : clockOrdered v (shapeOf T).1 (shapeOf T).2)
    (W : Sample D → ℝ) (hW : StronglyMeasurable[brownianPast D u] W)
    (hWb : MemLp W ⊤ (physicalLaw D)) (hW₀ : 0 ≤ᵐ[physicalLaw D] W)
    (χ : Measure Z) [IsFiniteMeasure χ] (lo hi a b : Z→Level) (ha : Measurable a) (hb : Measurable b)
    {e : ℝ} (hOcc : ∀ q,χ.real {z | q∈Icc (lo z) (hi z)}≤e)
    (hDom : ∀ᵐ z ∂χ,lo z≤a z ∧ a z≤b z ∧ b z≤hi z)
    (hSupport : ∀ᵐ z ∂χ,u≤a z ∧ clockOrdered (a z) (shapeOf T).1 (shapeOf T).2 ∧
      clockOrdered (b z) (shapeOf T).1 (shapeOf T).2) :
    Majorant χ (fun z => armEnergy D W T F (a z) (b z))
      (e*(∫ ω,W ω*compactArm D v T (fun z => F z^2) ω ∂physicalLaw D)) := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let M (v : Level) := brownianPast D (max u v)
  have hM (v : Level) : M v ≤ (Prod.instMeasurableSpace : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
  have hMono : Monotone M := fun _ _ hv => vectorSpinPast_mono (max_le_max le_rfl hv)
  have hMW (v : Level) : StronglyMeasurable[M v] W := hW.mono (vectorSpinPast_mono (le_max_left _ _))
  let V := armTerminal D (shapeOf T).1 (shapeOf T).2 F
  have hTerm : MemLp V ⊤ P := armTerminal_memLp D _ _ _
  let C := ∫ ω,W ω*V ω^2 ∂P
  let E := projectionEnergy P M V W
  have hE : Monotone E := projectionEnergy_mono M hM hMono hTerm hMW hWb hW₀
  have hE₀ (x : Level) : 0≤E x := projectionEnergy_nonneg M V hW₀ x
  have hE₁ (x : Level) : E x≤C := projectionEnergy_le M hM hTerm hMW hWb hW₀ x
  let f (z : Z) := E (b z)-E (a z)
  have hI : Integrable f χ := Integrable.of_bound
    ((hE.measurable.comp hb).sub (hE.measurable.comp ha)).aestronglyMeasurable C
    (hDom.mono fun z hz => by
      change ‖E (b z)-E (a z)‖≤C
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hE hz.2.1))]
      exact (sub_le_self _ (hE₀ _)).trans (hE₁ _))
  refine ⟨f,hI,?_,?_⟩
  · have h := occupied_monotone_increment χ lo hi a b ha hb hDom hOcc E hE hE₀ hE₁
    exact h.trans (mul_le_mul_of_nonneg_left
      (armTerminal_weighted_sq_le D v _ _ hv F (hW.mono (vectorSpinPast_mono huv)) hWb hW₀)
      (measureReal_nonneg.trans (hOcc 0)))
  · filter_upwards [hDom,hSupport] with z hz ha'
    have h := armEnergy_equals_projection_increment D T F W hW hWb
      (x := (a z:ℝ)) (y := (b z:ℝ)) hz.2.1
      (by rw [level_self]; exact ha'.1)
      (by rw [level_self]; exact ha'.2.1)
      (by rw [level_self]; exact ha'.2.2)
    refine ⟨sub_nonneg.mpr (hE hz.2.1),le_of_eq ?_⟩
    simpa only [f,E,M,V,P,projectionEnergy,level_self] using h

end
end SKSharp.Heat.Cubic
