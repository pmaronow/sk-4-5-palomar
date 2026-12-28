module
public import HeatCubicNativeEnergy
public import PathDelay

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal Topology

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine

variable {X : Type} (D : Trial)

def armEnergy (W : Sample D → ℝ) (T : CompactTree X) (F : ForkChild D T → ℝ) (p q : Level) : ℝ :=
  ∫ ω,W ω*(compactArm D q T F ω-compactArm D p T F ω)^2 ∂physicalLaw D

theorem armEnergy_nonneg (W : Sample D → ℝ) (hW : 0≤ᵐ[physicalLaw D] W)
    (T : CompactTree X) (F : ForkChild D T → ℝ) (p q : Level) :
    0≤armEnergy D W T F p q := integral_nonneg_of_ae (hW.mono fun _ h => mul_nonneg h (sq_nonneg _))

theorem movingArm_energy (T : CompactTree X) (F : ForkChild D T → ℝ)
    {u : Level} (W : Sample D → ℝ) (hW : StronglyMeasurable[brownianPast D u] W)
    (hWb : MemLp W ⊤ (physicalLaw D)) (hW₀ : 0 ≤ᵐ[physicalLaw D] W)
    {a b s h : ℝ} (hab : a≤b) (hh : 0≤h) {χ : Measure ℝ} (hχ : χ≤volume.restrict (Ioc a b))
    (hSupport : ∀ᵐ x ∂χ, u≤level (x+s) ∧
      clockOrdered (level (x+s)) (shapeOf T).1 (shapeOf T).2 ∧
      clockOrdered (level (x+s+h)) (shapeOf T).1 (shapeOf T).2) :
    (∫ x,armEnergy D W T F (level (x+s)) (level (x+s+h)) ∂χ) ≤
      h*(∫ ω,W ω*(armTerminal D (shapeOf T).1 (shapeOf T).2 F ω)^2 ∂physicalLaw D) := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let M (v : ℝ) := brownianPast D (max u (level v))
  have hM (v : ℝ) : M v ≤ (Prod.instMeasurableSpace : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
  have hMono : Monotone M := fun _ _ hv => vectorSpinPast_mono (max_le_max le_rfl (level_mono hv))
  have hMW (v : ℝ) : StronglyMeasurable[M v] W := hW.mono (vectorSpinPast_mono (le_max_left _ _))
  let Pterm := armTerminal D (shapeOf T).1 (shapeOf T).2 F
  have hTerm : MemLp Pterm ⊤ P := armTerminal_memLp D _ _ _
  have H := movingProjection_energy (P := P) (mΩ := Prod.instMeasurableSpace)
    M hM hMono hab hh hχ hTerm hMW hWb hW₀ (s := s)
  refine le_trans (le_of_eq ?_) H
  apply integral_congr_ae
  filter_upwards [hSupport] with x hx
  have hx' : u≤level (x+s+h) := hx.1.trans (level_mono (le_add_of_nonneg_right hh))
  have hEq : M (x+s)=brownianPast D (level (x+s)) := by unfold M; rw [max_eq_right hx.1]
  have hEq' : M (x+s+h)=brownianPast D (level (x+s+h)) := by unfold M; rw [max_eq_right hx']
  rw [hEq,hEq']
  obtain ⟨C,hC⟩ := (finite_range (fun z : ForkChild D T => ‖F z‖)).bddAbove
  have hbF (z : ForkChild D T) : ‖F z‖ ≤ C := hC (mem_range_self z)
  have hp := armProjection_condExp D (level (x+s)) _ _ hx.2.1 F hbF
  have hq := armProjection_condExp D (level (x+s+h)) _ _ hx.2.2 F hbF
  apply integral_congr_ae
  filter_upwards [hp,hq] with ω hP hQ
  rw [hP,hQ]

theorem movingArm_physical_energy (T : CompactTree X) (F : ForkChild D T → ℝ)
    {u v : Level} (huv : u≤v) (hv : clockOrdered v (shapeOf T).1 (shapeOf T).2)
    (W : Sample D → ℝ) (hW : StronglyMeasurable[brownianPast D u] W)
    (hWb : MemLp W ⊤ (physicalLaw D)) (hW₀ : 0 ≤ᵐ[physicalLaw D] W)
    {a b s h : ℝ} (hab : a≤b) (hh : 0≤h) {χ : Measure ℝ} (hχ : χ≤volume.restrict (Ioc a b))
    (hSupport : ∀ᵐ x ∂χ, u≤level (x+s) ∧
      clockOrdered (level (x+s)) (shapeOf T).1 (shapeOf T).2 ∧
      clockOrdered (level (x+s+h)) (shapeOf T).1 (shapeOf T).2) :
    (∫ x,armEnergy D W T F (level (x+s)) (level (x+s+h)) ∂χ) ≤
      h*(∫ ω,W ω*compactArm D v T (fun z => F z^2) ω ∂physicalLaw D) :=
  (movingArm_energy D T F W hW hWb hW₀ hab hh hχ hSupport).trans
    (mul_le_mul_of_nonneg_left (armTerminal_weighted_sq_le D v _ _ hv F
      (hW.mono (vectorSpinPast_mono huv)) hWb hW₀) hh)

end
end SKSharp.Heat.Cubic
