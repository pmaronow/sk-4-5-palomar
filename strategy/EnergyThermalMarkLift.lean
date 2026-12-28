module
public import EnergyThermalSignedGeometry
public import EnergyThermalRankResidual

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal Moving
set_option maxHeartbeats 790000
set_option backward.isDefEq.respectTransparency false

theorem majorant_map_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {χ : Measure X} {ν : Measure Y} {p : X → Y} {f : Y → ℝ} {C B : ℝ}
    (hp : Measurable p) (hC : 0 ≤ C) (hDom : χ.map p ≤ ENNReal.ofReal C • ν)
    (hf : Measurable f) (hi : Integrable f ν) (h₀ : ∀ y, 0 ≤ f y)
    (hB : (∫ y, f y ∂ν) ≤ B) :
    Majorant χ (fun x => f (p x)) (C*B) := by
  have hν := hi.smul_measure (c:=ENNReal.ofReal C) ENNReal.ofReal_ne_top
  have hm := hν.mono_measure hDom
  refine ⟨fun x => f (p x),((integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable).mp hm),
    ?_, .of_forall fun x => ⟨h₀ _,le_rfl⟩⟩
  rw [← integral_map hp.aemeasurable hf.aestronglyMeasurable]
  have h := integral_mono_measure hDom (.of_forall h₀) hν
  rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hB hC)

theorem map_bound_restrict {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {χ : Measure X} {ν : Measure Y} {p : X → Y} {C : ℝ} {U : Set Y}
    (hp : Measurable p) (hU : MeasurableSet U) (hpU : ∀ᵐ z ∂χ, p z ∈ U)
    (hDom : χ.map p ≤ ENNReal.ofReal C • ν) :
    χ.map p ≤ ENNReal.ofReal C • ν.restrict U := by
  have hm : (χ.map p).restrict U = χ.map p :=
    Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hp.aemeasurable hU).mpr hpU)
  rw [← hm,← Measure.restrict_smul]
  exact Measure.restrict_mono_measure hDom U

theorem signedThermal_unary_mark_price {X : Type*} [MeasurableSpace X] {χ : Measure X}
    (D : Trial) (hN : 2 ≤ D.N) {β v A C d Q S K ε : ℝ} (h : SignedThermalData D β v A C d Q S K ε)
    (p : X → Level) (hp : Measurable p) (hpv : ∀ᵐ z ∂χ, p z ∈ cutoffBand v) {B : ℝ} (hB : 0 ≤ B)
    (hDom : χ.map p ≤ ENNReal.ofReal B • freeMeasure D) :
    let M := clockMass D.N D.β D.ρ
    Majorant χ (fun z => ∫ ω, V D (p z) ω ∂Path.law D) (B*(Q/M)) ∧
    Majorant χ (fun z => SKUpper.longitudinal D (p z)) (B*(Q/M)) := by
  intro M
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hDom' := map_bound_restrict hp (cutoffBand_measurable v) hpv hDom
  have hV : Majorant χ (fun z => meanCovarianceSquare D (p z)) (B*(Q/M)) :=
    majorant_map_bound hp hB hDom' (meanCovarianceSquare_measurable D hN h.time.1)
      (meanCovarianceSquare_integrable D hN h.time.1).integrableOn
      (fun q => (traceChain D hN h.time.1 q).2.1) h.transverse
  have hM := native_longitudinal_continuous D hN h.time.1
  have hi : Integrable (SKUpper.longitudinal D) ν := Integrable.of_bound hM.measurable.aestronglyMeasurable 4
    (.of_forall fun p => (Real.norm_of_nonneg (native_longitudinal_nonneg D p)).trans_le (native_longitudinal_le_four D p))
  exact ⟨hV.mono (.of_forall fun p => (meanV_eq_trace D _).le),
    majorant_map_bound hp hB hDom' hM.measurable hi.integrableOn (native_longitudinal_nonneg D) h.longitudinal⟩

end
end SKSharp.Energy
