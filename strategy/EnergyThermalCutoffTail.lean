module
public import EnergyThermalCutoffAbsorption

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

theorem actualThermalTail_le_cutoffEnergy (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {A C v : ℝ} (hv : 0 < v) (hv₁ : 2*v ≤ 1) (hA : 0 < A) (hC : 0 ≤ C)
    (hν : CutoffMassBound (freeMeasure D) v C)
    (hCDF : ∀ q ∈ cutoffBand (2*v), A*(q:ℝ) ≤ cdf D q) :
    (∫ p in cutoffBand (2*v), physicalThermalSquare D p ∂freeMeasure D) ≤
      (16/clockMass D.N D.β D.ρ)/A^2*(C/v)+8*cutoffEnergy D (freeMeasure D) v := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hE : 0 ≤ clockMass D.N D.β D.ρ := by unfold clockMass fieldSpeed; positivity [D.timeRange.1]
  have hT : ∀ᵐ q ∂(freeMeasure D).restrict (cutoffBand (2*v)),
      meanHessianSquare D q ≤ 16/clockMass D.N D.β D.ρ :=
    ae_mono Measure.restrict_le_self (meanHessianSquare_ae_le_of_clock D ht clock hAtom)
  have hPrice := bandTransverse_of_slope D hN ht (show 0 < 2*v by positivity) hv₁ hA hC
    (show 0 ≤ 16/clockMass D.N D.β D.ρ by positivity)
    (cutoffMass_of_larger hν (by linarith only [hv.le] : v ≤ 2*v)) hCDF hT
  have hP : 2*C/(2*v) = C/v := by field_simp [hv.ne']
  rw [hP] at hPrice
  exact thermalTail_le_cutoffEnergy D hN ht hv (meanCovarianceSquare_integrable D hN ht).integrableOn hPrice

end
end SKSharp.Thermal

namespace SKSharp.Moving
noncomputable section

theorem Majorant.unweight {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f w : Y → ℝ} {C : ℝ}
    (hw : Measurable w) (h₀ : ∀ x, 0 ≤ w x)
    (h : Majorant (ν.withDensity (fun x => ENNReal.ofReal (w x))) f C) :
    Majorant ν (fun x => w x*f x) C := by
  let a := fun x => ENNReal.ofReal (w x)
  have ha : Measurable a := ENNReal.measurable_ofReal.comp hw
  obtain ⟨g,hi,hg,hp⟩ := h
  have ht : ∀ᵐ x ∂ν, a x < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hI := (integrable_withDensity_iff_integrable_smul' ha ht).mp hi
  have hZ : ∀ x, (a x).toReal = w x := fun x => ENNReal.toReal_ofReal (h₀ x)
  simp only [hZ,smul_eq_mul] at hI
  refine ⟨_,hI,?_,?_⟩
  · rw [integral_withDensity_eq_integral_toReal_smul ha ht g] at hg
    simpa only [hZ,smul_eq_mul] using hg
  · have hp' := (ae_withDensity_iff ha).mp hp
    filter_upwards [hp'] with x hx
    by_cases hW : w x = 0
    · simp [hW]
    have ha' : a x ≠ 0 := by unfold a; exact (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (h₀ x) (Ne.symm hW))).ne'
    exact ⟨mul_nonneg (h₀ x) (hx ha').1, mul_le_mul_of_nonneg_left (hx ha').2 (h₀ x)⟩

end
end SKSharp.Moving
