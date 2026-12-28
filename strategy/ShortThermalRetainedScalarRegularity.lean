module
public import ShortThermalRetainedArithmetic

@[expose] public section

open MeasureTheory

namespace SKSharp.Thermal
noncomputable section

theorem scalarCenteredProduct_sections {I Y : Type*} [MeasurableSpace I] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (k : ℝ) (S : Option I → Y → ℝ) (h₀ : Measurable (S none))
    (hS : Measurable (fun z : I × Y => S (some z.1) z.2)) (hB : ∀ U x, ‖S U x‖ ≤ 1) :
    TwoSectionsBounded (fun U V => scalarCenteredRead μ k (fun x => S U x*S V x)) := by
  let P₀ : I × Y → Y := Prod.snd
  let P₁ : (I×I)×Y → I×Y := fun z => (z.1.1,z.2)
  let P₂ : (I×I)×Y → I×Y := fun z => (z.1.2,z.2)
  have hP₀ : Measurable P₀ := measurable_snd
  have hP₁ : Measurable P₁ := measurable_fst.fst.prodMk measurable_snd
  have hP₂ : Measurable P₂ := measurable_fst.snd.prodMk measurable_snd
  have hl : Measurable (fun z : I × Y => S none z.2 * S (some z.1) z.2) := (h₀.comp hP₀).mul hS
  have hr : Measurable (fun z : I × Y => S (some z.1) z.2 * S none z.2) := hS.mul (h₀.comp hP₀)
  have h := (hS.comp hP₁).mul (hS.comp hP₂)
  refine ⟨(hl.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.sub measurable_const,
    (hr.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.sub measurable_const,
    (h.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.sub measurable_const,1+‖k‖,fun U V => ?_⟩
  have hfb (x : Y) : ‖S U x * S V x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hB V x)).trans (hB U x)
  apply (norm_sub_le _ _).trans
  apply add_le_add_left
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hfb)

end
end SKSharp.Thermal
