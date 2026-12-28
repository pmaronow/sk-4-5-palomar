module
public import ShortThermalReadTransport

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper

namespace SKSharp.Thermal
noncomputable section

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {n : ℕ}

def spinProduct (f g : α → Configuration n) (i : Fin n) (z : α) : ℝ :=
  Paper.spinSign (f z i) * Paper.spinSign (g z i)

theorem overlap_payoff_transport [Finite α] [MeasurableSingletonClass α]
    {ν : Measure α} [IsFiniteMeasure ν] {μ : Measure Ω} [IsFiniteMeasure μ]
    (m : ℝ) (a b c d e : α → Configuration n) (U V₁ V₂ : Fin n → Ω → ℝ)
    (hU : ∀ i, Measurable (U i)) (hV₁ : ∀ j, Measurable (V₁ j)) (hV₂ : ∀ j, Measurable (V₂ j))
    (bU : ∀ i z, ‖U i z‖ ≤ 1) (bV₁ : ∀ j z, ‖V₁ j z‖ ≤ 1) (bV₂ : ∀ j z, ‖V₂ j z‖ ≤ 1)
    (hM₁ : ∀ j, (∫ z, spinProduct c d j z ∂ν) = ∫ z, V₁ j z ∂μ)
    (hM₂ : ∀ j, (∫ z, spinProduct e d j z ∂ν) = ∫ z, V₂ j z ∂μ)
    (hP₁ : ∀ i j, (∫ z, spinProduct a b i z*spinProduct c d j z ∂ν) = ∫ z, U i z*V₁ j z ∂μ)
    (hP₂ : ∀ i j, (∫ z, spinProduct a b i z*spinProduct e d j z ∂ν) = ∫ z, U i z*V₂ j z ∂μ) :
    (∫ z, (overlap n (a z) (b z)-m)*(overlap n (c z) (d z)-overlap n (e z) (d z)) ∂ν) =
      ∫ z, ((1/(n:ℝ))*(∑ i, U i z)-m)*((1/(n:ℝ))*(∑ j, V₁ j z)-(1/(n:ℝ))*(∑ j, V₂ j z)) ∂μ := by
  let v₁ := spinProduct c d
  let v₂ := spinProduct e d
  have hiU (i) := Integrable.of_bound (hU i).aestronglyMeasurable 1 (.of_forall (bU i) : ∀ᵐ z ∂μ, _)
  have hiV₁ (j) := Integrable.of_bound (hV₁ j).aestronglyMeasurable 1 (.of_forall (bV₁ j) : ∀ᵐ z ∂μ, _)
  have hiV₂ (j) := Integrable.of_bound (hV₂ j).aestronglyMeasurable 1 (.of_forall (bV₂ j) : ∀ᵐ z ∂μ, _)
  have hMean (j) : (∫ z, v₁ j z-v₂ j z ∂ν) = ∫ z, V₁ j z-V₂ j z ∂μ := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub (hiV₁ j) (hiV₂ j), hM₁, hM₂]
  have hPair (i j) : (∫ z, spinProduct a b i z*(v₁ j z-v₂ j z) ∂ν) =
      ∫ z, U i z*(V₁ j z-V₂ j z) ∂μ := by
    simp only [mul_sub]
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub ((hiU i).mul_bdd (hV₁ j).aestronglyMeasurable (.of_forall (bV₁ j)))
        ((hiU i).mul_bdd (hV₂ j).aestronglyMeasurable (.of_forall (bV₂ j))), hP₁, hP₂]
  have h := centered_twoAverage_transport (1/(n:ℝ)) m
    (spinProduct a b) (fun j z => v₁ j z-v₂ j z) U (fun j z => V₁ j z-V₂ j z)
    hU (fun j => (hV₁ j).sub (hV₂ j)) bU
    (fun j z => (norm_sub_le _ _).trans ((add_le_add (bV₁ j z) (bV₂ j z)).trans (by norm_num))) hMean hPair
  unfold overlap
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  exact h

end
end SKSharp.Thermal
