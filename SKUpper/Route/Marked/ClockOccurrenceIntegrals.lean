module
public import SKUpper.Route.Marked.ClockOccurrenceChargeMeasure
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace SKUpper.Route.MarkedHeat

private theorem integrable_clock_finite {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] (μ : Measure α) [IsFiniteMeasure μ] (F : α → ℝ) : Integrable F μ := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun x => ‖F x‖)).bddAbove
  exact Integrable.of_bound (measurable_of_finite F).aestronglyMeasurable B
    (.of_forall fun x => hB ⟨x,rfl⟩)

theorem clockOccurrenceSum_eq_integral {X α : Type} [MeasurableSpace α] (xs : List (ℝ × X))
    (hn : ∀ i : Fin xs.length, 0 ≤ xs[i.val].1) (addr : Fin xs.length → α)
    (ν : Measure α) (hMap : (clockOccurrenceMeasure xs).map addr = ν)
    (F : α → ℝ) (hF : Measurable F) :
    (∑ i : Fin xs.length, xs[i.val].1 * F (addr i)) = ∫ a, F a ∂ν := by
  rw [← hMap,integral_map (measurable_of_finite addr).aemeasurable hF.aestronglyMeasurable,
    integral_clockOccurrenceMeasure xs hn]

theorem clockOccurrenceDoubleSum_eq_integral {X α : Type} [MeasurableSpace α] (xs : List (ℝ × X))
    (hn : ∀ i : Fin xs.length, 0 ≤ xs[i.val].1) (addr : Fin xs.length → α)
    (ν : Measure α) (hMap : (clockOccurrenceMeasure xs).map addr = ν)
    (F : α × α → ℝ) (hF : Measurable F) :
    (∑ i : Fin xs.length, ∑ j : Fin xs.length, xs[i.val].1 * xs[j.val].1 * F (addr i,addr j)) =
      ∫ a, F a ∂ν.prod ν := by
  let μ := clockOccurrenceMeasure xs
  let f := Prod.map addr addr
  have hm := measurable_of_finite addr
  have hp : (μ.prod μ).map f = ν.prod ν := by
    rw [← hMap,Measure.map_prod_map _ _ hm hm]
  calc
    _ = ∫ p, F (f p) ∂μ.prod μ := by
      rw [integral_prod _ (integrable_clock_finite (μ.prod μ) _),integral_clockOccurrenceMeasure xs hn]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_clockOccurrenceMeasure xs hn,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_assoc _ _ _
    _ = _ := by
      rw [← hp,integral_map (hm.prodMap hm).aemeasurable hF.aestronglyMeasurable]

theorem clockOccurrenceLevelSum_eq_integral {X α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (xs : List (ℝ × X)) (hn : ∀ i : Fin xs.length, 0 ≤ xs[i.val].1)
    (addr : Fin xs.length → α) (ν : Measure α) (hMap : (clockOccurrenceMeasure xs).map addr = ν)
    (κ : Measure β) [SFinite κ] (F : α × β → ℝ) (hF : Measurable F)
    (hI : ∀ i : Fin xs.length, Integrable (fun r => F (addr i,r)) κ) :
    (∑ i : Fin xs.length, xs[i.val].1 * (∫ r, F (addr i,r) ∂κ)) = ∫ a, F a ∂ν.prod κ := by
  let μ := clockOccurrenceMeasure xs
  let f := Prod.map addr (id : β → β)
  have hm := measurable_of_finite addr
  have hmf : Measurable f := hm.prodMap measurable_id
  have hp : (μ.prod κ).map f = ν.prod κ := by
    calc
      _ = (μ.map addr).prod (κ.map id) := (Measure.map_prod_map _ _ hm measurable_id).symm
      _ = _ := by rw [Measure.map_id,hMap]
  have hIntegrable : Integrable (F ∘ f) (μ.prod κ) :=
    (integrable_prod_iff (hF.comp hmf).aestronglyMeasurable).mpr
      ⟨.of_forall hI,integrable_clock_finite μ _⟩
  calc
    _ = ∫ p, F (f p) ∂μ.prod κ := by
      change _ = ∫ p, (F ∘ f) p ∂μ.prod κ
      rw [integral_prod _ hIntegrable,integral_clockOccurrenceMeasure xs hn]
      rfl
    _ = _ := by
      rw [← hp,integral_map hmf.aemeasurable hF.aestronglyMeasurable]

end SKUpper.Route.MarkedHeat
