module
public import HeatEndpointTests
public import HeatNamedReadout

@[expose] public section

open Multiset MeasureTheory ProbabilityTheory QuantitativeFollowup QuantitativePaper
open scoped Classical

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X Y S : Type}

mutual
  def rename (f : X → Y) : CompactShape X → CompactShape Y
    | .leaf A => .leaf (A.map f)
    | .fork ts => .fork (renameForest f ts)
  def renameForest (f : X → Y) : CompactForestShape X → CompactForestShape Y
    | .nil => .nil
    | .cons t ts => .cons (rename f t) (renameForest f ts)
end

mutual
  def renameClocks (f : X → Y) : (t : CompactShape X) → clocks t → clocks (rename f t)
    | .leaf _, _ => ()
    | .fork ts, q => (q.1,renameForestClocks f ts q.2)
  def renameForestClocks (f : X → Y) : (ts : CompactForestShape X) → forestClocks ts →
      forestClocks (renameForest f ts)
    | .nil, _ => ()
    | .cons t ts, q => (renameClocks f t q.1,renameForestClocks f ts q.2)
end

variable [MeasurableSpace S]

mutual
  def renameOutcome (f : X → Y) : (t : CompactShape X) → Outcome S t ≃ᵐ Outcome S (rename f t)
    | .leaf _ => MeasurableEquiv.refl S
    | .fork ts => renameForestOutcome f ts
  def renameForestOutcome (f : X → Y) : (ts : CompactForestShape X) →
      ForestOutcome S ts ≃ᵐ ForestOutcome S (renameForest f ts)
    | .nil => MeasurableEquiv.refl Unit
    | .cons t ts => (renameOutcome f t).prodCongr (renameForestOutcome f ts)
end

variable {n : ℕ}

mutual
  theorem kernel_rename (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ClockLevel)
      (f : X → Y) (t : CompactShape X) (q : clocks t) :
      (kernel D μ a t q).map (renameOutcome (S := Configuration n) f t) =
        kernel D μ a (rename f t) (renameClocks f t q) := by
    cases t with
    | leaf A =>
      change (terminal D ∘ₖ anisotropicObservationTransition D μ a 1).map id =
        terminal D ∘ₖ anisotropicObservationTransition D μ a 1
      rw [Kernel.map_id]
    | fork ts =>
      change ((forestKernel D μ q.1 ts q.2) ∘ₖ anisotropicObservationTransition D μ a q.1).map
          (renameForestOutcome (S := Configuration n) f ts) =
        (forestKernel D μ q.1 (renameForest f ts) (renameForestClocks f ts q.2)) ∘ₖ
          anisotropicObservationTransition D μ a q.1
      rw [Kernel.map_comp, forestKernel_rename]
  theorem forestKernel_rename (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ClockLevel)
      (f : X → Y) (ts : CompactForestShape X) (q : forestClocks ts) :
      (forestKernel D μ a ts q).map (renameForestOutcome (S := Configuration n) f ts) =
        forestKernel D μ a (renameForest f ts) (renameForestClocks f ts q) := by
    cases ts with
    | nil =>
      change (Kernel.const (AnisotropicObservationState n) (Measure.dirac ())).map id =
        Kernel.const (AnisotropicObservationState n) (Measure.dirac ())
      rw [Kernel.map_id]
    | cons t ts =>
      let _ : IsMarkovKernel (kernel D μ a t q.1) := kernel_markov D μ a t q.1
      let _ : IsMarkovKernel (forestKernel D μ a ts q.2) := forestKernel_markov D μ a ts q.2
      change (kernel D μ a t q.1 ×ₖ forestKernel D μ a ts q.2).map
          (Prod.map (renameOutcome (S := Configuration n) f t) (renameForestOutcome (S := Configuration n) f ts)) =
        kernel D μ a (rename f t) (renameClocks f t q.1) ×ₖ
          forestKernel D μ a (renameForest f ts) (renameForestClocks f ts q.2)
      rw [← Kernel.map_prod_map _ _ (renameOutcome (S := Configuration n) f t).measurable
        (renameForestOutcome (S := Configuration n) f ts).measurable, kernel_rename, forestKernel_rename]
end

theorem spinLaw_rename (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ℝ)
    (f : X → Y) (t : CompactShape X) (q : clocks t) :
    (spinLaw D μ a t q).map (renameOutcome (S := Configuration n) f t) =
      spinLaw D μ a (rename f t) (renameClocks f t q) := by
  unfold spinLaw
  rw [Measure.map_comp _ _ (renameOutcome (S := Configuration n) f t).measurable, kernel_rename]

mutual
  theorem occurs_rename (f : X → Y) (hf : Function.Injective f) (x : X) (s : S)
      (t : CompactShape X) (z : Outcome S t) :
      occurs (f x) s (rename f t) (renameOutcome (S := S) f t z) ↔ occurs x s t z := by
    cases t with
    | leaf A =>
      change f x ∈ A.map f ∧ s=z ↔ x ∈ A ∧ s=z
      rw [Multiset.mem_map_of_injective hf]
    | fork ts =>
      exact occursForest_rename f hf x s ts z
  theorem occursForest_rename (f : X → Y) (hf : Function.Injective f) (x : X) (s : S)
      (ts : CompactForestShape X) (z : ForestOutcome S ts) :
      occursForest (f x) s (renameForest f ts) (renameForestOutcome (S := S) f ts z) ↔ occursForest x s ts z := by
    cases ts with
    | nil => exact Iff.rfl
    | cons t ts =>
      change (occurs (f x) s (rename f t) (renameOutcome (S := S) f t z.1) ∨
        occursForest (f x) s (renameForest f ts) (renameForestOutcome (S := S) f ts z.2)) ↔ _
      rw [occursForest, occurs_rename f hf, occursForest_rename f hf]
end

theorem readName_rename [Inhabited S] (f : X → Y) (hf : Function.Injective f) (x : X)
    (t : CompactShape X) (z : Outcome S t) (hc : (shapeLabels t).count x ≤ 1) :
    readName (rename f t) (renameOutcome (S := S) f t z) (f x) = readName t z x := by
  by_cases he : ∃ s, occurs x s t z
  · have he' : ∃ s, occurs (f x) s (rename f t) (renameOutcome (S := S) f t z) :=
      he.imp fun s h => (occurs_rename f hf x s t z).mpr h
    unfold readName
    rw [dite_eq_left he, dite_eq_left he']
    exact occurs_unique x _ _ t z hc
      ((occurs_rename f hf x _ t z).mp (Classical.choose_spec he')) (Classical.choose_spec he)
  · have he' : ¬∃ s, occurs (f x) s (rename f t) (renameOutcome (S := S) f t z) :=
      fun h => he (h.imp fun s h => (occurs_rename f hf x s t z).mp h)
    unfold readName
    rw [dite_eq_right he, dite_eq_right he']

end
end SKSharp.Heat.CompactShape
