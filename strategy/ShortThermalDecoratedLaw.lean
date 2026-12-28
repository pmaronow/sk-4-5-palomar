module
public import ShortThermalTensor
public import HeatNamedReadout

@[expose] public section

open Multiset MeasureTheory ProbabilityTheory QuantitativeFollowup QuantitativePaper
open scoped Classical

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X Y S : Type}

mutual
  def decorateShape (f : X → Multiset Y) : CompactShape X → CompactShape Y
    | .leaf A => .leaf (A.bind f)
    | .fork ts => .fork (decorateForestShape f ts)
  def decorateForestShape (f : X → Multiset Y) : CompactForestShape X → CompactForestShape Y
    | .nil => .nil
    | .cons t ts => .cons (decorateShape f t) (decorateForestShape f ts)
end

mutual
  def decorateClocks (f : X → Multiset Y) : (t : CompactShape X) → clocks t → clocks (decorateShape f t)
    | .leaf _, _ => ()
    | .fork ts, q => (q.1,decorateForestClocks f ts q.2)
  def decorateForestClocks (f : X → Multiset Y) : (ts : CompactForestShape X) → forestClocks ts →
      forestClocks (decorateForestShape f ts)
    | .nil, _ => ()
    | .cons t ts, q => (decorateClocks f t q.1,decorateForestClocks f ts q.2)
end

variable [MeasurableSpace S]

mutual
  def decorateOutcome (f : X → Multiset Y) : (t : CompactShape X) → Outcome S t ≃ᵐ Outcome S (decorateShape f t)
    | .leaf _ => MeasurableEquiv.refl S
    | .fork ts => decorateForestOutcome f ts
  def decorateForestOutcome (f : X → Multiset Y) : (ts : CompactForestShape X) →
      ForestOutcome S ts ≃ᵐ ForestOutcome S (decorateForestShape f ts)
    | .nil => MeasurableEquiv.refl Unit
    | .cons t ts => (decorateOutcome f t).prodCongr (decorateForestOutcome f ts)
end

variable {n : ℕ}

mutual
  theorem kernel_decorateShape (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ClockLevel)
      (f : X → Multiset Y) (t : CompactShape X) (q : clocks t) :
      (kernel D μ a t q).map (decorateOutcome (S := Configuration n) f t) =
        kernel D μ a (decorateShape f t) (decorateClocks f t q) := by
    cases t with
    | leaf A =>
      change (terminal D ∘ₖ anisotropicObservationTransition D μ a 1).map id =
        terminal D ∘ₖ anisotropicObservationTransition D μ a 1
      rw [Kernel.map_id]
    | fork ts =>
      change ((forestKernel D μ q.1 ts q.2) ∘ₖ anisotropicObservationTransition D μ a q.1).map
          (decorateForestOutcome (S := Configuration n) f ts) =
        (forestKernel D μ q.1 (decorateForestShape f ts) (decorateForestClocks f ts q.2)) ∘ₖ
          anisotropicObservationTransition D μ a q.1
      rw [Kernel.map_comp, forestKernel_decorateShape]
  theorem forestKernel_decorateShape (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ClockLevel)
      (f : X → Multiset Y) (ts : CompactForestShape X) (q : forestClocks ts) :
      (forestKernel D μ a ts q).map (decorateForestOutcome (S := Configuration n) f ts) =
        forestKernel D μ a (decorateForestShape f ts) (decorateForestClocks f ts q) := by
    cases ts with
    | nil =>
      change (Kernel.const (AnisotropicObservationState n) (Measure.dirac ())).map id =
        Kernel.const (AnisotropicObservationState n) (Measure.dirac ())
      rw [Kernel.map_id]
    | cons t ts =>
      let _ : IsMarkovKernel (kernel D μ a t q.1) := kernel_markov D μ a t q.1
      let _ : IsMarkovKernel (forestKernel D μ a ts q.2) := forestKernel_markov D μ a ts q.2
      change (kernel D μ a t q.1 ×ₖ forestKernel D μ a ts q.2).map
          (Prod.map (decorateOutcome (S := Configuration n) f t) (decorateForestOutcome (S := Configuration n) f ts)) =
        kernel D μ a (decorateShape f t) (decorateClocks f t q.1) ×ₖ
          forestKernel D μ a (decorateForestShape f ts) (decorateForestClocks f ts q.2)
      rw [← Kernel.map_prod_map _ _ (decorateOutcome (S := Configuration n) f t).measurable
        (decorateForestOutcome (S := Configuration n) f ts).measurable, kernel_decorateShape, forestKernel_decorateShape]
end

theorem spinLaw_decorateShape (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ℝ)
    (f : X → Multiset Y) (t : CompactShape X) (q : clocks t) :
    (spinLaw D μ a t q).map (decorateOutcome (S := Configuration n) f t) =
      spinLaw D μ a (decorateShape f t) (decorateClocks f t q) := by
  unfold spinLaw
  rw [Measure.map_comp _ _ (decorateOutcome (S := Configuration n) f t).measurable, kernel_decorateShape]

mutual
  theorem occurs_decorate (f : X → Multiset Y) (x : X) (y : Y) (hy : y ∈ f x) (s : S)
      (t : CompactShape X) (z : Outcome S t) (h : occurs x s t z) :
      occurs y s (decorateShape f t) (decorateOutcome (S := S) f t z) := by
    cases t with
    | leaf A => exact ⟨Multiset.mem_bind.mpr ⟨x,h.1,hy⟩,h.2⟩
    | fork ts => exact occursForest_decorate f x y hy s ts z h
  theorem occursForest_decorate (f : X → Multiset Y) (x : X) (y : Y) (hy : y ∈ f x) (s : S)
      (ts : CompactForestShape X) (z : ForestOutcome S ts) (h : occursForest x s ts z) :
      occursForest y s (decorateForestShape f ts) (decorateForestOutcome (S := S) f ts z) := by
    cases ts with
    | nil => exact False.elim h
    | cons t ts =>
      exact h.imp (occurs_decorate f x y hy s t z.1) (occursForest_decorate f x y hy s ts z.2)
end

theorem readName_decorate [Inhabited S] (f : X → Multiset Y) (x : X) (y : Y) (hy : y ∈ f x)
    (t : CompactShape X) (z : Outcome S t) (hx : x ∈ shapeLabels t)
    (hc : (shapeLabels t).count x ≤ 1) (hd : (shapeLabels (decorateShape f t)).count y ≤ 1) :
    readName (decorateShape f t) (decorateOutcome (S := S) f t z) y = readName t z x := by
  obtain ⟨s,hs⟩ := occurs_exists x t z hx
  rw [readName_of_occurs t z x hc hs,
    readName_of_occurs _ _ y hd (occurs_decorate f x y hy s t z hs)]

mutual
  theorem realize_decorate (f : X → Multiset Y) (t : CompactShape X) (q : clocks t) :
      realize (decorateShape f t) (decorateClocks f t q) =
        SKSharp.Heat.CompactTree.decorate f (realize t q) := by
    cases t with
    | leaf A => rfl
    | fork ts =>
      simp only [realize,decorateShape,decorateClocks,SKSharp.Heat.CompactTree.decorate,
        realizeForest_decorate f ts q.2]
  theorem realizeForest_decorate (f : X → Multiset Y) (ts : CompactForestShape X) (q : forestClocks ts) :
      realizeForest (decorateForestShape f ts) (decorateForestClocks f ts q) =
        SKSharp.Heat.CompactForest.decorate f (realizeForest ts q) := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [realizeForest,decorateForestShape,decorateForestClocks,
        SKSharp.Heat.CompactForest.decorate,realize_decorate f t q.1,realizeForest_decorate f ts q.2]
end

end
end SKSharp.Heat.CompactShape
