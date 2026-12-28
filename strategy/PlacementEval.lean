module
public import PlacementMeasure

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable {w : CompactWeights} [IsFiniteMeasure w.free] {A M : ℝ}
  {F G : Times → ℝ}

mutual
  theorem times_measurable (S : CompactShape X) (q : clocks S) :
      Measurable (fun σ : Times => mapClocks σ S q) := by
    cases S with
    | leaf _ => exact measurable_const
    | fork cs =>
      exact (measurable_pi_apply q.1).prodMk (times_forest_measurable cs q.2)
  termination_by structural S

  theorem times_forest_measurable (cs : CompactForestShape X) (q : forestClocks cs) :
      Measurable (fun σ : Times => mapForestClocks σ cs q) := by
    cases cs with
    | nil => exact measurable_const
    | cons T ts =>
      exact (times_measurable T q.1).prodMk (times_forest_measurable ts q.2)
  termination_by structural cs
end

theorem times_eval (f : CompactTree X → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f))
    (T : CompactTree X) : Measurable (fun σ : Times => f (T.retimeClocks σ)) := by
  have h : Measurable (fun σ : Times => ((),mapClocks σ (shapeOf T).1 (shapeOf T).2)) :=
    measurable_const.prodMk (times_measurable _ _)
  simpa only [Function.comp_def,realize_mapClocks_retime,realize_shapeOf] using (hf _).comp h

theorem Regular.sum {ι : Type} (s : List ι) (G : ι → Times → ℝ) (h : ∀ i∈s, Regular (G i)) :
    Regular (fun σ => (s.map (fun i => G i σ)).sum) := by
  induction s with
  | nil => exact Regular.zero
  | cons i s ih =>
    simpa only [List.map_cons,List.sum_cons] using (h i (List.mem_cons_self ..)).add
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem Draw.sum (w : CompactWeights) [IsFiniteMeasure w.free] (σ : Times) (d : Draw) {ι : Type}
    (s : List ι) (G : ι → Times → ℝ) (h : ∀ i∈s, Regular (G i)) :
    d.apply w σ (fun τ => (s.map (fun i => G i τ)).sum) =
      (s.map (fun i => d.apply w σ (G i))).sum := by
  induction s with
  | nil =>
    cases d <;> simp only [apply,List.map_nil,List.sum_nil,mul_zero,integral_zero,neg_zero]
  | cons i s ih =>
    have h₀ := h i (List.mem_cons_self ..)
    have h₁ (j) (hj : j∈s) := h j (List.mem_cons_of_mem _ hj)
    have h₂ := Regular.sum s G h₁
    have h' := ih h₁
    simp only [List.map_cons,List.sum_cons,←h']
    cases d with
    | stay => rfl
    | join => exact mul_add _ _ _
    | birth u a b =>
      simp only [apply]
      rw [integral_add (h₀.integrable σ u) (h₂.integrable σ u),neg_add]

end
end SKSharp.Heat.Placement
