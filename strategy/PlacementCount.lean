module
public import PlacementWeight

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

variable {l : List (X × ClockLevel)} {R : Route X}

theorem flat_length {α γ : Type} (s : List α) (f : α → List γ)
    (m : ℕ) (h : ∀ x∈s, (f x).length ≤ m) :
    (s.flatMap f).length ≤ s.length * m := by
  induction s with
  | nil => simp
  | cons t s ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))) (h _ (List.mem_cons_self ..))

theorem route_count (a : ClockLevel) (l : List (X × ClockLevel)) (T : CompactTree X) :
    (routes a l T).length ≤ (2*(T.size+2*l.length))^l.length := by
  induction l generalizing T with
  | nil => simp [routes]
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes,List.length_cons,pow_succ']
    refine (flat_length _ _ ((2*(T.size+2*(l.length+1)))^l.length) ?_).trans ?_
    · intro s hs
      rw [List.length_map]
      refine (ih s.result).trans (Nat.pow_le_pow_left ?_ _)
      have := (step_bound T hs).size
      omega
    · rw [steps_length]
      exact Nat.mul_le_mul_right _ (by omega)

omit [IsFiniteMeasure w.free] in
theorem Draw.measurable_gate (d : Draw) (hL : Measurable w.left) (hR : Measurable w.right) :
    Measurable (fun σ => d.gate w σ) := by
  have h : MeasurableSet {σ : Times | d.Allows σ} := by
    cases d with
    | stay | join => simp [Allows]
    | birth u a b =>
      exact (Draw.measurableDomain a b).preimage (measurable_id.prodMk (measurable_pi_apply u))
  refine Measurable.ite h ?_ measurable_const
  cases d with
  | stay | birth => exact measurable_const
  | join p k =>
    exact (hL.comp (measurable_pi_apply p)).sub (measurable_const.mul (hR.comp (measurable_pi_apply p)))

omit [IsFiniteMeasure w.free] in
theorem Route.regular_panel (hw : w.Bounded A M) (hL : Measurable w.left) (hR : Measurable w.right)
    {f : CompactTree X → ℝ} (hf : TreeTestMeasurable (fun _ : Unit => f)) {C : ℝ} (hC : 0≤C)
    (hb : ∀ V, ‖f V‖≤C) (hr : R∈routes a l T) : Regular (R.panel w f) := by
  constructor
  · refine Measurable.mul ?_ (times_eval f hf R.tree)
    unfold factor
    induction R.draws with
    | nil => exact measurable_const
    | cons d _ ih => exact (d.measurable_gate hL hR).mul ih
  have hA := hw.b_nonneg
  refine ⟨(1+(1+((T.size+2*l.length:ℕ):ℝ))*A)^l.length*C,by positivity,fun σ => ?_⟩
  rw [panel,norm_mul]
  refine mul_le_mul ?_ (hb _) (norm_nonneg _) (by positivity)
  rw [R.factor_eq]
  split
  · exact route_coeff_bound hw hr σ
  rw [norm_zero]
  positivity

end
end SKSharp.Heat.Placement
