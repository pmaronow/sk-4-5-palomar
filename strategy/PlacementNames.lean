module
public import PlacementMultiplicity
public import PlacementLabels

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

mutual
  theorem step_names (x : X) (u a : ClockLevel) (T : CompactTree X) {s : Step (CompactTree X)}
      (hs : s∈steps x u a T) : s.result.labels = x ::ₘ T.labels := by
    cases T with
    | leaf A =>
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl
      · rfl
      simp only [branchAt,twig,labels,forestLabels,add_zero,add_cons]
    | fork p cs =>
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with ⟨d,hd,rfl⟩|rfl|rfl
      · exact forest_names x u p cs hd
      · simp [labels,forestLabels,twig]
      · simp only [branchAt,twig,labels,forestLabels,add_zero,add_cons]
  termination_by structural T

  theorem forest_names (x : X) (u a : ClockLevel) (cs : CompactForest X) {s : Step (CompactForest X)}
      (hs : s∈forestSteps x u a cs) : forestLabels s.result = x ::ₘ forestLabels cs := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps,List.mem_append,List.mem_map] at hs
      rcases hs with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
      · simp only [Step.map,forestLabels,step_names x u a T hd,cons_add]
      · simp only [Step.map,forestLabels,forest_names x u a cs hd,add_cons]
  termination_by structural cs
end

mutual

  def Below (p : ClockLevel) (x : X) (P : Prop) : CompactTree X → Prop
    | .leaf _ => True
    | .fork q cs => (q=p → (x∈forestLabels cs ↔ P)) ∧ BelowForest p x P cs

  def BelowForest (p : ClockLevel) (x : X) (P : Prop) : CompactForest X → Prop
    | .nil => True
    | .cons T cs => Below p x P T ∧ BelowForest p x P cs
end

variable {y : X} {P : Prop}

mutual
  theorem step_below (x : X) (u a : ClockLevel) (T : CompactTree X) {s : Step (CompactTree X)}
      (hs : s∈steps x u a T) (hu : u≠p) (hx : y≠x) (hT : Below p y P T) : Below p y P s.result := by
    cases T with
    | leaf A =>
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> simp [branchAt,twig,Below,BelowForest,hu]
    | fork q cs =>
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with ⟨d,hd,rfl⟩|rfl|rfl
      · refine ⟨fun he => ?_,forest_below x u q cs hd hu hx hT.2⟩
        rw [forest_names x u q cs hd,Multiset.mem_cons,or_iff_right hx]
        exact hT.1 he
      · refine ⟨fun he => ?_,trivial,hT.2⟩
        simpa only [forestLabels,twig,labels,Multiset.mem_add,Multiset.mem_cons,Multiset.notMem_zero,
          or_false,or_iff_right hx,false_or] using hT.1 he
      · exact ⟨fun he => (hu he).elim,hT,trivial,trivial⟩
  termination_by structural T

  theorem forest_below (x : X) (u a : ClockLevel) (cs : CompactForest X) {s : Step (CompactForest X)}
      (hs : s∈forestSteps x u a cs) (hu : u≠p) (hx : y≠x) (h : BelowForest p y P cs) :
      BelowForest p y P s.result := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps,List.mem_append,List.mem_map] at hs
      rcases hs with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
      · exact ⟨step_below x u a T hd hu hx h.1,h.2⟩
      · exact ⟨h.1,forest_below (s := d) x u a cs hd hu hx h.2⟩
  termination_by structural cs
end

theorem Below.route (hT : Below p y P T) (hR : R∈routes a l T)
    (h : ∀ z∈l, z.2 ≠ p ∧ y ≠ z.1) : Below p y P R.tree := by
  induction l generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at hR
    subst R
    exact hT
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    obtain ⟨hu,hx⟩ := h _ (List.mem_cons_self ..)
    exact ih (R := r) (step_below x u a T hs hu hx hT) hr (fun j hj => h j (List.mem_cons_of_mem _ hj))

end
end SKSharp.Heat.Placement
