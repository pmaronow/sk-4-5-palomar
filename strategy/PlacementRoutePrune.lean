module
public import PlacementNames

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

variable {keep : X → Prop}
open Sites Deletion

mutual
  theorem step_prune (hx : ¬keep x) (u a : ClockLevel) (T : CompactTree X) {s : Step (CompactTree X)}
      (hs : s∈steps x u a T) : s.result.trimKeep keep = T.trimKeep keep := by
    cases T with
    | leaf A =>
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl
      · simp [trimKeep,hx]
      exact no_branch hx u _
    | fork p cs =>
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with ⟨d,hd,rfl⟩|rfl|rfl
      · simp only [Step.map,trim_fork,forest_prune hx u p cs hd]
      · simp only [trim_fork,CompactForest.trimKeep,no_twig hx]
      exact no_branch hx u _
  termination_by structural T

  theorem forest_prune (hx : ¬keep x) (u a : ClockLevel) (cs : CompactForest X) {s : Step (CompactForest X)}
      (hs : s∈forestSteps x u a cs) : s.result.trimKeep keep = cs.trimKeep keep := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps,List.mem_append,List.mem_map] at hs
      rcases hs with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
      · simp only [Step.map,CompactForest.trimKeep,step_prune hx u a T hd]
      · simp only [Step.map,CompactForest.trimKeep,forest_prune hx u a cs hd]
  termination_by structural cs
end

theorem route_prune (h : ∀ z∈l, ¬keep z.1) (hr : R∈routes a l T) :
    R.tree.trimKeep keep=T.trimKeep keep := by
  induction l generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at hr
    subst R
    rfl
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hr
    obtain ⟨s,hs,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hr
    exact (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) hr').trans
      (step_prune (x:=x) (h _ List.mem_cons_self) u a T hs)

end
end SKSharp.Heat.Placement
