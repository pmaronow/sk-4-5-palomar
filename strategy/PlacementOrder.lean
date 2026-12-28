module
public import PlacementFlatten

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

def StrictAt (a : ClockLevel) (T : CompactTree X) := Sites.Before a T ∧ T.orderedForks

@[simp] theorem strict_leaf (a : ClockLevel) (M : Multiset X) : StrictAt a (.leaf M) := by
  simp [StrictAt,Sites.Before,orderedForks]

@[simp] theorem strict_fork (a p : ClockLevel) (cs : CompactForest X) :
    StrictAt a (.fork p cs) ↔ a<p ∧ orderedForest p cs := by
  simp [StrictAt,Sites.Before,orderedForks]

@[simp] theorem ordered_cons (a : ClockLevel) (T : CompactTree X) (cs : CompactForest X) :
    orderedForest a (.cons T cs) ↔ StrictAt a T ∧ orderedForest a cs := and_assoc.symm

mutual
  theorem order_step (σ : Times) (x : X) (u a : ClockLevel) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s∈steps x u a T) :
      StrictAt (σ a) (s.result.retimeClocks σ) ↔ StrictAt (σ a) (T.retimeClocks σ) ∧ s.draw.Allows σ := by
    cases T with
    | leaf A =>
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl
      · simp [Draw.Allows,CompactTree.retimeClocks]
      · simp only [branchAt,CompactTree.retimeClocks,CompactForest.retimeClocks,strict_fork,ordered_cons,twig,
          strict_leaf,Draw.Allows,Draw.domain,Set.mem_Ioc]
        simp [orderedForest,show σ u ≤ (1:ClockLevel) from (σ u).property.2]
    | fork p cs =>
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with ⟨d,hd,rfl⟩|rfl|rfl
      · simp only [Step.map,CompactTree.retimeClocks,strict_fork,order_forest σ x u p cs hd,and_assoc]
      · simp [CompactTree.retimeClocks,CompactForest.retimeClocks,Draw.Allows,twig]
      · simp only [branchAt,CompactTree.retimeClocks,CompactForest.retimeClocks,strict_fork,ordered_cons,twig,
          strict_leaf,Draw.Allows,Draw.domain,Set.mem_Ioo]
        simp only [orderedForest,and_true]
        constructor
        · rintro ⟨ha,hq,hcs⟩
          exact ⟨⟨ha.trans hq,hcs⟩,ha,hq⟩
        · exact fun h => ⟨h.2.1,h.2.2,h.1.2⟩
  termination_by structural T

  theorem order_forest (σ : Times) (x : X) (u a : ClockLevel) (cs : CompactForest X)
      {s : Step (CompactForest X)} (hs : s∈forestSteps x u a cs) :
      orderedForest (σ a) (s.result.retimeClocks σ) ↔ orderedForest (σ a) (cs.retimeClocks σ) ∧ s.draw.Allows σ := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps,List.mem_append,List.mem_map] at hs
      rcases hs with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
      · simp only [Step.map,CompactForest.retimeClocks,ordered_cons,order_step σ x u a T hd]
        tauto
      · simp only [Step.map,CompactForest.retimeClocks,ordered_cons,order_forest σ x u a cs hd,and_assoc]
  termination_by structural cs
end

def Route.allowed (R : Route X) (σ : Times) := ∀ d∈R.draws, d.Allows σ

theorem order_route (σ : Times) (hR : R∈routes a l T) :
    StrictAt (σ a) (R.tree.retimeClocks σ) ↔ StrictAt (σ a) (T.retimeClocks σ) ∧ R.allowed σ := by
  induction l generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at hR
    subst R
    simp [Route.allowed]
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    simp only [Route.cons,ih hr,order_step σ x u a T hs,Route.allowed,List.forall_mem_cons,and_assoc]

end
end SKSharp.Heat.Placement
