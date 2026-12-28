module
public import PlacementWeight
public import KCompactWindowFrame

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
  theorem step_clocks (x : X) (u a : ClockLevel) (T : CompactTree X) {s : Step (CompactTree X)}
      (hs : s∈steps x u a T) :
      s.result.windowForks univ = (↑s.draw.fresh : Multiset ClockLevel) + T.windowForks univ := by
    cases T with
    | leaf A =>
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;>
        simp [windowForks,CompactForest.windowForks,branchAt,twig,Draw.fresh]
    | fork p cs =>
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with ⟨d,hd,rfl⟩|rfl|rfl
      · simp only [Step.map,windowForks,Set.mem_univ,ite_true,forest_clocks x u p cs hd,add_cons]
      · simp [windowForks,CompactForest.windowForks,Draw.fresh]
      · simp [windowForks,CompactForest.windowForks,branchAt,Draw.fresh]
        exact Multiset.cons_swap ..
  termination_by structural T

  theorem forest_clocks (x : X) (u a : ClockLevel) (cs : CompactForest X) {s : Step (CompactForest X)}
      (hs : s∈forestSteps x u a cs) :
      s.result.windowForks univ = (↑s.draw.fresh : Multiset ClockLevel) + cs.windowForks univ := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps,List.mem_append,List.mem_map] at hs
      rcases hs with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
      · simp only [Step.map,CompactForest.windowForks,step_clocks x u a T hd,add_assoc]
      · simp only [Step.map,CompactForest.windowForks,forest_clocks x u a cs hd]
        ac_rfl
  termination_by structural cs
end

theorem route_clocks (hR : R∈routes a l T) :
    R.tree.windowForks univ = (↑R.freeSlots : Multiset ClockLevel) + T.windowForks univ := by
  induction l generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at hR
    subst R
    simp [Route.freeSlots]
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    change r.tree.windowForks univ =
      (↑(s.draw.fresh ++ r.freeSlots) : Multiset ClockLevel) + T.windowForks univ
    rw [ih hr,step_clocks x u a T hs,←Multiset.coe_add]
    ac_rfl

theorem route_has_slot (hR : R∈routes a l T) (p : ClockLevel) :
    p ∈ R.tree.forkNodes ↔ p ∈ R.freeSlots ∨ p ∈ T.forkNodes := by
  have h := R.tree.mem_windowForks univ p
  rw [route_clocks hR] at h
  simpa only [Multiset.mem_add,Multiset.mem_coe,CompactTree.mem_windowForks,Set.mem_univ,true_and] using h.symm

theorem route_unique_clocks (h : Unused a T l) (hR : R∈routes a l T) (hT : (T.windowForks univ).Nodup) :
    (R.tree.windowForks univ).Nodup := by
  rw [route_clocks hR,Multiset.nodup_add]
  refine ⟨Multiset.coe_nodup.mpr (freeSlots_unique h hR),hT,?_⟩
  apply Multiset.disjoint_left.mpr
  intro r hr ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset (Multiset.mem_coe.mp hr))
  exact (h.2 z hz).2 ((T.mem_windowForks univ z.2).mp ht).2

end
end SKSharp.Heat.Placement
