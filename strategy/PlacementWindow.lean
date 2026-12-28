module
public import PlacementComb
public import KScalarSymbolicSlot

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
  theorem window_filter (J : Set ClockLevel) (T : CompactTree X) :
      T.windowForks J = (T.windowForks univ).filter (·∈J) := by
    cases T with
    | leaf _ => simp [windowForks]
    | fork p cs =>
      by_cases hp : p∈J <;> simp [windowForks,hp,forest_window_filter J cs]
  termination_by structural T

  theorem forest_window_filter (J : Set ClockLevel) (cs : CompactForest X) :
      cs.windowForks J = (cs.windowForks univ).filter (·∈J) := by
    cases cs with
    | nil => simp [CompactForest.windowForks]
    | cons T cs =>
      simp only [CompactForest.windowForks,window_filter J T,forest_window_filter J cs,Multiset.filter_add]
  termination_by structural cs
end

theorem window_nodup (J : Set ClockLevel) (hd : (T.windowForks univ).Nodup) :
    (T.windowForks J).Nodup := by rw [window_filter]; exact hd.filter _

theorem unique_slot (hd : (T.windowForks univ).Nodup) (hp : p∈T.forkNodes) :
    T.windowForks {p} = p ::ₘ 0 := by
  have h := window_nodup {p} hd
  apply (Multiset.Nodup.ext h (by simp)).mpr
  intro q
  simp only [mem_windowForks,Set.mem_singleton_iff,Multiset.mem_cons,Multiset.notMem_zero,or_false]
  exact ⟨And.left,fun e => ⟨e,e.symm ▸ hp⟩⟩

theorem route_names (hR : R∈routes a l T) :
    R.tree.labels = (↑(l.map Prod.fst) : Multiset X) + T.labels := by
  induction l generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at hR
    subst R
    simp
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    simp only [Route.cons,ih hr,step_names x u a T hs,List.map_cons,←Multiset.cons_coe,cons_add,add_cons]

mutual
  theorem strict_node (σ : Times) (a : ClockLevel) (T : CompactTree X)
      (ho : StrictAt a (T.retimeClocks σ)) (hp : p ∈ T.forkNodes) : a < σ p := by
    cases T with
    | leaf _ => simp [forkNodes] at hp
    | fork q cs =>
      rw [CompactTree.retimeClocks,strict_fork] at ho
      rw [forkNodes,Finset.mem_insert] at hp
      rcases hp with rfl|h
      · exact ho.1
      exact ho.1.trans (strict_forest_node σ (σ q) cs ho.2 h)
  termination_by structural T

  theorem strict_forest_node (σ : Times) (a : ClockLevel) (cs : CompactForest X)
      (ho : orderedForest a (cs.retimeClocks σ)) (hp : p ∈ forestForkNodes cs) : a < σ p := by
    cases cs with
    | nil => simp [forestForkNodes] at hp
    | cons T cs =>
      rw [CompactForest.retimeClocks,ordered_cons] at ho
      rw [forestForkNodes,Finset.mem_union] at hp
      exact hp.elim (strict_node σ a T ho.1) (strict_forest_node σ a cs ho.2)
  termination_by structural cs
end

theorem inside_avoids {σ : Times} (S : Spine X) (I : Set ClockLevel)
    (ho : (CompactTree.retimeClocks σ (S.plug (.fork p cs))).orderedForks)
    (hp : ∀ q∈I, σ q ≤ σ p) : ∀ q∈I, q∉forestForkNodes cs := by
  rw [Spine.retime_plug,CompactTree.retimeClocks] at ho
  have h : orderedForest (σ p) (cs.retimeClocks σ) := Spine.strict_plug_split _ _ ho
  exact fun q hq hin => (hp q hq).not_gt (strict_forest_node σ _ cs h hin)

end
end SKSharp.Heat.Placement
