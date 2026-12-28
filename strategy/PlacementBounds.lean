module
public import Placement

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

def Draw.degree : Draw → ℕ
  | .join _ k => k
  | _ => 0

structure StepBound (s : Draw) (u a : ClockLevel) (I : Finset ClockLevel) (m : ℕ)
    (I' : Finset ClockLevel) (m' : ℕ) : Prop where
  size : m' ≤ m+2
  degree : s.degree ≤ m
  support : I' ⊆ insert u I
  reads : s.slots ⊆ insert u (insert a I)
  fresh : ∀ r∈s.fresh, r=u

private theorem fork_bound {s : Draw} {d : CompactForest X}
    (h : StepBound s u p (forestForkNodes cs) cs.size (forestForkNodes d) d.size) :
    StepBound s u a (forkNodes (.fork p cs)) (CompactTree.fork p cs).size
      (forkNodes (.fork p d)) (CompactTree.fork p d).size := by
  simp only [forkNodes,CompactTree.size]
  refine ⟨by have := h.size; omega,by have := h.degree; omega,?_,?_,h.fresh⟩
  · intro r hr
    simp only [Finset.mem_insert] at hr ⊢
    rcases hr with rfl|hr
    · exact Or.inr (Or.inl rfl)
    have h' := Finset.mem_insert.mp (h.support hr)
    tauto
  · intro r hr
    have h' := h.reads hr
    simp only [Finset.mem_insert] at h' ⊢
    tauto

private theorem add_bound {s : Draw} {I I' J : Finset ClockLevel} {k k' m : ℕ}
    (h : StepBound s u a I k I' k') :
    StepBound s u a (I ∪ J) (k+m) (I' ∪ J) (k'+m) := by
  refine ⟨by have := h.size; omega,by have := h.degree; omega,?_,?_,h.fresh⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with hr|hr
    · have h' := h.support hr
      simp only [Finset.mem_insert,Finset.mem_union] at h' ⊢
      tauto
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hr)
  · intro r hr
    have h' := h.reads hr
    simp only [Finset.mem_insert,Finset.mem_union] at h' ⊢
    tauto

mutual
  theorem step_bound {x : X} {u a : ClockLevel} (T : CompactTree X) {s : Step (CompactTree X)}
      (h : s∈steps x u a T) : StepBound s.draw u a T.forkNodes T.size s.result.forkNodes s.result.size := by
    cases T with
    | leaf A =>
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> constructor <;>
        simp [Draw.degree,Draw.slots,Draw.fresh,CompactTree.size,CompactForest.size,branchAt,twig,forkNodes,forestForkNodes]
    | fork p cs =>
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with ⟨d,hd,rfl⟩|rfl|rfl
      · exact fork_bound (forest_bound cs hd)
      · constructor <;>
          simp [Draw.degree,Draw.slots,Draw.fresh,CompactTree.size,CompactForest.size,twig,forkNodes,forestForkNodes]
        all_goals have := cs.length_le_size; omega
      · constructor <;>
          simp [Draw.degree,Draw.slots,Draw.fresh,CompactTree.size,CompactForest.size,branchAt,twig,forkNodes,forestForkNodes]
        all_goals omega
  termination_by structural T

  theorem forest_bound {x : X} {u a : ClockLevel} (cs : CompactForest X) {s : Step (CompactForest X)}
      (h : s∈forestSteps x u a cs) :
      StepBound s.draw u a (forestForkNodes cs) cs.size (forestForkNodes s.result) s.result.size := by
    cases cs with
    | nil => simp [forestSteps] at h
    | cons T cs =>
      simp only [forestSteps,List.mem_append,List.mem_map] at h
      rcases h with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
      · exact add_bound (step_bound T hd)
      · simp only [Step.map,forestForkNodes,CompactForest.size]
        rw [Finset.union_comm T.forkNodes,Finset.union_comm T.forkNodes,Nat.add_comm T.size,Nat.add_comm T.size]
        exact add_bound (forest_bound cs hd)
  termination_by structural cs
end

end
end SKSharp.Heat.Placement
