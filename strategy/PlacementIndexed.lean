module
public import PlacementSeparate

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

open SKSharp.Scalar Deletion

variable {σ : Times} {S : Spine X} {L M R : CompactForest X} {U : CompactTree X}

open SKSharp.Thermal

variable {n : ℕ} {B : Fin n → CompactTree X}

theorem index_cut (B : Fin n → CompactTree X) (i : Fin n) :
    ∃ L R : CompactForest X, indexedForest B = L.append (.cons (B i) R) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨.nil,indexedForest (fun j : Fin n => B j.succ),rfl⟩
    | succ i =>
      obtain ⟨L,R,h⟩ := ih (fun j => B j.succ) i
      exact ⟨.cons (B 0) L,R,congrArg (CompactForest.cons (B 0)) h⟩

theorem index_pair (B : Fin n → CompactTree X) {i j : Fin n} (hij : i<j) :
    ∃ L M R : CompactForest X, indexedForest B = L.append (.cons (B i) (M.append (.cons (B j) R))) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        obtain ⟨M,R,h⟩ := index_cut (fun k => B k.succ) j
        exact ⟨.nil,M,R,congrArg (CompactForest.cons (B 0)) h⟩
      | succ i =>
        obtain ⟨L,M,R,h⟩ := ih (fun k => B k.succ) (Fin.succ_lt_succ_iff.mp hij)
        exact ⟨.cons (B 0) L,M,R,congrArg (CompactForest.cons (B 0)) h⟩

theorem indexed_node (B : Fin n → CompactTree X) (i : Fin n) (hu : u∈(B i).forkNodes) :
    u∈forestForkNodes (indexedForest B) := by
  obtain ⟨L,R,h⟩ := index_cut B i
  suffices u ∈ (indexedForest B).windowForks univ from
    ((indexedForest B).mem_windowForks _ _ |>.mp this).2
  rw [h,CompactForest.windowForks_append,CompactForest.windowForks]
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl
    (((B i).mem_windowForks univ _).mpr ⟨Set.mem_univ _,hu⟩))))

theorem Frame.slot {A : CompactTree X} {x y : X} {a : ClockLevel} {l : List (X × ClockLevel)}
    {r : Route X} (hf : Frame r.tree p A x y S B) (hr : r∈routes a l A)
    {i : Fin n} (hu : u∈(B i).forkNodes) : u∈r.freeSlots := by
  have hm := indexed_node B i hu
  have hT : u∈r.tree.forkNodes := by
    rw [hf.plug]
    apply ((S.plug (.fork p (indexedForest B))).mem_windowForks univ u).mp ?_ |>.2
    rw [plug_slots,windowForks,ite_eq_left (Set.mem_univ _)]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem ((indexedForest B).mem_windowForks _ _
      |>.mpr ⟨Set.mem_univ _,hm⟩)))
  exact ((route_has_slot hr u).mp hT).resolve_right (fun h => hf.late _ h hm)

theorem Frame.separate {A : CompactTree X} {x y : X}
    (hf : Frame T p A x y S B) {i j : Fin n} (hij : i<j)
    (hu : u∈(B i).forkNodes) (hv : v∈(B j).forkNodes) :
    ∃ L M R, T=scalarTwoArms S p L M R (B i) (B j) ∧ SplitSlots u v p S L M R (B i) (B j) := by
  obtain ⟨L,M,R,h⟩ := index_pair B hij
  have he : T=scalarTwoArms S p L M R (B i) (B j) := by rw [hf.plug,h]; rfl
  exact ⟨L,M,R,he,separate_slots (he ▸ hf.levels) hu hv⟩

end
end SKSharp.Heat.Placement
