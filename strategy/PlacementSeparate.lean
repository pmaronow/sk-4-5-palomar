module
public import PlacementBox
public import PlacementStem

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

def outerSlots : Spine X → Multiset ClockLevel
  | .hole => 0
  | .fork q L S R => q ::ₘ (L.windowForks univ + (outerSlots S + R.windowForks univ))

theorem plug_slots (S : Spine X) (T : CompactTree X) :
    (S.plug T).windowForks univ = outerSlots S + T.windowForks univ := by
  induction S with
  | hole => simp [Spine.plug,outerSlots]
  | fork q L S R ih =>
    simp only [Spine.plug,outerSlots,windowForks,Set.mem_univ,ite_true,CompactForest.windowForks_append,
      CompactForest.windowForks,ih,cons_add]
    congr 1
    ac_rfl

theorem empty_slots {I : Set ClockLevel} (he : ∀ q∈I, q∉cs.windowForks univ) :
    cs.windowForks I=0 :=
  empty_window fun q hq hin => he q hq ((cs.mem_windowForks univ q).mpr ⟨Set.mem_univ _,hin⟩)

theorem avoids {I : Set ClockLevel} (he : ∀ q∈I, q∉outerSlots S) : S.avoidsWindow I := by
  induction S with
  | hole => trivial
  | fork p L S R ih =>
    simp only [outerSlots,Multiset.mem_cons,Multiset.mem_add,not_or] at he
    exact ⟨fun h => (he p h).1 rfl,empty_slots fun q h => (he q h).2.1,
      ih (fun q h => (he q h).2.2.1),empty_slots fun q h => (he q h).2.2.2⟩

theorem separate_slots (hd : ((scalarTwoArms S p L M R T U).windowForks univ).Nodup)
    (hu : u∈T.forkNodes) (hv : v∈U.forkNodes) : SplitSlots u v p S L M R T U := by
  have hT := (T.mem_windowForks univ u).mpr ⟨Set.mem_univ _,hu⟩
  have hU := (U.mem_windowForks univ v).mpr ⟨Set.mem_univ _,hv⟩
  let F := p ::ₘ (outerSlots S + (L.windowForks univ + (M.windowForks univ + R.windowForks univ)))
  have he : (scalarTwoArms S p L M R T U).windowForks univ =
      (T.windowForks univ+U.windowForks univ)+F := by
    simp only [scalarTwoArms,F,plug_slots,windowForks,Set.mem_univ,ite_true,CompactForest.windowForks_append,
      CompactForest.windowForks,add_cons]
    congr 1
    ac_rfl
  rw [he,Multiset.nodup_add,Multiset.nodup_add] at hd
  obtain ⟨⟨h₁,h₂,hd⟩,_,hf⟩ := hd
  have h (q) (hq : q∈({u,v}:Set ClockLevel)) : q∉F := by
    apply Multiset.disjoint_left.mp hf
    rcases hq with rfl|h
    · exact Multiset.mem_add.mpr (Or.inl hT)
    change q=v at h
    exact Multiset.mem_add.mpr (Or.inr (h.symm ▸ hU))
  simp only [F,Multiset.mem_cons,Multiset.mem_add,not_or] at h
  exact ⟨Ne.symm (h u (Set.mem_insert ..)).1,Ne.symm (h v (Set.mem_insert_of_mem u (Set.mem_singleton _))).1,
    avoids fun q hq => (h _ hq).2.1,empty_slots fun q hq => (h _ hq).2.2.1,
    empty_slots fun q hq => (h _ hq).2.2.2.1,empty_slots fun q hq => (h _ hq).2.2.2.2,
    unique_slot h₁ hu,unique_slot h₂ hv,fun h => Multiset.disjoint_left.mp hd
      ((T.mem_windowForks univ v).mpr ⟨Set.mem_univ _,h⟩) hU,
    fun h => Multiset.disjoint_left.mp hd hT ((U.mem_windowForks univ u).mpr ⟨Set.mem_univ _,h⟩)⟩

end
end SKSharp.Heat.Placement
