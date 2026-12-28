module
public import KScalarSymbolicSlot
public import KScalarTwoArms
public import KNamedScalarCumulantMove

@[expose] public section

open Set MeasureTheory Paper QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open SKSharp.Scalar

variable {X : Type}

theorem orderedForest_weak_append_iff (p : ClockLevel) (L R : CompactForest X) :
    Deletion.OrderedForest p (L.append R) ↔ Deletion.OrderedForest p L ∧ Deletion.OrderedForest p R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append,Deletion.OrderedForest]
  | cons T ts _ ih => simp only [CompactForest.append,Deletion.OrderedForest,ih,and_assoc]

theorem scalarTwoArms_ordered_split (a p : ClockLevel) (S : Spine X) (L M R : CompactForest X)
    (T U : CompactTree X) (h : Deletion.Ordered a (scalarTwoArms S p L M R T U)) :
    scalarSpineOrdered a S ∧ S.cut a≤p ∧ Deletion.Ordered p T ∧ Deletion.Ordered p U := by
  have hp := S.ordered_plug_split a (.fork p (L.append (.cons T (M.append (.cons U R))))) h
  have hF := (orderedForest_weak_append_iff p L (.cons T (M.append (.cons U R)))).mp hp.2.2
  have hU := (orderedForest_weak_append_iff p M (.cons U R)).mp hF.2.2
  exact ⟨hp.1,hp.2.1,hF.2.1,hU.2.1⟩

theorem CompactTree.retime_update_two_comp (T : CompactTree X) (σ φ : ClockLevel → ClockLevel)
    (u v x y : ClockLevel) :
    (T.retimeClocks (Function.update (Function.update σ u x) v y)).retimeClocks φ =
      T.retimeClocks (Function.update (Function.update (φ ∘ σ) u (φ x)) v (φ y)) := by
  rw [CompactTree.retime_update_comp]
  congr 1
  funext p
  by_cases h : p=v
  · subst p; simp only [Function.update_self]
  · rw [Function.update_of_ne h,Function.update_of_ne h,Function.comp_apply]
    by_cases he : p=u
    · subst p; simp only [Function.update_self]
    · simp only [Function.update_of_ne he,Function.comp_apply]

set_option maxHeartbeats 900000 in
theorem scalarTwoArms_retime_update (σ : ClockLevel → ClockLevel) (u v x y p : ClockLevel)
    (hpu : p≠u) (hpv : p≠v)
    (S : Spine X) (L M R : CompactForest X) (T U : CompactTree X)
    (hS : S.avoidsWindow {u,v}) (hL : L.windowForks {u,v}=0)
    (hM : M.windowForks {u,v}=0) (hR : R.windowForks {u,v}=0)
    (hTv : v∉T.forkNodes) (hUu : u∉U.forkNodes) :
    (scalarTwoArms S p L M R T U).retimeClocks (Function.update (Function.update σ u x) v y) =
      scalarTwoArms (S.retimeClocks σ) (σ p) (L.retimeClocks σ) (M.retimeClocks σ) (R.retimeClocks σ)
        (T.retimeClocks (Function.update σ u x)) (U.retimeClocks (Function.update σ v y)) := by
  let f := Function.update (Function.update σ u x) v y
  have hf (z : ClockLevel) (hz : z∉({u,v}:Set ClockLevel)) : f z=σ z := by
    have hzu : z≠u := fun h => hz (h.symm ▸ mem_insert u ({v}:Set ClockLevel))
    have hzv : z≠v := fun h => hz (h.symm ▸ mem_insert_of_mem u (mem_singleton v))
    exact (Function.update_of_ne hzv y _).trans (Function.update_of_ne hzu x σ)
  have hTf : T.retimeClocks f=T.retimeClocks (Function.update σ u x) :=
    Placement.update_old (Function.update σ u x) y hTv
  have hUf : U.retimeClocks f=U.retimeClocks (Function.update σ v y) := by
    apply U.retime_congr_forkNodes
    intro z hz
    by_cases he : z=v
    · subst z; simp only [f,Function.update_self]
    · have hzu : z≠u := fun hu => hUu (hu ▸ hz)
      unfold f
      rw [Function.update_of_ne he,Function.update_of_ne he,Function.update_of_ne hzu]
  unfold scalarTwoArms
  change (S.plug (.fork p (L.append (.cons T (M.append (.cons U R)))))).retimeClocks f = _
  rw [Spine.retime_plug,S.retime_congr_of_avoidsWindow f σ hf hS]
  simp only [CompactTree.retimeClocks,CompactForest.retime_append,CompactForest.retimeClocks,hTf,hUf]
  rw [show f p=σ p from (Function.update_of_ne hpv y _).trans (Function.update_of_ne hpu x σ),
    CompactForest.retime_congr_of_window_empty f σ hf L hL,CompactForest.retime_congr_of_window_empty f σ hf M hM,
    CompactForest.retime_congr_of_window_empty f σ hf R hR]

end
end SKSharp.Heat
