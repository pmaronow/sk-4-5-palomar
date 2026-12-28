module
public import HeatNamedCharge
public import HeatFarNormal

@[expose] public section

open Set Filter MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.CompactTree
noncomputable section

variable {X : Type}

theorem trim_selected {T : CompactTree X} (ho : T.orderedForks) (hd : T.labels.Nodup)
    (M : Finset X) (hM : M.Nonempty) (hsub : ∀ x∈M, x∈T.labels) :
    ∃ U : CompactTree X, T.trimKeep (fun x => x∈M)=some U ∧ U.labels=M.val ∧
      U.orderedForks ∧ U.Reduced ∧ U.forkNodes⊆T.forkNodes := by
  let keep (x : X) := x∈M
  let inst : DecidablePred keep := fun z => Classical.propDecidable (keep z)
  cases h : T.trimKeep keep with
  | none =>
    obtain ⟨x,hx⟩ := hM
    have hx' : x∈@Multiset.filter X keep inst T.labels :=
      (@Multiset.mem_filter X keep inst x T.labels).mpr ⟨hsub x hx,hx⟩
    rw [trimKeep_none_label_filter keep T h] at hx'
    exact False.elim (Multiset.notMem_zero _ hx')
  | some U =>
    have H := trimKeep_facts keep 0 T ho U h
    have h₁ : U.labels.Nodup := H.labels ▸ @Multiset.Nodup.filter X keep inst T.labels hd
    have hh : ∀ x, x∈U.labels ↔ x∈M.val := by
      intro x
      rw [H.labels,@Multiset.mem_filter X keep inst x T.labels]
      exact ⟨And.right,fun hx => ⟨hsub x hx,hx⟩⟩
    exact ⟨U,rfl,le_antisymm ((Multiset.le_iff_subset h₁).2 fun _ => hh _ |>.mp)
      ((Multiset.le_iff_subset M.nodup).2 fun _ => hh _ |>.mpr),H.ordered,H.reduced,H.levels⟩

theorem plug_forkNodes (S : Spine X) (T : CompactTree X) : T.forkNodes⊆(S.plug T).forkNodes := by
  induction S with
  | hole => exact le_rfl
  | fork p L S R ih =>
    intro z hz
    change z∈insert p (forestForkNodes (L.append (.cons (S.plug T) R)))
    rw [CompactForest.forkNodes_append,forestForkNodes]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _ (ih hz)))

theorem sharedLevel_mem {T : CompactTree X} (hd : T.labels.Nodup) {x y : X}
    (hx : x∈T.labels) (hy : y∈T.labels) (hS : ¬T.shareLeaf x y) :
    T.sharedLevel x y∈T.forkNodes := by
  obtain ⟨S,p,P,U,V,hT,hU,hV,hUV,hxU,hyV,hp⟩ := splitPair_fork T hd hx hy hS
  rw [hp,hT]
  exact plug_forkNodes S (.fork p P) (Finset.mem_insert_self ..)

end
end SKSharp.Heat.CompactTree
