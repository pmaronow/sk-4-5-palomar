module
public import SKUpper.Route.Marked.ClockRefinedCommonContact
public import SKUpper.Route.Marked.ClockChargeEndpointCoherence
public import FourPapersCommon.FiniteObservationTerminalList
import Mathlib.Data.List.Nodup

@[expose] public section
noncomputable section
open Set FourPapersCommon FiniteTerminalGenealogy SKUpper.Marked
namespace SKUpper.Route.MarkedHeat

theorem occurrence_nodup {d : ℕ} (T : FiniteTerminalGenealogy d) : (observationLeaves T).Nodup := by
  induction T with
  | leaf => simp [observationLeaves]
  | advance T ih => exact ih
  | fork T U ht hu =>
    change ((observationLeaves T).map Sum.inl ++ (observationLeaves U).map Sum.inr).Nodup
    apply List.nodup_append'.mpr
    refine ⟨ht.map Sum.inl_injective,hu.map Sum.inr_injective,?_⟩
    intro a ha hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,e⟩ := List.mem_map.mp hb
    cases e

theorem occurrence_mem {d : ℕ} (T : FiniteTerminalGenealogy d) (i : ObservationLeaf T) :
    i ∈ observationLeaves T := by
  induction T with
  | leaf => cases i; simp [observationLeaves]
  | advance T h => exact h i
  | fork T U h g =>
    cases i with
    | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (h i))
    | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (g i))

def clockOccurrenceLabel {k : ℕ} (G : OriginalTree k) : Fin (observationLeaves G.tree).length ≃ Fin k :=
  (Equiv.ofBijective (observationLeaves G.tree).get
    ⟨(occurrence_nodup _).injective_get,fun i => List.mem_iff_get.mp (occurrence_mem _ i)⟩).trans G.labels.symm

theorem clockOccurrenceLabel_reads {k : ℕ} (G : OriginalTree k) (p : Fin (observationLeaves G.tree).length) :
    G.labels (clockOccurrenceLabel G p) = (observationLeaves G.tree)[p.val] := G.labels.apply_symm_apply _

private theorem norm_point {v k : ℕ} (T : MarkedSkeleton v k) (a : TreeAddress v) (u : Fin (v+1))
    (ha : onAncestry T a.1 u) (lo : T.level (T.parent a.1) ≤ a.2) (hi : a.2 ≤ T.level a.1) :
    let b := clockAddressNormalize T a
    onAncestry T b.1 u ∧ T.level (T.parent b.1) ≤ b.2 ∧ b.2 ≤ T.level b.1 ∧ b.2 = a.2 := by
  intro b
  by_cases he : a.2 = T.level (T.parent a.1)
  · have hh : b = (T.parent a.1,a.2) := ite_eq_left he
    rw [hh]
    have hp : T.level (T.parent (T.parent a.1)) ≤ T.level (T.parent a.1) := by
      by_cases e : T.parent a.1 = 0
      · rw [e,T.rootParent]
      · exact (T.parentEarlier _ e).2.le
    exact ⟨Subdivision.ancestry_trans T (Subdivision.ancestry_parent T _) ha,hp.trans_eq he.symm,he.le,rfl⟩
  · have hh : b = a := ite_eq_right he
    rw [hh]
    exact ⟨ha,lo,hi,rfl⟩

theorem ClockRefinementGrid.vertexAddress_normalized_commonLevel {fixed : Set Level} {M : RetainedMesh fixed} {j : ℕ}
    (C : ClockRefinementGrid M j) {k : ℕ} (H : HistoryTree k) (v w : FiniteCascadeRecordVertex (C.refine H.original).tree) :
    let G := C.refine H.original
    let a := C.vertexAddress H H.original.tree []
    G.level (finiteCascadeCommonPathDepth G.tree v w) =
      addressMeet H.skeleton (clockAddressNormalize H.skeleton (a v)) (clockAddressNormalize H.skeleton (a w)) := by
  intro G a
  let i := clockVertexLabel G v
  let l := clockVertexLabel G w
  obtain ⟨hv,lo,hi,_⟩ := C.vertexAddress_on_descendant H v i (clockVertexLabel_carries G v)
  obtain ⟨hw,bl,bu,_⟩ := C.vertexAddress_on_descendant H w l (clockVertexLabel_carries G w)
  obtain ⟨hv',lo',hi',ve⟩ := norm_point H.skeleton (a v) _ hv lo hi
  obtain ⟨hw',bl',bu',we⟩ := norm_point H.skeleton (a w) _ hw bl bu
  rw [C.vertexAddress_commonLevel]
  have h₁ := addressMeet_eq_clip_descendant_contact H.skeleton (a v) (a w) _ _ hv hw lo hi bl bu
  have h₂ := addressMeet_eq_clip_descendant_contact H.skeleton _ _ _ _ hv' hw' lo' hi' bl' bu'
  rw [ve,we] at h₂
  exact h₁.trans h₂.symm

end SKUpper.Route.MarkedHeat
