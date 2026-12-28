module
public import SKUpper.MarkedAdapters.NativeCanonicalPairPayoffV4
public import SKUpper.Marked.MarkedPromotionLaw
public import SKUpper.Marked.FutureStem
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import SKUpper.Joint.MarkedAddresses
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy MeasureTheory ProbabilityTheory QuantitativePaper Set

set_option maxHeartbeats 1500000

namespace SKUpper.Marked

open SourceConstruction

open private keep_terminal_address meet_to_terminal_of_path path_of_meet_to_terminal
  from SKUpper.MarkedAdapters.RoundedRankGeometryV4

structure PhysicalAddressResolutionV4 {k l : ℕ} (H : HistoryTree k)
    (b : Fin l → TreeAddress H.vertices) where
  after : HistoryTree k
  keep : KeepsHistory H after
  vertex : Fin l → Fin (after.vertices+1)
  location : ∀ t, keep.point (b t) = (vertex t,after.skeleton.level (vertex t))
  spin : ∀ i, keep.spin i = i
  observations : ∀ {m s : ℕ} (R : CascadeRow m), AdmissibleRow R →
    ∀ (path : Fin s → Fin k) (mark : Fin s → Level),
      observedTreeLaw R after.original path mark = observedTreeLaw R H.original path mark

private def identityKeep {k : ℕ} (H : HistoryTree k) : KeepsHistory H H where
  spin := id
  spin_injective := Function.injective_id
  vertex := id
  vertex_key := fun _ => rfl
  point := id
  point_injective := fun _ _ _ _ h => h
  keep_vertex := fun _ => rfl
  same_time := fun _ _ => rfl
  legality := fun _ h => h
  ancestry := fun _ _ _ _ => rfl
  terminals := fun _ => rfl

private def singleAddressResolutionV4 {k : ℕ} (H : HistoryTree k)
    (b : TreeAddress H.vertices) (hb : legalAddress H.skeleton b) :
    PhysicalAddressResolutionV4 H (fun _ : Fin 1 => b) := by
  by_cases e : b.2 = H.skeleton.level b.1
  · exact ⟨H,identityKeep H,fun _ => b.1,fun _ => Prod.ext rfl e,
      fun _ => rfl, fun _ _ _ _ => rfl⟩
  · have h : b.2 ∈ Ioo (H.skeleton.level (H.skeleton.parent b.1)) (H.skeleton.level b.1) :=
      hb.resolve_left e
    let Q := Subdivision.nativePromotion H b h.1 h.2
    refine ⟨Q.after,Q.keep,fun _ => Q.inserted,fun _ => Q.position,Q.spin,?_⟩
    intro m s R hR path mark
    have hObs := Subdivision.nativePromotion_observations H b h.1 h.2
      rowPathCompositionV3 m s R hR path mark
    change (observedTreeLaw R Q.after.original (Q.keep.spin ∘ path) mark).map
      (fun z => (z.1,z.2.1 ∘ Q.keep.spin,z.2.2)) = _ at hObs
    have hId : Q.keep.spin = id := funext Q.spin
    rw [hId,Function.id_comp] at hObs
    have hread : (fun z : ObservedTreeSample m k s => (z.1,z.2.1 ∘ id,z.2.2)) = id := by
      funext z
      rfl
    rw [hread,Measure.map_id] at hObs
    exact hObs

@[no_expose] def twoAddressResolutionV4 {k : ℕ} (H : HistoryTree k) (a b : TreeAddress H.vertices)
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b) :
    PhysicalAddressResolutionV4 H (![a,b]) := by
  let S := singleAddressResolutionV4 H a ha
  let T := singleAddressResolutionV4 S.after (S.keep.point b) (S.keep.legality b hb)
  let K := composeKeep S.keep T.keep
  let v := T.keep.vertex (S.vertex 0)
  let w := T.vertex 0
  refine ⟨T.after,K,![v,w],?_,?_,?_⟩
  · intro t
    fin_cases t
    · change T.keep.point (S.keep.point a) = (v,T.after.skeleton.level v)
      rw [S.location 0]
      exact T.keep.keep_vertex _
    · exact T.location 0
  · intro i
    change T.keep.spin (S.keep.spin i) = i
    rw [S.spin i,T.spin i]
  · intro m s R hr path mark
    exact (T.observations R hr path mark).trans (S.observations R hr path mark)

private theorem keptDescendant {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (S : KeepsHistory H J) (b : TreeAddress H.vertices) (hb : legalAddress H.skeleton b)
    (i : Fin k) (hi : onAncestry H.skeleton b.1 (H.skeleton.terminal i)) :
    onAncestry J.skeleton (S.point b).1 (J.skeleton.terminal (S.spin i)) := by
  have ht : legalAddress H.skeleton (H.skeleton.terminal i,1) := Or.inl (H.skeleton.ends i).symm
  have he := S.ancestry b (H.skeleton.terminal i,1) hb ht
  rw [keep_terminal_address S, meet_to_terminal_of_path H.skeleton _ _ hi, ← S.same_time b hb] at he
  exact path_of_meet_to_terminal J.skeleton _ _ (J.skeleton.ends _) (S.legality b hb) he

end SKUpper.Marked
