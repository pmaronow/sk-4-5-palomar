module
public import SKUpper.Route.TaggedSingleChildSameOld
import all SKUpper.Route.TaggedSingleChildSameOld
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.Assemblies.III.TaggedEarlierV3
import SKUpper.Assemblies.III.RouteTiedTaggedDegrees
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper.Route
open private anc_child children through_child meet_gt child_unique
  from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private terminalMeets_of_contraction from SKUpper.Assemblies.III.TaggedEarlierV3
open private CommonTaggedFork from SKUpper.Assemblies.III.RouteTiedTaggedSameContacts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

theorem singleSameFirst_childRoster {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) :
    let U := A.val.first.same (.inl (singleTaggedVertex A))
    let T := U.after.skeleton
    let q := U.keep.vertex (singleTaggedVertex A)
    ∃ e : Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T q},
      ∀ i, onAncestry T (e i).1 (T.terminal i) := by
  intro U T q
  let t := singleTaggedVertex A
  have hp1 : p < (1 : Level) := hp.2
  have hc := singleSameFirst_contact A hp1
  have hq : T.level q = p := hc.level
  have h4 : outgoingCount T q = 4 :=
    (structuralSame_degree A.val.first A.val.firstGeometry t ((singleTaggedVertex_level A).trans_lt hp1)).trans
      (congrArg (· + 2) (singleTaggedVertex_degree A hp))
  let C := taggedVertexChildren T q
  have hNoTerm : Finset.univ.filter (fun i : Fin U.arity => T.terminal i = q) = ∅ := by
    apply Finset.filter_false_of_mem
    intro i _ h
    exact hp1.ne (hq.symm.trans ((congrArg T.level h).symm.trans (T.ends i)))
  have hSize : C.card = 4 := by
    change C.card + (Finset.univ.filter (fun i : Fin U.arity => T.terminal i = q)).card = 4 at h4
    simpa [hNoTerm] using h4
  have hex (i : Fin U.arity) : ∃ c ∈ C, onAncestry T c (T.terminal i) := by
    have hne : q ≠ T.terminal i := fun e => hp1.ne (hq.symm.trans ((congrArg T.level e).trans (T.ends i)))
    exact anc_child T (hc.descends i) hne
  let f : Fin U.arity → {c : Fin (U.after.vertices+1) // c ∈ C} := fun i =>
    ⟨Classical.choose (hex i), (Classical.choose_spec (hex i)).1⟩
  have hAnc (i : Fin U.arity) : onAncestry T (f i).1 (T.terminal i) :=
    (Classical.choose_spec (hex i)).2
  have hinj : Function.Injective f := by
    intro i j e
    by_contra hne
    have hi : legalAddress T (T.terminal i,1) := Or.inl (T.ends i).symm
    have hj : legalAddress T (T.terminal j,1) := Or.inl (T.ends j).symm
    have hf : ↑(f i) ∈ children T q := (f i).2
    have hg : onAncestry T (f i).1 (T.terminal j) := e.symm ▸ hAnc j
    have hl := (meet_gt T q hi hj (through_child T hi hf (hAnc i)).1
      (through_child T hj hf hg).1).2 ⟨(f i).1,hf,hAnc i,hg⟩
    have hm := terminalMeets_of_contraction _ _ _ _ ⟨U.after.contraction⟩ i j
    change pairMeet U.after.original (i,j) = addressMeet T (T.terminal i,1) (T.terminal j,1) at hm
    rw [hq,← hm,hc.meets i j hne] at hl
    exact (lt_irrefl p) hl
  have hCard : Fintype.card (Fin U.arity) = Fintype.card {c : Fin (U.after.vertices+1) // c ∈ C} := by
    rw [Fintype.card_coe,hSize]
    simpa using (Fintype.card_congr (singleSameFirstLabels A)).symm
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj,hCard⟩),hAnc⟩

end SKUpper.Route
