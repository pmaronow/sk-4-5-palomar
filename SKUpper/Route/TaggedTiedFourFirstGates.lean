module
public import SKUpper.Route.TaggedTiedFourAddressGates
public import SKUpper.Route.TaggedTiedFourOldSamePrice
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.Assemblies.III.RouteTiedTaggedFresh
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical

namespace SKUpper.Route

open TaggedEarlierV3
open EarlierFirstLaterRankLaw (laterRanks)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def taggedTiedFirstBeforeGate {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (u : A.val.FirstChoice) : Prop :=
  let T := A.val.base.skeleton
  let i := (A.val.base.contraction.point [.advance]).1
  match u with
  | .oldPair _ _ _ => True
  | .oldFresh l c => addressMeet T (T.terminal l,1) (choiceAddress D T c) = p
  | .separate c e => addressMeet T (choiceAddress D T c) (choiceAddress D T e) = p ∧
      c ∈ laterRanks D T i ∧ e ∈ laterRanks D T i
  | .same c => choiceAddress D T c = (i,p)
  | .branch _ _ => False

theorem taggedTiedFirstBeforeGate_iff {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (hp : p < 1) (u : A.val.FirstChoice)
    (hu : currentMoveLegal (D := D) A.val.base u) :
    let U := u.apply A.val.first
    atOriginalTag U.after (U.first,U.second) p ↔ taggedTiedFirstBeforeGate A u := by
  intro U
  let t := (A.val.base.contraction.point [.advance]).1
  obtain ⟨i,hpoint,hlev,named⟩ := tiedOriginalNamesAt A
  have hEq : t = i := congrArg Prod.fst hpoint
  have atT : OriginalNamesAt A.val.base t := hEq.symm ▸ named
  have hT : A.val.base.skeleton.level t = p := hEq.symm ▸ hlev
  have reaches (l : Fin 4) : onAncestry A.val.base.skeleton t (A.val.base.skeleton.terminal l) :=
    (commonTaggedFork_protected A).descends l
  cases u with
  | oldPair l j hne =>
    exact iff_true_intro (tiedFirstOld_atOriginalTag A l j hne)
  | oldFresh l c =>
    exact (oldFresh_atOriginalTag_iff A.val.firstGeometry atT hT l c hu).trans
      (and_iff_left (reaches l))
  | separate c e =>
    exact taggedTiedSeparate_atOriginalTag_iff A.val.firstGeometry atT hT hp c e hu.1 hu.2
  | same c =>
    exact same_atOriginalTag_iff A.val.firstGeometry atT hT c hu
  | branch c w =>
    exact (show False from hu).elim

theorem restrictedTiedMoment_eq_bothBeforeAddressGates {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4) (hp : p < 1)
    (hatom : ∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z) :
    restrictedScalarJointMoment D A.val a b p p =
      oldAndCurrentIntegral (D := D) A.val.base (fun u =>
        let U := u.apply A.val.first
        if taggedTiedFirstBeforeGate A u then
          oldAndCurrentIntegral (D := D) U.after (taggedTiedSecondReadOnAddresses A a b u)
        else 0) := by
  rw [restrictedTiedMoment_eq_allAddressGates A a b hp hatom]
  apply oldAndCurrentIntegral_congr A.val.base (by decide)
  intro u hu
  exact if_congr (taggedTiedFirstBeforeGate_iff A hp u hu) rfl rfl

end SKUpper.Route
