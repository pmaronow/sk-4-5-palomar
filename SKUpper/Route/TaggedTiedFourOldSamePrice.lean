module
public import SKUpper.Route.TaggedTiedFourOldSame
public import SKUpper.Assemblies.III.RouteTiedTaggedDegrees
import all SKUpper.Route.TaggedTiedFourOldSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.TaggedEarlierV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open scoped Classical BigOperators

namespace SKUpper.Route

open Marked TaggedEarlierV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem tiedFirstOld_atOriginalTag {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (i j : Fin 4) (hne : i ≠ j) :
    let U := A.val.first.oldPair i j hne
    atOriginalTag U.after (U.first,U.second) p := by
  intro U
  obtain ⟨a,point,lev,tag⟩ := tiedOriginalNamesAt A
  have eq : (A.val.base.contraction.point [.advance]).1 = a := congrArg Prod.fst point
  have orig := commonTaggedFork_protected A
  rw [eq] at orig
  have kept := commonTaggedFork_oldPair A.val.firstGeometry orig i j hne
  have hMarks := (A.val.firstGeometry.1 i j hne).2.2.2
  have keptTag := tag.keep U hMarks (fun _ hm => by simp at hm)
  have hm := kept.meets U.first U.second U.distinct
  have tested := commonPointGeometry U.after.contraction U.first U.second
  have hv := ancestor_eq_of_level_eq tested.2.1 (kept.descends U.first)
    (tested.1.trans (hm.trans kept.level.symm))
  exact (keptTag.tag_iff U.first U.second p).2 ⟨hm,hv⟩

theorem tiedOldSame_pricedContribution {D : Trial} {p : Level}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (hp : p ∈ physicalInterior) (A : protectedAppendsChoice D p p)
    (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p)
    (i j : Fin 4) (hne : i ≠ j) :
    let u : A.val.FirstChoice := .oldPair i j hne
    let U := u.apply A.val.first
    let R := responseScalarRow D
    let a := varianceMap D p
    let T := rowTerminalFromV3 R a
    let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
    (if atOriginalTag U.after (U.first,U.second) p then
      restrictedSecondMoment A.val 0 1 p u else 0) -
    (if atOriginalTag U.after (U.first,U.second) p then
      restrictedSecondMomentWithoutSame A.val 0 1 p u else 0) =
      3 * cdf D p ^ 2 * ∫ x, (∫ s : TaggedFourSpins, tiedOldSigns i j (fourOldSpinVector s)
        ∂((T x).prod (T x)).prod ((T x).prod (T x))) *
        (∫ s, Paper.spinSign (s 0) ∂T x)^2 ∂μ := by
  intro u U R a T μ
  have ht : atOriginalTag U.after (U.first,U.second) p := tiedFirstOld_atOriginalTag A i j hne
  obtain ⟨z,hpoint,_,degree⟩ := protected_tie_degree A hp.1 hp.2
  have zEq : (A.val.base.contraction.point [.advance]).1 = z := congrArg Prod.fst hpoint
  have degreeAfter :
      outgoingCount U.after.skeleton
        (U.keep.vertex (A.val.base.contraction.point [.advance]).1) = 4 := by
    rw [zEq]
    exact ((EarlierFirstLaterSubtree.oldPair_keeps_laterSubtree A.val.firstGeometry z i j hne).degree
      z (Subdivision.ancestry_refl _ _)).trans degree
  rw [ite_eq_left ht,ite_eq_left ht,restrictedTiedSecondMoment_eq_updatedSameAtom A 0 1 u trivial hatom]
  rw [degreeAfter]
  have moment := tiedOldSame_scalarMoment_eq clock hp.2 A i j hne
  dsimp only at moment
  rw [show scalarPairMoment D
      (A.val.summand u (.same (.inl (U.keep.vertex (A.val.base.contraction.point [.advance]).1))))
      0 1 {0,1,2} = scalarPairMoment D (tiedOldSameSummand A i j hne) 0 1 {0,1,2} from rfl,
    moment]
  norm_num
  exact Or.inl rfl

end SKUpper.Route
