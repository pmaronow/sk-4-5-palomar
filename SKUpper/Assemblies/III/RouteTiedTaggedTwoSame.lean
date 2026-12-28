module
public import SKUpper.Assemblies.III.RouteTiedTaggedSame
public import SKUpper.Assemblies.III.RouteTiedTaggedDegrees
import all SKUpper.Assemblies.III.RouteTiedTaggedSame

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Classical ENNReal BigOperators

namespace SKUpper.Route
open TaggedEarlierV3 TaggedLaterV3 Marked

private def firstTaggedValue {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4) (u : A.val.FirstChoice) : ℝ :=
  let U := u.apply A.val.first
  if atOriginalTag U.after (U.first,U.second) p then restrictedSecondMoment A.val a b p u else 0

def restrictedTiedMomentWithoutFirstSame {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4) : ℝ :=
  oldAndCurrentIntegral (D := D) A.val.base (fun u =>
    match u with
    | .same _ => 0
    | _ => firstTaggedValue A a b u)

theorem restrictedTiedMoment_splitFirstSame {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hatom : ∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z) :
    let i := (A.val.base.contraction.point [.advance]).1
    let u : A.val.FirstChoice := .same (.inl i)
    let U := u.apply A.val.first
    let j := U.keep.vertex i
    restrictedScalarJointMoment D A.val a b p p =
      restrictedTiedMomentWithoutFirstSame A a b +
        3 * cdf D p ^ 2 * restrictedSecondMomentWithoutSame A.val a b p u +
        15 * cdf D p ^ 4 *
          scalarPairMoment D (A.val.summand u (.same (.inl j))) a b {0,1,2} := by
  intro i u U j
  obtain ⟨i',pnt,level,named⟩ := tiedOriginalNamesAt A
  have ei : i = i' := congrArg Prod.fst pnt
  have hi : A.val.base.skeleton.level i = p := (congrArg A.val.base.skeleton.level ei).trans level
  have named' : OriginalNamesAt A.val.base i := ei.symm ▸ named
  obtain ⟨k,pk,_,deg⟩ := protected_tie_degree A hp₀ hp₁
  have di : outgoingCount A.val.base.skeleton i = 4 :=
    (congrArg (outgoingCount A.val.base.skeleton) (congrArg Prod.fst pk)).trans deg
  have dj : outgoingCount U.after.skeleton j = 6 := by
    change outgoingCount (A.val.first.same (.inl i)).after.skeleton
      ((A.val.first.same (.inl i)).keep.vertex i) = 6
    rw [structuralSame_degree A.val.first A.val.firstGeometry i (hi.trans_lt hp₁), di]
  have hinner := restrictedTiedSecondMoment_eq_updatedSameAtom A a b u
    (by change legalChoice D A.val.base.skeleton (.inl i); trivial) (hatom p)
  change restrictedSecondMoment A.val a b p u =
    restrictedSecondMomentWithoutSame A.val a b p u +
      ((outgoingCount U.after.skeleton j : ℝ) - 1) * cdf D p ^ 2 *
        scalarPairMoment D (A.val.summand u (.same (.inl j))) a b {0,1,2} at hinner
  rw [dj] at hinner
  have hout := taggedSameIntegral_eq_structuralAtom (by decide : 0 < 4) A.val.firstGeometry
    named' hi (hatom p) (fun c => restrictedSecondMoment A.val a b p (.same c))
  rw [di] at hout
  rw [restrictedMoment_firstTag A.val a b p p hatom]
  change oldAndCurrentIntegral (D := D) A.val.base (firstTaggedValue A a b) = _
  have split : oldAndCurrentIntegral (D := D) A.val.base (firstTaggedValue A a b) =
      restrictedTiedMomentWithoutFirstSame A a b +
        ∫ c, cdf D (choiceAddress D A.val.base.skeleton c).2 *
          (let B := A.val.first.same c
          if atOriginalTag B.after (B.first,B.second) p then
            restrictedSecondMoment A.val a b p (.same c) else 0)
          ∂addressRankMeasure D A.val.base.skeleton := by
    unfold restrictedTiedMomentWithoutFirstSame oldAndCurrentIntegral firstTaggedValue
    dsimp only
    simp only [mul_zero, integral_zero, add_zero]
    rfl
  rw [split,hout]
  change restrictedTiedMomentWithoutFirstSame A a b + (↑(4 : ℕ) - 1) * cdf D p ^ 2 *
      restrictedSecondMoment A.val a b p u = _
  rw [hinner]
  push_cast
  ring

@[expose] def TiedProtectedRemainingAfterSameStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : protectedAppendsChoice D p p,
        let i := (A.val.base.contraction.point [.advance]).1
        let u : A.val.FirstChoice := .same (.inl i)
        let U := u.apply A.val.first
        let j := U.keep.vertex i
        restrictedTiedMomentWithoutFirstSame A 0 1 +
          3 * cdf D p ^ 2 * restrictedSecondMomentWithoutSame A.val 0 1 p u =
          scalarColumnTransition D 0 (varianceMap D p) (fourChildTrace D p) 0 -
            15 * cdf D p ^ 4 *
              scalarPairMoment D (A.val.summand u (.same (.inl j))) 0 1 {0,1,2}

theorem tiedProtectedGrouping_of_remainingAfterSame
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (remaining : TiedProtectedRemainingAfterSameStatement) : TiedProtectedGroupingV3Statement := by
  intro D K tag htag hD p hp A
  have rank := (source.2.2.2 D K tag ⟨hD.1,hD.2.1,hD⟩ htag).1
  rw [restrictedTiedMoment_splitFirstSame A 0 1 hp.2.1 hp.2.2 rank]
  have h := remaining D K tag htag hD p hp A
  dsimp only at h
  rw [h, sub_add_cancel]

theorem taggedJointLaterV3_of_remainingAfterSame
    (flow : PhysicalColumnScalarFlowProductStatement) (variance : VarianceMapTransportStatement)
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (single : SingleForkGroupingV3Statement) (strict : StrictProtectedGroupingV3Statement)
    (remaining : TiedProtectedRemainingAfterSameStatement) : TaggedJointLaterMomentV2Statement :=
  taggedJointLaterV3_of_child_groups flow variance single strict
    (tiedProtectedGrouping_of_remainingAfterSame source remaining)

end SKUpper.Route
