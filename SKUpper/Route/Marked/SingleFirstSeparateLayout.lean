module
public import SKUpper.Route.TaggedSingleChildFirstSeparateScoreTerms
import all SKUpper.Route.TaggedSingleChildSame
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativeFollowup
open scoped Classical

namespace SKUpper.Route
set_option backward.isDefEq.respectTransparency false

open TaggedLaterV3
open private singleTaggedVertex_level from SKUpper.Route.TaggedSingleChildSame

inductive SingleForkFirstLocation
  | outside | cut | left | right
deriving DecidableEq

def SingleForkFirstLocation.classify (C L R : Prop) : SingleForkFirstLocation :=
  if C then .cut else if L then .left else if R then .right else .outside

def singleForkFirstLocation {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (b : AddressChoice A.val.base.vertices) : SingleForkFirstLocation :=
  let a := choiceAddress D A.val.base.skeleton b
  SingleForkFirstLocation.classify (a = (singleTaggedVertex A,p))
    (a.1 = A.val.base.skeleton.terminal 0) (a.1 = A.val.base.skeleton.terminal 1)

theorem singleForkFirstLocation_spec {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (b : AddressChoice A.val.base.vertices) :
    let T := A.val.base.skeleton
    let a := choiceAddress D T b
    let s := singleForkFirstLocation A b
    (s = .cut ↔ a = (singleTaggedVertex A,p)) ∧
      (s = .left ↔ a.1 = T.terminal 0) ∧ (s = .right ↔ a.1 = T.terminal 1) := by
  intro T a s
  have tips : T.terminal 0 ≠ T.terminal 1 := (singleTaggedVertex_children A hp).1
  have hp1 : p < (1 : Level) := hp.2
  have diff (i : Fin 2) : singleTaggedVertex A ≠ T.terminal i := fun e =>
    hp1.ne ((singleTaggedVertex_level A).symm.trans ((congrArg T.level e).trans (T.ends i)))
  let C := a = (singleTaggedVertex A,p)
  let L := a.1 = T.terminal 0
  let R := a.1 = T.terminal 1
  change (SingleForkFirstLocation.classify C L R = .cut ↔ C) ∧
    (SingleForkFirstLocation.classify C L R = .left ↔ L) ∧
    (SingleForkFirstLocation.classify C L R = .right ↔ R)
  have hCL : C → ¬L := fun c l => diff 0 ((congrArg Prod.fst c).symm.trans l)
  have hCR : C → ¬R := fun c r => diff 1 ((congrArg Prod.fst c).symm.trans r)
  have hLR : L → ¬R := fun l r => tips (l.symm.trans r)
  by_cases c : C <;> by_cases l : L <;> by_cases r : R <;>
    simp_all [SingleForkFirstLocation.classify]

def SingleForkFirstLocation.pays (s t : SingleForkFirstLocation) : Prop :=
  (s = .cut ∨ s = .left ∨ s = .right) ∧
  (t = .cut ∨ t = .left ∨ t = .right) ∧
  ¬(s = .left ∧ t = .left) ∧ ¬(s = .right ∧ t = .right)

theorem singleForkFirstLocation_pays_iff {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (b c : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) (hc : legalChoice D A.val.base.skeleton c) :
    let U := A.val.first.separate b c
    (singleForkFirstLocation A b).pays (singleForkFirstLocation A c) ↔
      atOriginalTag U.after (U.first,U.second) p := by
  intro U
  obtain ⟨bC,bL,bR⟩ := singleForkFirstLocation_spec A hp b
  obtain ⟨cC,cL,cR⟩ := singleForkFirstLocation_spec A hp c
  refine Iff.trans ?_ (singleTaggedFirstSeparate_iff A hp b c hb hc).symm
  simp only [SingleForkFirstLocation.pays, SingleTaggedCutAddress,
    Fin.exists_fin_two, Fin.forall_fin_two, bC,bL,bR,cC,cL,cR]

def SingleForkFirstLocation.jets (s t : SingleForkFirstLocation)
    (mean first second : ℝ × ℝ) : List (ℝ × ℝ) :=
  match s,t with
  | .cut, .cut => [mean,mean,mean,mean]
  | .cut, .left | .cut, .right => [second,mean,mean]
  | .left, .cut | .right, .cut => [first,mean,mean]
  | .left, .right | .right, .left => [first,second]
  | _, _ => []

def singleFirstSeparateJets {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (b c : AddressChoice A.val.base.vertices) (x : ℝ) : List (ℝ × ℝ) :=
  let pair (d : AddressChoice A.val.base.vertices) :=
    let r := (choiceAddress D A.val.base.skeleton d).2
    (singleForkFirstPairRead D p r x, singleForkFirstPairSlope D p r x)
  (singleForkFirstLocation A b).jets (singleForkFirstLocation A c)
    (childJetAt (scalarColumnGradient D (varianceMap D p)) x) (pair b) (pair c)

theorem singleFirstSeparateReadout_eq_childPairCoefficient {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior)
    (b c : AddressChoice A.val.base.vertices) (x : ℝ) :
    singleFirstSeparateReadout A b c x = childPairCoefficient (singleFirstSeparateJets A b c x) := by
  obtain ⟨bC,bL,bR⟩ := singleForkFirstLocation_spec A hp b
  obtain ⟨cC,cL,cR⟩ := singleForkFirstLocation_spec A hp c
  simp only [singleFirstSeparateReadout, singleFirstSeparateJets, ← bC, ← bL, ← bR, ← cC, ← cL, ← cR]
  cases singleForkFirstLocation A b <;> cases singleForkFirstLocation A c <;>
    simp [SingleForkFirstLocation.jets,childJetAt,childPairCoefficient,childProductCoefficients] <;> ring

theorem singleFirstSeparateScore_of_not_pays {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior)
    (b c : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) (hc : legalChoice D A.val.base.skeleton c)
    (hn : ¬ (singleForkFirstLocation A b).pays (singleForkFirstLocation A c)) :
    taggedSingleFirstRead A (.separate b c) =
      scalarColumnTransition D 0 (varianceMap D p) (singleFirstSeparateReadout A b c) 0 := by
  have gate := (singleForkFirstLocation_pays_iff A hp b c hb hc).not.mp hn
  have empty : ∀ x, singleFirstSeparateJets A b c x = [] := by
    intro x
    unfold singleFirstSeparateJets
    cases s : singleForkFirstLocation A b <;> cases t : singleForkFirstLocation A c <;>
      simp_all [SingleForkFirstLocation.pays,SingleForkFirstLocation.jets]
  have zero : singleFirstSeparateReadout A b c = fun _ => 0 := by
    funext x
    rw [singleFirstSeparateReadout_eq_childPairCoefficient A hp b c x, empty]
    rfl
  simp [taggedSingleFirstRead,WithinMove.apply, gate, zero, scalarColumnTransition,scalarTransitionExpectation]

theorem singleFirstSeparateScore_of_payingCurrent
    (paid : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
      SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
        ∀ (A : singleForkAppendsChoice D p) (b c : AddressChoice A.val.base.vertices),
          legalChoice D A.val.base.skeleton b → legalChoice D A.val.base.skeleton c →
          (choiceAddress D A.val.base.skeleton b).2 < (1 : Level) →
          (choiceAddress D A.val.base.skeleton c).2 < (1 : Level) →
          (singleForkFirstLocation A b).pays (singleForkFirstLocation A c) →
          TaggedEarlierV3.restrictedSecondMoment A.val 0 1 p (.separate b c) =
            scalarColumnTransition D 0 (varianceMap D p)
              (fun x => childPairCoefficient (singleFirstSeparateJets A b c x)) 0) :
    SingleFirstSeparateScoreV1Statement := by
  intro D K tag htag dom p hp A b c T hb hc bt ct
  by_cases h : (singleForkFirstLocation A b).pays (singleForkFirstLocation A c)
  · have gate := (singleForkFirstLocation_pays_iff A hp.2 b c hb hc).mp h
    have read := funext (singleFirstSeparateReadout_eq_childPairCoefficient A hp.2 b c)
    simp only [taggedSingleFirstRead,WithinMove.apply,ite_eq_left gate,read]
    exact paid D K tag htag dom p hp A b c hb hc bt ct h
  · exact singleFirstSeparateScore_of_not_pays A hp.2 b c hb hc h

end SKUpper.Route
