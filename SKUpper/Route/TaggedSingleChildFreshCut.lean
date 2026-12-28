module
public import SKUpper.Route.TaggedSingleChildSameOld
public import SKUpper.Route.TaggedSingleChildSameSeparate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

def singleSameSecondPayoff {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    A.val.SecondChoice u → ℝ :=
  fun v =>
    let X := A.val.summand (.same (.inl (singleTaggedVertex A))) v
    if atOriginalTag X.history X.second p then scalarPairMoment D X 0 1 {0,1,2} else 0

def singleSameSecondBothCutIntegral {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) : ℝ :=
  let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
  let U := u.apply A.val.first
  let ν := addressRankMeasure D U.after.skeleton
  let t := U.keep.vertex (singleTaggedVertex A)
  ∫ b, if b = .inl t then
    (∫ c, if c = .inl t then singleSameSecondPayoff A (.separate b c) else 0 ∂ν) else 0 ∂ν

def SingleTaggedSameSecondBothCutV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : singleForkAppendsChoice D p,
        let a := varianceMap D p
        singleSameSecondBothCutIntegral A =
          9 * cdf D p ^ 2 * scalarColumnTransition D 0 a (fun x => scalarColumnGradient D a x ^ 6) 0

def SingleTaggedSameFreshOffBothCutV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : singleForkAppendsChoice D p,
        let a := varianceMap D p
        let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
        let U := u.apply A.val.first
        let ν := addressRankMeasure D U.after.skeleton
        let R := singleSameSecondPayoff A
        (-2 : ℝ) * (∑ i, ∫ b, R (.oldFresh i b) ∂ν) +
          (∫ b, ∫ c, R (.separate b c) ∂ν ∂ν) - singleSameSecondBothCutIntegral A =
          scalarColumnTransition D 0 a (fun x => 12 * deriv (scalarColumnGradient D a) x ^ 2 *
            scalarColumnGradient D a x ^ 2) 0 -
          12 * cdf D p ^ 2 * scalarColumnTransition D 0 a (fun x => scalarColumnGradient D a x ^ 6) 0 -
          12 * scalarColumnTransition D 0 a (fun x => scalarColumnGradient D a x ^ 2) 0

theorem singleTaggedSameFreshUpdated_of_cutRows
    (both : SingleTaggedSameSecondBothCutV1Statement)
    (other : SingleTaggedSameFreshOffBothCutV1Statement) : SingleTaggedSameFreshUpdatedV1Statement := by
  intro D K tag htag dom p hp A
  have hBoth := both D K tag htag dom p hp A
  have hOther := other D K tag htag dom p hp A
  dsimp only [singleSameSecondPayoff] at hBoth hOther ⊢
  linarith only [hBoth,hOther]

end SKUpper.Route
