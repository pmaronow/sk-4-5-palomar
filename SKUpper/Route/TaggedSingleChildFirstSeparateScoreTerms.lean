module
public import SKUpper.Route.TaggedSingleChildCurrentProduct
public import SKUpper.Route.TaggedTiedFourFirstRankJet
public import QuantitativeFollowup.ScalarFutureContinuity

@[expose] public section
noncomputable section
open Set FourPapersCommon QuantitativeFollowup
open scoped Classical

namespace SKUpper.Route

def singleForkFirstPairRead (D : Trial) (p r : Level) (x : ℝ) : ℝ :=
  scalarFutureSquareExtended (Real.sqrt (scalarSpeed D)) (imageProfile D)
    (varianceMap D p) (varianceMap D r) x

def singleForkFirstPairSlope (D : Trial) (p r : Level) (x : ℝ) : ℝ :=
  scalarFutureSquareDerivativeExtended (Real.sqrt (scalarSpeed D)) (imageProfile D)
    (varianceMap D p) (varianceMap D r) x

def singleFirstSeparateReadout {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (b c : AddressChoice A.val.base.vertices) (x : ℝ) : ℝ :=
  let T := A.val.base.skeleton
  let t := singleTaggedVertex A
  let a := varianceMap D p
  let μ := scalarColumnGradient D a x
  let v := deriv (scalarColumnGradient D a) x
  let cut (r : AddressChoice A.val.base.vertices) : ℝ := if choiceAddress D T r = (t,p) then 1 else 0
  let value (i : Fin 2) (r : AddressChoice A.val.base.vertices) :=
    if (choiceAddress D T r).1 = T.terminal i then singleForkFirstPairRead D p (choiceAddress D T r).2 x else 0
  let slope (i : Fin 2) (r : AddressChoice A.val.base.vertices) :=
    if (choiceAddress D T r).1 = T.terminal i then singleForkFirstPairSlope D p (choiceAddress D T r).2 x else 0
  2 * (slope 0 b * slope 1 c + slope 1 b * slope 0 c) +
  cut b * (4 * v * μ * (slope 0 c + slope 1 c) + 2 * v^2 * (value 0 c + value 1 c)) +
  cut c * (4 * v * μ * (slope 0 b + slope 1 b) + 2 * v^2 * (value 0 b + value 1 b)) +
  12 * v^2 * μ^2 * cut b * cut c

def SingleFirstSeparateScoreV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : singleForkAppendsChoice D p,
        ∀ b c : AddressChoice A.val.base.vertices,
          let T := A.val.base.skeleton
          legalChoice D T b → legalChoice D T c →
          (choiceAddress D T b).2 < (1 : Level) → (choiceAddress D T c).2 < (1 : Level) →
          taggedSingleFirstRead A (.separate b c) =
            scalarColumnTransition D 0 (varianceMap D p) (singleFirstSeparateReadout A b c) 0

end SKUpper.Route
