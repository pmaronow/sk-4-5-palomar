module
public import SKUpper.Statements.III.TaggedCumulantSumsParts
public import SKUpper.Native.Scalar

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper

def restrictedScalarJointMoment {k : ℕ} (D : Trial) (A : ConnectedAppends D k)
    (a b : Fin k) (r s : Level) : ℝ :=
  A.integral (fun i j =>
    let X := A.summand i j
    if atOriginalTag X.history X.first r ∧ atOriginalTag X.history X.second s then
      scalarPairMoment D X a b {0, 1, 2} else 0)

def taggedScalarCurvatureIntegral (D : Trial) (p : Level) : ℝ :=
  4 * ∫ ω,
    FRSB.D (Real.sqrt (scalarSpeed D)) (imageProfile D) (varianceMap D p) ω ^ 2 -
      2 * cdf D p * FRSB.C (Real.sqrt (scalarSpeed D)) (imageProfile D) (varianceMap D p) ω ^ 3
    ∂Paper.canonicalBrownianMeasure

def TaggedDisconnectedCancellationV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      (∀ A : singleForkAppendsChoice D p,
        restrictedCumulantSum D A.val 0 1 p p = restrictedScalarJointMoment D A.val 0 1 p p) ∧
      ∀ q ∈ freeSupport D ∩ physicalInterior, q ≤ p →
        ∀ (A : protectedAppendsChoice D p q) (r s : Level), r ∈ ({p,q} : Set Level) →
          s ∈ ({p,q} : Set Level) →
          restrictedCumulantSum D A.val 0 1 r s = restrictedScalarJointMoment D A.val 0 1 r s

def TaggedJointLaterMomentV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      (∀ A : singleForkAppendsChoice D p,
        restrictedScalarJointMoment D A.val 0 1 p p = taggedScalarCurvatureIntegral D p) ∧
      ∀ q ∈ freeSupport D ∩ physicalInterior, q ≤ p →
        ∀ A : protectedAppendsChoice D p q,
          restrictedScalarJointMoment D A.val 0 1 p p = taggedScalarCurvatureIntegral D p

def TaggedJointOtherMomentV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p q : Level, p ∈ freeSupport D ∩ physicalInterior →
      q ∈ freeSupport D ∩ physicalInterior → q ≤ p →
      ∀ (A : protectedAppendsChoice D p q) (r s : Level), r ∈ ({p,q} : Set Level) →
        s ∈ ({p,q} : Set Level) → ¬(r = p ∧ s = p) →
          restrictedScalarJointMoment D A.val 0 1 r s = 0

end SKUpper
