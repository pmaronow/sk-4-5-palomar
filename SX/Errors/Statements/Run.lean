module
public import SX.Errors.Statements.Checks
public import KSpineOutsideSupport

@[expose] public section
open MeasureTheory Set SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.CompactTree Scalar

def errWeights (D : Trial) := CompactWeights.ofFree D.s (freeMeasure D)

def errWeight (D : Trial) (p : Level) (h : ℕ) : ℝ :=
  if h = 2 then errGain D p else 1

structure ErrWeightData (D : Trial) (p : Level) : Prop where
  bound : (errWeights D).Bounded 1 1
  left : (errWeights D).left p = cdf D p
  right : (errWeights D).right p = cdf D p
  mass : IsFiniteMeasure (errWeights D).free
  gain : errGain D p ∈ Icc (0:ℝ) 2
  nonneg : ∀ h, 0 ≤ errWeight D p h

def ErrWeightsStatement : Prop :=
  ∀ (D : Trial), WeakClock D → VarianceClockMassTransport D →
    (∀ q, freeMeasure D {q} = 0) ∧ ∀ p, ErrWeightData D p

structure ErrProtected {X : Type} (p : Level) (u v : X) (P : CompactForest X) : Prop where
  ordered : orderedForest p P
  later : forestAfter p P
  arity : 2 ≤ P.length
  apart : separatedAtFork u v P

def errNext {X : Type} (p : Level) (u v x : X) (P U : CompactForest X) :=
  ErrProtected p u v U ∧ forestLabels U = x ::ₘ forestLabels P ∧ U.size ≤ P.size + 2

def ErrInsideSupportStatement : Prop :=
  ∀ (X : Type) (w : CompactWeights) (p : Level) (u v x : X), x ≠ u → x ≠ v →
    ∀ P : CompactForest X, ErrProtected p u v P →
    ∀ f g : CompactForest X → ℝ,
    (∀ U, errNext p u v x P U → U.length = P.length → f U = g U) →
    chooseChildren w x p P f = chooseChildren w x p P g

def ErrInsideStatement : Prop :=
  ∀ (D : Trial) (p : Level), ErrWeightData D p →
    ∀ (X : Type) (u v x : X), x ≠ u → x ≠ v →
    ∀ P : CompactForest X, ErrProtected p u v P → P.size ≤ 10 →
    ∀ C : ℝ, 0 ≤ C → ∀ f : CompactForest X → ℝ,
    (∀ U, errNext p u v x P U → |f U| ≤ C * errWeight D p U.length) →
    |chooseChildren (errWeights D) x p P f| ≤ 300 * (C * errWeight D p P.length)

def ErrBirthStatement : Prop :=
  ∀ (D : Trial) (p : Level), ErrWeightData D p →
    ∀ (X : Type) (u v x : X), x ≠ u → x ≠ v →
    ∀ P : CompactForest X, ErrProtected p u v P → P.size ≤ 10 →
    let U := CompactForest.cons (twig x) P
    errNext p u v x P U ∧
    |(errWeights D).left p - (P.length:ℝ)*(errWeights D).right p| *
      errWeight D p U.length ≤ 11 * errWeight D p P.length

def ErrRootStepStatement : Prop :=
  ∀ (D : Trial) (p : Level), ErrWeightData D p →
    ∀ (X : Type) (u v x : X), x ≠ u → x ≠ v →
    ∀ P : CompactForest X, ErrProtected p u v P → P.size ≤ 10 →
    ∀ C : ℝ, 0 ≤ C → ∀ f : CompactTree X → ℝ,
    (∀ U, errNext p u v x P U → |f (.fork p U)| ≤ C * errWeight D p U.length) →
    |choose (errWeights D) x p (.fork p P) f| ≤ 512*C * errWeight D p P.length

def ErrRootRunStatement : Prop :=
  ∀ (D : Trial) (p : Level), ErrWeightData D p →
    ∀ (X : Type) (u v : X) (xs : List X), (∀ x ∈ xs, x ≠ u ∧ x ≠ v) →
    ∀ P : CompactForest X, ErrProtected p u v P → P.size + 2*xs.length ≤ 10 →
    ∀ C : ℝ, 0 ≤ C → ∀ f : CompactTree X → ℝ,
    (∀ U, ErrProtected p u v U → U.size ≤ 10 →
      forestLabels U = (↑xs : Multiset X) + forestLabels P →
      |f (.fork p U)| ≤ C * errWeight D p U.length) →
    |run (errWeights D) p xs (.fork p P) f| ≤ 512^xs.length*C * errWeight D p P.length

end
end SKSharp
