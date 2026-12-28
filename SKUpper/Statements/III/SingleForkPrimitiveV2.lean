module
public import SKUpper.Statements.III.SingleForkStationarityParts
public import SKUpper.Statements.III.MovingForkVariation

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper

def singleForkBothFreshPart {D : Trial} (A : ConnectedAppends D 2) (reuse : Bool)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let X := A.summand u v
  let a := X.history.testedOrigin X.first
  let b := X.history.testedOrigin X.second
  if (isDrawn a && isDrawn b) = true ∧ repeatedCreation a b = reuse then
    scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1)
  else 0

def singleForkBothFreshComponent (D : Trial) (reuse : Bool) (q : Level) : ℝ :=
  if h : Nonempty (singleForkAppendsChoice D q) then
    let A := (Classical.choice h).val
    sourcePrefactor D false * A.integral (singleForkBothFreshPart A reuse)
  else 0

def singleForkWithinTests {v k : ℕ} (f : WithinMove v k → ℝ) : RankedSourceTests v k :=
  { oldPair := fun i j => if h : i ≠ j then f (.oldPair i j h) else 0
    oldFresh := fun i b => f (.oldFresh i b)
    separate := fun b c => f (.separate b c)
    same := fun b => f (.same b)
    branch := fun b w => f (.branch b w)
    independent := fun _ => 0 }

def SingleForkWithinAE {D : Trial} {k : ℕ} (H : HistoryTree k)
    (P : WithinMove H.vertices k → Prop) : Prop :=
  let ω := addressRankMeasure D H.skeleton
  (∀ i j h, P (.oldPair i j h)) ∧
  (∀ i, ∀ᵐ a ∂ω, P (.oldFresh i a)) ∧
  (∀ᵐ z ∂(ω.prod ω), P (.separate z.1 z.2)) ∧
  (∀ᵐ a ∂ω, P (.same a)) ∧
  (∀ᵐ z ∂(ω.prod (freeRanks D.s)),
    (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 → P (.branch z.1 z.2))

def SingleForkBothFreshSectionsStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary → SectionFive D K tag →
    ∀ q ∈ physicalInterior, ∀ h : Nonempty (singleForkAppendsChoice D q),
      let A := (Classical.choice h).val
      ∀ reuse : Bool,
        (SingleForkWithinAE (D := D) A.base fun u =>
          RankedSourceIntegrable D (u.apply A.first).after.skeleton
            (singleForkWithinTests (singleForkBothFreshPart A reuse u))) ∧
        RankedSourceIntegrable D A.base.skeleton
          (singleForkWithinTests fun u => withinMoveIntegral (D := D) (u.apply A.first).after
            (singleForkBothFreshPart A reuse u))

structure SingleForkProjectionTerm where
  Ω : Type
  measurableSpace : MeasurableSpace Ω
  law : @Measure Ω measurableSpace
  finite : IsFiniteMeasure law
  filtration : ℝ → MeasurableSpace Ω
  monotone : Monotone filtration
  subfield : ∀ t, filtration t ≤ measurableSpace
  left : Lp ℝ 2 law
  right : Lp ℝ 2 law

def SingleForkProjectionTerm.value (R : SingleForkProjectionTerm) (t : ℝ) : ℝ :=
  inner ℝ
    (condExpL2 ℝ ℝ (R.subfield t) R.left : Lp ℝ 2 R.law)
    (condExpL2 ℝ ℝ (R.subfield t) R.right : Lp ℝ 2 R.law)

def SingleForkProjectionTerm.budget (R : SingleForkProjectionTerm) : ℝ :=
  ‖R.left‖ * ‖R.right‖

def SingleForkBothFreshProjection (reuse : Bool) : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∃ (n : ℕ) (rows : Fin n → SingleForkProjectionTerm),
        (∀ q ∈ physicalInterior, singleForkBothFreshComponent D reuse q =
          ∑ i, (rows i).value (q : ℝ)) ∧
        (∑ i, (rows i).budget) ≤ C * logSize D.N ^ k * paddedDefect D

def SingleForkBothFreshDistinctProjectionStatement : Prop := SingleForkBothFreshProjection false

def SingleForkBothFreshReusedProjectionStatement : Prop := SingleForkBothFreshProjection true

end SKUpper
