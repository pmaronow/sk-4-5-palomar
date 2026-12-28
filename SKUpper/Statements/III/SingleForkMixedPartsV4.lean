module
public import SKUpper.Statements.III.SingleForkRealizedQuadraticV4

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper

def singleForkRankedIntegrableV4 {D : Trial} (A : ConnectedAppends D 2)
    (f : (u : A.FirstChoice) → A.SecondChoice u → ℝ) : Prop :=
  (SingleForkWithinAE (D := D) A.base fun u =>
    RankedSourceIntegrable D (u.apply A.first).after.skeleton (singleForkWithinTests (f u))) ∧
  RankedSourceIntegrable D A.base.skeleton (singleForkWithinTests fun u =>
    withinMoveIntegral (D := D) (u.apply A.first).after (f u))

inductive SingleForkMixedPartV4 where
  | bothPrefixes | oneThermal | bothThermal
  deriving DecidableEq

def singleForkPartProductV4 (D : Trial) {H : HistoryTree 2} (X : ConnectedSummand H)
    (a b : OverlapPart) (y : ObservedTreeSample D.N X.arity 3) : ℝ :=
  let G := X.history.original
  physicalPairPart D G X.first y.1 y.2.1 (y.2.2 1) a *
    physicalPairPart D G X.second y.1 y.2.1 (y.2.2 2) b

def singleForkPartMomentV4 (D : Trial) {H : HistoryTree 2} (X : ConnectedSummand H)
    (part : SingleForkMixedPartV4) : ℝ :=
  ∫ y, (match part with
    | .bothPrefixes => singleForkPartProductV4 D X .prefix .prefix y
    | .oneThermal => singleForkPartProductV4 D X .prefix .thermal y +
        singleForkPartProductV4 D X .thermal .prefix y
    | .bothThermal => singleForkPartProductV4 D X .thermal .thermal y)
    ∂physicalSummandLaw D X 0 1

def singleForkMixedPartTestV4 {D : Trial} (A : ConnectedAppends D 2) (q : Level)
    (part : SingleForkMixedPartV4) (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let X := A.summand u v
  if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X then 0 else
    scalarSourceCumulant D X 0 1 * singleForkPartMomentV4 D X part

def SingleForkRealizedSourceV4.mixedPart {D : Trial} (S : SingleForkRealizedSourceV4 D)
    (part : SingleForkMixedPartV4) (q : Level) : ℝ :=
  let A := S.appends q
  sourcePrefactor D false * A.integral (singleForkMixedPartTestV4 A q part)

def singleForkFreshRankedTestV4 {D : Trial} (A : ConnectedAppends D 2)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let X := A.summand u v
  if singleForkDrawnV4 X then singleForkRawTestV4 (D := D) X else 0

def singleForkOriginalRankedTestV4 {D : Trial} (A : ConnectedAppends D 2) (q : Level)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let X := A.summand u v
  if singleForkTaggedV4 q X then singleForkRawTestV4 (D := D) X else 0

def SingleForkMixedRankedSectionsV4Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary → SectionFive D K tag →
    ∀ (S : SingleForkRealizedSourceV4 D) (q : Level), q ∈ physicalInterior →
      let A := S.appends q
      singleForkRankedIntegrableV4 A (singleForkFreshRankedTestV4 A) ∧
      singleForkRankedIntegrableV4 A (singleForkOriginalRankedTestV4 A q) ∧
      ∀ part : SingleForkMixedPartV4, singleForkRankedIntegrableV4 A (singleForkMixedPartTestV4 A q part)

def SingleForkMixedPartBandPriceV4 (part : SingleForkMixedPartV4) : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (S : SingleForkRealizedSourceV4 D) (j : ℕ) (J : Set Level),
        MeasurableSet J → J ⊆ cdfBand D j ∩ physicalInterior →
        let η := (freeMeasure D).restrict J
        Integrable (S.mixedPart part) η ∧
        ∀ a : Level → ℝ, Measurable a → (∀ q, |a q| ≤ 1) →
          (∫ q, a q * S.mixedPart part q ∂η) ≤ C * logSize D.N ^ k / clockMass D.N D.β D.ρ

def SingleForkMixedPrefixesV4Statement : Prop := SingleForkMixedPartBandPriceV4 .bothPrefixes

def SingleForkMixedOneThermalV4Statement : Prop := SingleForkMixedPartBandPriceV4 .oneThermal

def SingleForkMixedTwoThermalsV4Statement : Prop := SingleForkMixedPartBandPriceV4 .bothThermal

def SingleForkMixedPriceV4Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (S : SingleForkRealizedSourceV4 D) (j : ℕ) (J : Set Level),
        MeasurableSet J → J ⊆ cdfBand D j ∩ physicalInterior →
        let η := (freeMeasure D).restrict J
        Integrable S.mixed η ∧
        (∫ q, |S.mixed q| ∂η) ≤ C * logSize D.N ^ k / clockMass D.N D.β D.ρ

end SKUpper
