module
public import SKUpper.Statements.III.SingleForkStationarityParts
public import SKUpper.Definitions.Local.III.TaggedSums
public import SKUpper.Definitions.Local.III.ActiveRow

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper

def singleForkNearQuadratic (D : Trial) (q : Level) : ℝ :=
  quadraticCorner D .oneOriginal q q - oneOriginalBothFreshQuadratic D q

def singleForkPrefixVariance (D : Trial) (q : Level) : ℝ :=
  ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D

def singleForkPhysicalPrefixProduct (D : Trial) {H : HistoryTree 2}
    (X : ConnectedSummand H) : ℝ :=
  let G := X.history.original
  ∫ y, physicalPairPart D G X.first y.1 y.2.1 (y.2.2 1) .prefix *
    physicalPairPart D G X.second y.1 y.2.1 (y.2.2 2) .prefix
    ∂physicalSummandLaw D X 0 1

def singleForkTaggedPrefixWith (D : Trial) (q : Level) (A : ConnectedAppends D 2) : ℝ :=
  sourcePrefactor D false * A.integral (fun u v =>
    let X := A.summand u v
    if atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q then
      scalarSourceCumulant D X 0 1 * singleForkPhysicalPrefixProduct D X else 0)

def singleForkTaggedPrefixQuadratic (D : Trial) (q : Level) : ℝ :=
  if h : Nonempty (singleForkAppendsChoice D q) then
    singleForkTaggedPrefixWith D q (Classical.choice h).val
  else 0

def singleForkNearPhysicalRemainder (D : Trial) (q : Level) : ℝ :=
  singleForkNearQuadratic D q - singleForkTaggedPrefixQuadratic D q

def SingleForkTwiceTaggedPhysicalFactorStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary → SectionFive D K tag →
    (∀ q : Level, prescribedOriginal D q → ∀ h : Nonempty (singleForkAppendsChoice D q),
      let A := (Classical.choice h).val
      singleForkTaggedPrefixWith D q A =
        (sourcePrefactor D false * restrictedCumulantSum D A 0 1 q q) * singleForkPrefixVariance D q) ∧
    AEStronglyMeasurable (singleForkTaggedPrefixQuadratic D) ((freeMeasure D).restrict physicalInterior)

def SingleForkMixedThermalQuadraticPriceStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (j : ℕ) (J : Set Level), MeasurableSet J → J ⊆ cdfBand D j ∩ physicalInterior →
        Integrable (singleForkNearPhysicalRemainder D) ((freeMeasure D).restrict J) ∧
        (∫ q in J, |singleForkNearPhysicalRemainder D q| ∂freeMeasure D) ≤
          C * logSize D.N ^ k * (clockMass D.N D.β D.ρ * bandValue D.s j)⁻¹

def SingleForkMaskedQuadraticPriceStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (j : ℕ) (b : ℝ) (J : Set Level), 0 ≤ b → MeasurableSet J →
        J ⊆ cdfBand D j ∩ physicalInterior →
        (∀ᵐ q ∂(freeMeasure D).restrict J, |rightCurvature D (varianceMap D q)| ≤ b) →
        Integrable (singleForkNearQuadratic D) ((freeMeasure D).restrict J) ∧
        (∫ q in J, |singleForkNearQuadratic D q| ∂freeMeasure D) ≤ C * logSize D.N ^ k *
          ((clockMass D.N D.β D.ρ * bandValue D.s j)⁻¹ +
            b * integratedVariance D ((freeMeasure D).restrict J))

end SKUpper
