module
public import SKUpper.Statements.III.SingleForkPrimitiveV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

structure SingleForkOrderedProjection where
  lo : Level
  hi : Level
  ordered : lo ≤ hi
  projection : SingleForkProjectionTerm
  scalarWeight : Level → ℝ
  scalarOutside : ∀ q ∉ (if lo = hi then {lo} else Ioo lo hi), scalarWeight q = 0
  scalarAmplitude : ℝ
  scalarVariation : ℝ
  amplitude_nonneg : 0 ≤ scalarAmplitude
  variation_nonneg : 0 ≤ scalarVariation
  amplitude_bound : ∀ q ∈ physicalInterior, |scalarWeight q| ≤ scalarAmplitude
  variation_bound : eVariationOn scalarWeight physicalInterior ≤ ENNReal.ofReal scalarVariation

def SingleForkOrderedProjection.value (P : SingleForkOrderedProjection) (q : Level) : ℝ :=
  P.scalarWeight q * P.projection.value q

def SingleForkOrderedProjection.budget (P : SingleForkOrderedProjection) : ℝ :=
  (P.scalarAmplitude + P.scalarVariation) * P.projection.budget

structure SingleForkTupleProjectionIntegral where
  Tuple : Type
  measurableTuple : MeasurableSpace Tuple
  creationLaw : @Measure Tuple measurableTuple
  finiteLaw : IsFiniteMeasure creationLaw
  pieceCount : Tuple → ℕ
  piece : (t : Tuple) → Fin (pieceCount t) → SingleForkOrderedProjection

def SingleForkTupleProjectionIntegral.value (A : SingleForkTupleProjectionIntegral)
    (q : Level) (t : A.Tuple) : ℝ :=
  ∑ i, (A.piece t i).value q

def SingleForkTupleProjectionIntegral.budget (A : SingleForkTupleProjectionIntegral)
    (t : A.Tuple) : ℝ :=
  ∑ i, (A.piece t i).budget

def SingleForkBothFreshTupleProjectionV3 (reuse : Bool) : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∃ A : SingleForkTupleProjectionIntegral,
        Integrable A.budget A.creationLaw ∧
        (∀ q ∈ physicalInterior, Integrable (A.value q) A.creationLaw ∧
          singleForkBothFreshComponent D reuse q = ∫ t, A.value q t ∂A.creationLaw) ∧
        (∫ t, A.budget t ∂A.creationLaw) ≤ C * logSize D.N ^ k * paddedDefect D

def SingleForkBothFreshDistinctTupleProjectionV3Statement : Prop :=
  SingleForkBothFreshTupleProjectionV3 false

def SingleForkBothFreshReusedTupleProjectionV3Statement : Prop :=
  SingleForkBothFreshTupleProjectionV3 true

end SKUpper
