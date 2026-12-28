module
public import SKUpper.Statements.III.SingleForkPrimitiveV3
public import SKUpper.Statements.III.SingleForkRealizedQuadraticV4

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper
open QuantitativePaper

def singleForkReplicaDefectV4 (D : Trial) (q : Level) : ℝ :=
  vectorConditionalReplicaDefect (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

structure SingleForkRankChartV4 (reuse : Bool) where
  ranks : ℕ
  first : Fin ranks
  second : Fin ranks
  reusesFirst : first = second ↔ reuse = true
  mask : Set (Fin ranks → ℝ)
  pieceCount : (Fin ranks → ℝ) → ℕ
  piece : (t : Fin ranks → ℝ) → Fin (pieceCount t) → SingleForkOrderedProjection
  coefficientCap : ℝ
  coefficientCap_nonneg : 0 ≤ coefficientCap

def SingleForkRankChartV4.law {reuse : Bool} (R : SingleForkRankChartV4 reuse) (D : Trial) :
    Measure (Fin R.ranks → ℝ) :=
  (Measure.pi (fun _ : Fin R.ranks => freeRanks D.s)).restrict R.mask

def SingleForkRankChartV4.normPrice {reuse : Bool} (R : SingleForkRankChartV4 reuse) (D : Trial)
    (t : Fin R.ranks → ℝ) : ℝ :=
  Real.sqrt (singleForkReplicaDefectV4 D (freeQuantile D (t R.first))) *
    Real.sqrt (singleForkReplicaDefectV4 D (freeQuantile D (t R.second)))

def SingleForkRankChartV4.value {reuse : Bool} (R : SingleForkRankChartV4 reuse) (q : Level)
    (t : Fin R.ranks → ℝ) : ℝ := ∑ i, (R.piece t i).value q

def SingleForkRankChartV4.budget {reuse : Bool} (R : SingleForkRankChartV4 reuse)
    (t : Fin R.ranks → ℝ) : ℝ := ∑ i, (R.piece t i).budget

def SingleForkRankChartV4.control {reuse : Bool} (R : SingleForkRankChartV4 reuse) (D : Trial) : Prop :=
  AEStronglyMeasurable R.budget (R.law D) ∧
  (∀ q ∈ physicalInterior, AEStronglyMeasurable (R.value q) (R.law D)) ∧
  (∀ᵐ t ∂(R.law D), ∀ i, (R.piece t i).projection.budget ≤ R.normPrice D t) ∧
  ∀ᵐ t ∂(R.law D), (∑ i, ((R.piece t i).scalarAmplitude + (R.piece t i).scalarVariation)) ≤
    R.coefficientCap

def SingleForkFixedRankChartsV4 (reuse : Bool) : Prop :=
  ∀ β : ℝ, 1 < β → ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (S : SingleForkRealizedSourceV4 D),
        ∃ (n : ℕ) (R : Fin n → SingleForkRankChartV4 reuse),
          (∀ i, (R i).control D) ∧ ((∑ i, (R i).coefficientCap) ≤ B) ∧
          ∀ q ∈ physicalInterior,
            S.freshComponent reuse q = ∑ i, ∫ t, (R i).value q t ∂((R i).law D)

def SingleForkDistinctFixedRankChartsV4Statement : Prop := SingleForkFixedRankChartsV4 false

def SingleForkReusedFixedRankChartsV4Statement : Prop := SingleForkFixedRankChartsV4 true

def SingleForkBothFreshAlignmentV4Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary → SectionFive D K tag →
    ∃ S : SingleForkRealizedSourceV4 D,
      EqOn (oneOriginalBothFreshQuadratic D) S.bothFresh physicalInterior

end SKUpper
