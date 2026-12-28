module
public import SKUpper.Marked.Designated

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SKUpper

def ReceiveProjectionEstimatesJointSelectorPriceStatement : Prop :=
  ∀ (D : Trial) (I : Type) [MeasurableSpace I] (k : ℕ) (A : TwoAppendChart D I k)
    [IsFiniteMeasure A.base] (π : Measure (Level × Level)) (basePrice variation : ℝ)
    (payBand rankBand : ℕ) (tied : Bool) (order : ReceivingOrder) (C : ChronologyChoice I),
    0 ≤ basePrice → RankVariationBound A.coefficient variation →
    Measurable (Function.uncurry A.coefficient) → Measurable (freeQuantile D) →
    MeasurableSet (cdfBand D rankBand) →
    (order = .forward → Measurable C.exteriorDeparture) →
    (order = .reverse → Measurable C.rankDeparture) →
    (∀ depth h, h ∈ rankCells depth → Measurable (C.approx depth h)) →
    let occurrence := if tied then diagonalMap ∘ A.original else A.original
    let μ := A.base.map A.original
    let μevent := A.base.map occurrence
    let ν := (freeMeasure D).restrict (cdfBand D payBand)
    μ ≤ ENNReal.ofReal basePrice • π →
    μevent.map Prod.fst ≤ ENNReal.ofReal basePrice • ν →
    μevent.map Prod.snd ≤ ENNReal.ofReal basePrice • ν →
    Marked.EvaluatedSelectorsV2 D payBand rankBand A.base A.original π basePrice
      (4 * basePrice * variation) variation A.coefficient order C tied

end SKUpper
