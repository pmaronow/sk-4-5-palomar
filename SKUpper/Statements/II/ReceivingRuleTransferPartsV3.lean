module
public import SKUpper.Statements.II.ReceivingRuleTransferPartsV2
public import SKUpper.Marked.MovingBindingV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace SKUpper
open Marked

def ReceivingRuleNativeForwardTransferV3Statement : Prop :=
  ∀ (D : Trial) (I J Ω Γ B E : Type) [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace Ω] [mΓ : MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    {k m n c u l : ℕ} {row : CascadeRow m}
    (P : RawNativeSourcePiece D I B k m c u l row)
    (A : TwoAppendChart D J k) [IsFiniteMeasure A.base]
    (record : J × ℝ → CreationLabels I c) (R : RetainedData (J × ℝ) Ω Γ B)
    (X : ChartObservation A R.actual row u l) (Z : RawChartObservation P A R.actual record)
    (modelRow : CascadeRow n) (H : RepresentativeHistory R.model modelRow E)
    (F : ReceivingExperiment J ℝ Ω Γ B E) (data : J × ℝ → H.Sample → B)
    (pay : J → H.Sample → ℝ) (test : ℝ → H.Sample → ℝ)
    (C : ChronologyChoice J) (payBand rankBand K : ℕ) (π : Measure (Level × Level))
    (basePrice price variation ε T : ℝ) (tied : Bool) (v a : J × ℝ → B → ℝ),
    BoundForwardChartReceivesV3 P A record R X Z modelRow H F data pay test C
      payBand rankBand K π basePrice price variation ε T tied v a →
    ∀ (L : Filtration Level mΓ), (∀ q, L q = R.modelPrefix q) →
    ∀ (B₀ b Ay : ℝ) (W : ℝ → Level → Γ → ℝ),
    JointProjectionVersion (freeRanks D.s) (R.model : Measure Γ) L F.test B₀ W →
    (∀ i, ∀ᵐ x ∂(R.model : Measure Γ), |F.pay i x| ≤ b) →
    (∀ iw ∈ A.orderPiece, ∀ᵐ x ∂(R.actual : Measure Ω), |F.terminal iw x| ≤ Ay) →
    R.pay.map record = P.paying.law ∧
      Function.uncurry A.coefficient =ᵐ[R.pay] P.paying.coefficient ∘ record ∧
      (∀ iw ∈ A.orderPiece,
        actualSeparator R iw = augmentedPast (R.actual : Measure Ω) (Z.rawPrefix iw)
          (Z.entryLevel (record iw)) ∧
        R.observe iw = P.observe (record iw) ∘ Z.sample iw ∧
        (R.actual : Measure Ω).map (fun x => (R.observe iw x, a iw (R.observe iw x), F.terminal iw x)) =
          P.paying.testLaw (record iw)) ∧
      (∀ q, R.modelPrefix q = augmentedPast (R.model : Measure Γ) H.rawPrefix q) ∧
      PrefixChronologyContract R.model R.modelPrefix C ε
        (fun d h => forwardRankTerminal D rankBand d h F.test) ∧
      WholeSlotTransferOn R C.exteriorDeparture F.terminal F.pay W a
        (P.paying.coefficient ∘ record)

def ReceivingRuleNativeReverseTransferV3Statement : Prop :=
  ∀ (D : Trial) (I J Ω Γ B E : Type) [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace Ω] [mΓ : MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    {k m n c u l : ℕ} {row : CascadeRow m}
    (P : RawNativeSourcePiece D I B k m c u l row)
    (A : TwoAppendChart D J k) [IsFiniteMeasure A.base]
    (record : J × ℝ → CreationLabels I c) (R : RetainedData (ℝ × J) Ω Γ B)
    (X : ChartObservation A R.actual row u l) (Z : RawChartObservation P A R.actual record)
    (modelRow : CascadeRow n) (H : RepresentativeHistory R.model modelRow E)
    (F : ReceivingExperiment ℝ J Ω Γ B E) (data : ℝ × J → H.Sample → B)
    (pay : ℝ → H.Sample → ℝ) (test : J → H.Sample → ℝ)
    (C : ChronologyChoice J) (payBand rankBand K : ℕ) (π : Measure (Level × Level))
    (basePrice price variation ε T : ℝ) (tied : Bool) (v a : ℝ × J → B → ℝ),
    BoundReverseChartReceivesV3 P A record R X Z modelRow H F data pay test C
      payBand rankBand K π basePrice price variation ε T tied v a →
    ∀ (L : Filtration Level mΓ), (∀ q, L q = R.modelPrefix q) →
    ∀ (B₀ b Ay : ℝ) (W : J → Level → Γ → ℝ),
    JointProjectionVersion A.base (R.model : Measure Γ) L F.test B₀ W →
    (∀ w, ∀ᵐ x ∂(R.model : Measure Γ), |F.pay w x| ≤ b) →
    (∀ wi ∈ Prod.swap ⁻¹' A.orderPiece, ∀ᵐ x ∂(R.actual : Measure Ω), |F.terminal wi x| ≤ Ay) →
    R.pay.map (record ∘ Prod.swap) = P.paying.law ∧
      Function.uncurry A.coefficient ∘ Prod.swap =ᵐ[R.pay] P.paying.coefficient ∘ record ∘ Prod.swap ∧
      (∀ iw ∈ A.orderPiece, let wi := iw.swap
        actualSeparator R wi = augmentedPast (R.actual : Measure Ω) (Z.rawPrefix iw)
          (Z.entryLevel (record iw)) ∧
        R.observe wi = P.observe (record iw) ∘ Z.sample iw ∧
        (R.actual : Measure Ω).map (fun x => (R.observe wi x, F.terminal wi x, a wi (R.observe wi x))) =
          P.paying.testLaw (record iw)) ∧
      (∀ q, R.modelPrefix q = augmentedPast (R.model : Measure Γ) H.rawPrefix q) ∧
      PrefixChronologyContract R.model R.modelPrefix C ε
        (fun d h => reverseRankTerminal A d h F.test) ∧
      WholeSlotTransferOn R C.rankDeparture F.terminal F.pay W a
        (P.paying.coefficient ∘ record ∘ Prod.swap)

end SKUpper
