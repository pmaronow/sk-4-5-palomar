module
public import SKUpper.Statements.II.ReceivingRuleV3
public import SKUpper.Marked.MovingBindingV3

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace SKUpper

def ReceiveProjectionEstimatesForwardFamilyReceiverV3Statement : Prop :=
  ∀ (D : Trial) (I J Ω Γ B E : Type) [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace Ω] [mΓ : MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    {k m n c u l : ℕ} {row : CascadeRow m}
    (P : Marked.RawNativeSourcePiece D I B k m c u l row)
    (A : TwoAppendChart D J k) [IsFiniteMeasure A.base]
    (record : J × ℝ → Marked.CreationLabels I c)
    (R : RetainedData (J × ℝ) Ω Γ B)
    (X : ChartObservation A R.actual row u l)
    (Z : Marked.RawChartObservation P A R.actual record)
    (modelRow : CascadeRow n) (H : RepresentativeHistory R.model modelRow E)
    (F : Marked.ReceivingExperiment J ℝ Ω Γ B E)
    (data : J × ℝ → H.Sample → B) (pay : J → H.Sample → ℝ) (test : ℝ → H.Sample → ℝ)
    (C : ChronologyChoice J) (payBand rankBand K : ℕ) (π : Measure (Level × Level))
    (basePrice price variation ε T : ℝ) (tied : Bool) (v a : J × ℝ → B → ℝ),
    Marked.BoundForwardChartReceivesV3 P A record R X Z modelRow H F data pay test C
      payBand rankBand K π basePrice price variation ε T tied v a →
    ∀ (L : Filtration Level mΓ), (∀ q, L q = R.modelPrefix q) →
    ∀ (B₀ b Ay : ℝ) (W : ℝ → Level → Γ → ℝ),
      JointProjectionVersion (freeRanks D.s) (R.model : Measure Γ) L F.test B₀ W →
      (∀ i, ∀ᵐ x ∂(R.model : Measure Γ), |F.pay i x| ≤ b) →
      (∀ iw ∈ A.orderPiece, ∀ᵐ x ∂(R.actual : Measure Ω), |F.terminal iw x| ≤ Ay) →
      (∀ iw ∈ A.orderPiece,
        Marked.actualSeparator R iw =
          augmentedPast (R.actual : Measure Ω) (Z.rawPrefix iw) (Z.entryLevel (record iw)) ∧
        R.departure iw = C.exteriorDeparture iw.1 ∧
        (R.actual : Measure Ω).map (fun x => (R.observe iw x, a iw (R.observe iw x), F.terminal iw x)) =
          P.paying.testLaw (record iw)) ∧
      (∀ q, L q = augmentedPast (R.model : Measure Γ) H.rawPrefix q) ∧
      R.pay.map record = P.paying.law ∧
      Function.uncurry A.coefficient =ᵐ[R.pay] P.paying.coefficient ∘ record ∧
      Marked.GridAtPrecision R.model R.modelPrefix C D.N K ε T
        (fun d h => forwardRankTerminal D rankBand d h F.test) ∧
      PrefixChronologyContract R.model R.modelPrefix C ε
        (fun d h => forwardRankTerminal D rankBand d h F.test) ∧
      WholeSlotTransferOn R C.exteriorDeparture F.terminal F.pay W a (P.paying.coefficient ∘ record)

def ReceiveProjectionEstimatesReverseFamilyReceiverV3Statement : Prop :=
  ∀ (D : Trial) (I J Ω Γ B E : Type) [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace Ω] [mΓ : MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    {k m n c u l : ℕ} {row : CascadeRow m}
    (P : Marked.RawNativeSourcePiece D I B k m c u l row)
    (A : TwoAppendChart D J k) [IsFiniteMeasure A.base]
    (record : J × ℝ → Marked.CreationLabels I c)
    (R : RetainedData (ℝ × J) Ω Γ B)
    (X : ChartObservation A R.actual row u l)
    (Z : Marked.RawChartObservation P A R.actual record)
    (modelRow : CascadeRow n) (H : RepresentativeHistory R.model modelRow E)
    (F : Marked.ReceivingExperiment ℝ J Ω Γ B E)
    (data : ℝ × J → H.Sample → B) (pay : ℝ → H.Sample → ℝ) (test : J → H.Sample → ℝ)
    (C : ChronologyChoice J) (payBand rankBand K : ℕ) (π : Measure (Level × Level))
    (basePrice price variation ε T : ℝ) (tied : Bool) (v a : ℝ × J → B → ℝ),
    Marked.BoundReverseChartReceivesV3 P A record R X Z modelRow H F data pay test C
      payBand rankBand K π basePrice price variation ε T tied v a →
    ∀ (L : Filtration Level mΓ), (∀ q, L q = R.modelPrefix q) →
    ∀ (B₀ b Ay : ℝ) (W : J → Level → Γ → ℝ),
      JointProjectionVersion A.base (R.model : Measure Γ) L F.test B₀ W →
      (∀ w, ∀ᵐ x ∂(R.model : Measure Γ), |F.pay w x| ≤ b) →
      (∀ wi : ℝ × J, wi ∈ Prod.swap ⁻¹' A.orderPiece →
        ∀ᵐ x ∂(R.actual : Measure Ω), |F.terminal wi x| ≤ Ay) →
      (∀ iw ∈ A.orderPiece,
        Marked.actualSeparator R iw.swap =
          augmentedPast (R.actual : Measure Ω) (Z.rawPrefix iw) (Z.entryLevel (record iw)) ∧
        R.departure iw.swap = C.rankDeparture iw.2 ∧
        (R.actual : Measure Ω).map
          (fun x => (R.observe iw.swap x, F.terminal iw.swap x, a iw.swap (R.observe iw.swap x))) =
          P.paying.testLaw (record iw)) ∧
      (∀ q, L q = augmentedPast (R.model : Measure Γ) H.rawPrefix q) ∧
      R.pay.map (record ∘ Prod.swap) = P.paying.law ∧
      Function.uncurry A.coefficient ∘ Prod.swap =ᵐ[R.pay] P.paying.coefficient ∘ record ∘ Prod.swap ∧
      Marked.GridAtPrecision R.model R.modelPrefix C D.N K ε T
        (fun d h => reverseRankTerminal A d h F.test) ∧
      PrefixChronologyContract R.model R.modelPrefix C ε
        (fun d h => reverseRankTerminal A d h F.test) ∧
      WholeSlotTransferOn R C.rankDeparture F.terminal F.pay W a
        (P.paying.coefficient ∘ record ∘ Prod.swap)

def ReceiveProjectionRawTransfersV3Statement : Prop :=
  ReceivingRuleNamedFixedTerminalTransferV3Statement ∧
    ReceiveProjectionEstimatesForwardFamilyReceiverV3Statement ∧
    ReceiveProjectionEstimatesReverseFamilyReceiverV3Statement

end SKUpper
