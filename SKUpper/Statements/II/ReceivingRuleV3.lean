module
public import SKUpper.Statements.II.ReceivingRuleV2
public import SKUpper.Marked.FixedBindingV3

@[expose] public section
noncomputable section
open MeasureTheory

namespace SKUpper

def ReceivingRuleNamedFixedTerminalTransferV3Statement : Prop :=
  ∀ (I Ω Γ B E : Type) [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    {m n k u l : ℕ} {row : CascadeRow m} {modelRow : CascadeRow n}
    (P : PayingHistory I B) (F : Marked.FixedNativePieceV3 row k u l P)
    (R : RetainedData I Ω Γ B) (X : Marked.FixedRawObservation F R.actual)
    (H : RepresentativeHistory R.model modelRow E)
    (G : Marked.FixedReceivingExperiment (I := I) (Ω := Ω) (B := B) H)
    (v w : I → B → ℝ) (W : Γ → ℝ) (A b : ℝ),
    Marked.BoundFixedReceiverOnV3 F R X H G v →
    FixedOutsideMultiplier R F.piece w W b →
    (∀ i ∈ F.piece, X.first i =ᵐ[(R.actual : Measure Ω)] fun x => w i (R.observe i x)) →
    (∀ i ∈ F.piece, ∀ᵐ x ∂(R.actual : Measure Ω), |X.terminal i x| ≤ A) →
    Integrable P.coefficient P.law →
    let H₁ := fun i => ∫ x, X.first i x * X.terminal i x ∂(R.actual : Measure Ω)
    let H₂ := fun i => ∫ x, W x * v i (R.represent i x) ∂(R.model : Measure Γ)
    (∀ i ∈ F.piece,
      (R.actual : Measure Ω)[X.terminal i | R.actualField i]
        =ᵐ[(R.actual : Measure Ω)] (fun x => v i (R.observe i x)) ∧
      (R.actual : Measure Ω)[X.terminal i |
        augmentedPast (R.actual : Measure Ω) (F.rawPrefix X.sample i) (F.entryLevel i)]
        =ᵐ[(R.actual : Measure Ω)] (fun x => v i (R.observe i x)) ∧
      (R.model : Measure Γ)[G.terminal ∘ H.sample | R.modelPrefix (G.departure i)]
        =ᵐ[(R.model : Measure Γ)] (fun x => v i (R.represent i x))) ∧
    H₁ =ᵐ[P.law] H₂ ∧ Integrable (fun i => P.coefficient i * H₁ i) P.law ∧
      Integrable (fun i => P.coefficient i * H₂ i) P.law ∧
      (∫ i, P.coefficient i * H₁ i ∂P.law) = ∫ i, P.coefficient i * H₂ i ∂P.law

def ReceivingRuleV3Statement : Prop :=
  ReceivingRuleFixedMarkFubiniStatement ∧ ReceivingRuleEarlierRevealStatement ∧
    ReceivingRuleNamedFixedTerminalTransferV3Statement ∧
    ReceivingRuleNativeForwardTransferV2Statement ∧ ReceivingRuleNativeReverseTransferV2Statement ∧
    ReceivingRuleThermalLastStatement ∧ ReceivingRuleCovarianceProductBVStatement ∧
    ReceivingRuleDiagonalSelectorBoundV2Statement

end SKUpper
