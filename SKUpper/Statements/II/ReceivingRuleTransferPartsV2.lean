module
public import SKUpper.Statements.II.ReceivingRuleTransferParts
public import SKUpper.Marked.BindingV2

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SKUpper

def FixedTerminalTransferOn {I Ω Γ B : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace B] (R : RetainedData I Ω Γ B)
    (Y : I → Ω → ℝ) (Z W : Γ → ℝ) (v w : I → B → ℝ) (c : I → ℝ) : Prop :=
  let P := (R.actual : Measure Ω)
  let Q := (R.model : Measure Γ)
  let H₁ := fun i => ∫ x, w i (R.observe i x) * Y i x ∂P
  let H₂ := fun i => ∫ x, W x * v i (R.represent i x) ∂Q
  FixedReceiver R Y Z v ∧ H₁ =ᵐ[R.pay] H₂ ∧
    Integrable (fun i => c i * H₁ i) R.pay ∧
    Integrable (fun i => c i * H₂ i) R.pay ∧
    (∫ i, c i * H₁ i ∂(R.pay)) = ∫ i, c i * H₂ i ∂(R.pay)

def ReceivingRuleNamedFixedTerminalTransferV2Statement : Prop :=
  ∀ (I Ω Γ B : Type) [MeasurableSpace I] [MeasurableSpace Ω]
    [mΓ : MeasurableSpace Γ] [MeasurableSpace B]
    (R : RetainedData I Ω Γ B) (S : Set I) (entry : I → MeasurableSpace Ω)
    (departure : I → Level) (observe : I → Ω → B) (represent : I → Γ → B)
    (terminal : I → Ω → ℝ) (Z W : Γ → ℝ) (w : I → B → ℝ) (A b : ℝ),
    Marked.DesignatedReceiverOn R S entry departure observe represent terminal terminal →
    MeasurableSet S → (∀ᵐ i ∂ R.pay, i ∈ S) →
    Measurable (Function.uncurry terminal) → Integrable Z (R.model : Measure Γ) →
    ∀ (K : Kernel (I × B) ℝ) [IsMarkovKernel K]
      (Ksep : (i : I) → @Kernel B ℝ (R.separatorField i) inferInstance),
      (∀ i a, Ksep i a = K (i,a)) →
      (∀ i ∈ S, (R.actual : Measure Ω).map (observe i) =
        (R.model : Measure Γ).map (represent i)) →
      (∀ i ∈ S, Integrable (terminal i) (R.actual : Measure Ω) ∧
        Marked.JointTerminalLaw (R.actual : Measure Ω) (observe i) (terminal i) (K.sectR i)) →
      (∀ i ∈ S, @Marked.JointTerminalLaw Γ B mΓ (R.separatorField i)
        (R.model : Measure Γ) (represent i) Z (Ksep i)) →
      FixedOutsideMultiplier R S w W b →
      (∀ i ∈ S, ∀ᵐ x ∂(R.actual : Measure Ω), |terminal i x| ≤ A) →
      ∀ (c : I → ℝ), Integrable c R.pay →
        FixedTerminalTransferOn R terminal Z W (fun i a => ∫ r, r ∂K (i,a)) w c

def WholeSlotTransferOn {I J Ω Γ B : Type} [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B]
    (R : RetainedData (I × J) Ω Γ B) (depart : I → Level)
    (Y : I × J → Ω → ℝ) (U : I → Γ → ℝ) (W : J → Level → Γ → ℝ)
    (a : I × J → B → ℝ) (c : I × J → ℝ) : Prop :=
  let P := (R.actual : Measure Ω)
  let Q := (R.model : Measure Γ)
  let H₁ := fun ij => ∫ x, a ij (R.observe ij x) * Y ij x ∂P
  let H₂ := fun ij => ∫ x, U ij.1 x * W ij.2 (depart ij.1) x ∂Q
  H₁ =ᵐ[R.pay] H₂ ∧
    Integrable (fun ij => c ij * H₁ ij) R.pay ∧
    Integrable (fun ij => c ij * H₂ ij) R.pay ∧
    (∫ ij, c ij * H₁ ij ∂(R.pay)) = ∫ ij, c ij * H₂ ij ∂(R.pay)

def ReceivingRuleNativeForwardTransferV2Statement : Prop :=
  ∀ (D : Trial) (I J Ω Γ B E : Type) [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace Ω] [mΓ : MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    {k m n c u l : ℕ} {row : CascadeRow m}
    (P : Marked.NativeSourcePiece D I B k m c u l row)
    (A : TwoAppendChart D J k) [IsFiniteMeasure A.base]
    (record : J × ℝ → Marked.CreationLabels I c) (R : RetainedData (J × ℝ) Ω Γ B)
    (X : ChartObservation A R.actual row u l) (modelRow : CascadeRow n)
    (H : RepresentativeHistory R.model modelRow E)
    (F : Marked.ReceivingExperiment J ℝ Ω Γ B E)
    (data : J × ℝ → H.Sample → B) (pay : J → H.Sample → ℝ) (test : ℝ → H.Sample → ℝ)
    (C : ChronologyChoice J) (payBand rankBand K : ℕ) (π : Measure (Level × Level))
    (basePrice price variation ε T : ℝ) (tied : Bool) (v a : J × ℝ → B → ℝ),
    Marked.BoundForwardChartReceivesV2 P A record R X modelRow H F data pay test C
      payBand rankBand K π basePrice price variation ε T tied v a →
    ∀ (L : Filtration Level mΓ), (∀ q, L q = R.modelPrefix q) →
    ∀ (B₀ b Ay : ℝ) (W : ℝ → Level → Γ → ℝ),
    JointProjectionVersion (freeRanks D.s) (R.model : Measure Γ) L F.test B₀ W →
    (∀ i, ∀ᵐ x ∂(R.model : Measure Γ), |F.pay i x| ≤ b) →
    (∀ iw ∈ A.orderPiece, ∀ᵐ x ∂(R.actual : Measure Ω), |F.terminal iw x| ≤ Ay) →
    R.pay.map record = P.paying.law ∧
      (Function.uncurry A.coefficient) =ᵐ[R.pay] (P.paying.coefficient ∘ record) ∧
      PrefixChronologyContract R.model R.modelPrefix C ε
        (fun d h => forwardRankTerminal D rankBand d h F.test) ∧
      WholeSlotTransferOn R C.exteriorDeparture F.terminal F.pay W a
        (P.paying.coefficient ∘ record)

def ReceivingRuleNativeReverseTransferV2Statement : Prop :=
  ∀ (D : Trial) (I J Ω Γ B E : Type) [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace Ω] [mΓ : MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    {k m n c u l : ℕ} {row : CascadeRow m}
    (P : Marked.NativeSourcePiece D I B k m c u l row)
    (A : TwoAppendChart D J k) [IsFiniteMeasure A.base]
    (record : J × ℝ → Marked.CreationLabels I c) (R : RetainedData (ℝ × J) Ω Γ B)
    (X : ChartObservation A R.actual row u l) (modelRow : CascadeRow n)
    (H : RepresentativeHistory R.model modelRow E)
    (F : Marked.ReceivingExperiment ℝ J Ω Γ B E)
    (data : ℝ × J → H.Sample → B) (pay : ℝ → H.Sample → ℝ) (test : J → H.Sample → ℝ)
    (C : ChronologyChoice J) (payBand rankBand K : ℕ) (π : Measure (Level × Level))
    (basePrice price variation ε T : ℝ) (tied : Bool) (v a : ℝ × J → B → ℝ),
    Marked.BoundReverseChartReceivesV2 P A record R X modelRow H F data pay test C
      payBand rankBand K π basePrice price variation ε T tied v a →
    ∀ (L : Filtration Level mΓ), (∀ q, L q = R.modelPrefix q) →
    ∀ (B₀ b Ay : ℝ) (W : J → Level → Γ → ℝ),
    JointProjectionVersion A.base (R.model : Measure Γ) L F.test B₀ W →
    (∀ w, ∀ᵐ x ∂(R.model : Measure Γ), |F.pay w x| ≤ b) →
    (∀ wi : ℝ × J, (wi.2, wi.1) ∈ A.orderPiece →
      ∀ᵐ x ∂(R.actual : Measure Ω), |F.terminal wi x| ≤ Ay) →
    R.pay.map (record ∘ Prod.swap) = P.paying.law ∧
      (Function.uncurry A.coefficient ∘ Prod.swap) =ᵐ[R.pay]
        (P.paying.coefficient ∘ record ∘ Prod.swap) ∧
      PrefixChronologyContract R.model R.modelPrefix C ε
        (fun d h => reverseRankTerminal A d h F.test) ∧
      WholeSlotTransferOn R C.rankDeparture F.terminal F.pay W a
        (P.paying.coefficient ∘ record ∘ Prod.swap)

end SKUpper
