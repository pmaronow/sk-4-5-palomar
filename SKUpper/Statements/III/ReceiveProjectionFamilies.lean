module
public import SKUpper.Statements.II.ReceivingRule
public import SKUpper.Marked.ReceivingV2

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SKUpper

def ReceiveProjectionEstimatesForwardFamilyReceiverStatement : Prop :=
  ∀ (D : Trial) (I Ω Γ B E Y₀ : Type) [MeasurableSpace I] [MeasurableSpace Ω]
    [mΓ : MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace Y₀]
    (k m n u l : ℕ) (A : TwoAppendChart D I k) [IsFiniteMeasure A.base]
    (R : RetainedData (I × ℝ) Ω Γ B)
    (piece : PayingHistory Y₀ B) (record : I × ℝ → Y₀)
    (row : CascadeRow m) (modelRow : CascadeRow n)
    (X : ChartObservation A R.actual row u l) (H : RepresentativeHistory R.model modelRow E)
    (actualData : I × ℝ → ObservedTreeSample m u l → B)
    (actualTest : I × ℝ → ObservedTreeSample m u l → ℝ)
    (modelData : I × ℝ → H.Sample → B) (modelPay : I → H.Sample → ℝ)
    (modelTest : ℝ → H.Sample → ℝ) (C : ChronologyChoice I) (payBand rankBand : ℕ)
    (π : Measure (Level × Level)) (price variation ε : ℝ)
    (Y : I × ℝ → Ω → ℝ) (U : I → Γ → ℝ) (V : ℝ → Γ → ℝ)
    (v a : (I × ℝ) → B → ℝ),
    PrefixBoundForwardChartReceives A R piece record row modelRow u l X H actualData actualTest
      modelData modelPay modelTest C payBand rankBand π price variation ε Y U V v a →
    ∀ (F : Filtration Level mΓ), (∀ t, F t = R.modelPrefix t) →
    ∀ (B₀ b Ay : ℝ) (W : ℝ → Level → Γ → ℝ),
      JointProjectionVersion (freeRanks D.s) (R.model : Measure Γ) F V B₀ W →
      (∀ i, ∀ᵐ x ∂(R.model : Measure Γ), |U i x| ≤ b) →
      (∀ iw ∈ A.orderPiece, ∀ᵐ x ∂(R.actual : Measure Ω), |Y iw x| ≤ Ay) →
      let c := Function.uncurry A.coefficient
      Integrable c R.pay →
      let P := (R.actual : Measure Ω)
      let Q := (R.model : Measure Γ)
      let F₁ := fun iw => ∫ x, a iw (R.observe iw x) * Y iw x ∂P
      let F₂ := fun iw : I × ℝ => ∫ x, U iw.1 x * W iw.2 (C.exteriorDeparture iw.1) x ∂Q
      F₁ =ᵐ[R.pay] F₂ ∧ Integrable (fun iw => c iw * F₁ iw) R.pay ∧
      Integrable (fun iw => c iw * F₂ iw) R.pay ∧
      (∫ iw, c iw * F₁ iw ∂(R.pay)) = ∫ iw, c iw * F₂ iw ∂(R.pay)

def ReceiveProjectionEstimatesReverseFamilyReceiverStatement : Prop :=
  ∀ (D : Trial) (I Ω Γ B E Y₀ : Type) [MeasurableSpace I] [MeasurableSpace Ω]
    [mΓ : MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace Y₀]
    (k m n u l : ℕ) (A : TwoAppendChart D I k) [IsFiniteMeasure A.base]
    (R : RetainedData (ℝ × I) Ω Γ B)
    (piece : PayingHistory Y₀ B) (record : I × ℝ → Y₀)
    (row : CascadeRow m) (modelRow : CascadeRow n)
    (X : ChartObservation A R.actual row u l) (H : RepresentativeHistory R.model modelRow E)
    (actualData : I × ℝ → ObservedTreeSample m u l → B)
    (actualTest : I × ℝ → ObservedTreeSample m u l → ℝ)
    (modelData : ℝ × I → H.Sample → B) (modelPay : ℝ → H.Sample → ℝ)
    (modelTest : I → H.Sample → ℝ) (C : ChronologyChoice I) (payBand rankBand : ℕ)
    (π : Measure (Level × Level)) (price variation ε : ℝ)
    (Y : ℝ × I → Ω → ℝ) (U : I → Γ → ℝ) (V : ℝ → Γ → ℝ)
    (v a : (ℝ × I) → B → ℝ),
    PrefixBoundReverseChartReceives A R piece record row modelRow u l X H actualData actualTest
      modelData modelPay modelTest C payBand rankBand π price variation ε Y U V v a →
    ∀ (F : Filtration Level mΓ), (∀ t, F t = R.modelPrefix t) →
    ∀ (B₀ b Ay : ℝ) (W : I → Level → Γ → ℝ),
      JointProjectionVersion A.base (R.model : Measure Γ) F U B₀ W →
      (∀ w, ∀ᵐ x ∂(R.model : Measure Γ), |V w x| ≤ b) →
      (∀ wi : ℝ × I, (wi.2, wi.1) ∈ A.orderPiece →
        ∀ᵐ x ∂(R.actual : Measure Ω), |Y wi x| ≤ Ay) →
      let c := fun wi : ℝ × I => A.coefficient wi.2 wi.1
      Integrable c R.pay →
      let P := (R.actual : Measure Ω)
      let Q := (R.model : Measure Γ)
      let F₁ := fun wi => ∫ x, a wi (R.observe wi x) * Y wi x ∂P
      let F₂ := fun wi : ℝ × I => ∫ x, V wi.1 x * W wi.2 (C.rankDeparture wi.1) x ∂Q
      F₁ =ᵐ[R.pay] F₂ ∧ Integrable (fun wi => c wi * F₁ wi) R.pay ∧
      Integrable (fun wi => c wi * F₂ wi) R.pay ∧
      (∫ wi, c wi * F₁ wi ∂(R.pay)) = ∫ wi, c wi * F₂ wi ∂(R.pay)

end SKUpper
