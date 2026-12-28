module
public import SKUpper.Definitions.Local.II.Projection
public import SKUpper.Definitions.Receiving

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
namespace SKUpper

def ReceivingRuleFixedTerminalTransferStatement : Prop :=
  ∀ (I Ω Γ A : Type) [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace A]
    (R : RetainedData I Ω Γ A) (S : Set I) (Y : I → Ω → ℝ)
    (Z W : Γ → ℝ) (v w : I → A → ℝ) (B b : ℝ),
    FixedReceiverOn R S Y Z v → FixedOutsideMultiplier R S w W b →
    (∀ i ∈ S, ∀ᵐ x ∂(R.actual : Measure Ω), |Y i x| ≤ B) →
    ∀ (c : I → ℝ), Integrable c R.pay →
      let P := (R.actual : Measure Ω)
      let Q := (R.model : Measure Γ)
      let H₁ := fun i => ∫ x, w i (R.observe i x) * Y i x ∂P
      let H₂ := fun i => ∫ x, W x * v i (R.represent i x) ∂Q
      FixedReceiver R Y Z v ∧ H₁ =ᵐ[R.pay] H₂ ∧
      Integrable (fun i => c i * H₁ i) R.pay ∧ Integrable (fun i => c i * H₂ i) R.pay ∧
      (∫ i, c i * H₁ i ∂(R.pay)) = ∫ i, c i * H₂ i ∂(R.pay)

def ReceivingRuleWholeSlotTransferStatement : Prop :=
  ∀ (I J Ω Γ A : Type) [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace Ω] [m : MeasurableSpace Γ] [MeasurableSpace A]
    (R : RetainedData (I × J) Ω Γ A) (p : Measure I) [IsFiniteMeasure p]
    (q : Measure J) [IsFiniteMeasure q] (S : Set (I × J)) (d : I → Level)
    (Y : I × J → Ω → ℝ) (U : I → Γ → ℝ) (V : J → Γ → ℝ) (v a : I × J → A → ℝ),
    FamilyReceiver R p q S d Y V v → FamilyRetainedFactor R S a U →
    ∀ (F : Filtration Level m), (∀ t, F t = R.modelPrefix t) →
    ∀ (B b Ay : ℝ) (W : J → Level → Γ → ℝ),
    JointProjectionVersion q (R.model : Measure Γ) F V B W →
    (∀ i, ∀ᵐ x ∂(R.model : Measure Γ), |U i x| ≤ b) →
    (∀ ij ∈ S, ∀ᵐ x ∂(R.actual : Measure Ω), |Y ij x| ≤ Ay) →
    ∀ (c : I × J → ℝ), Integrable c R.pay →
      let P := (R.actual : Measure Ω)
      let Q := (R.model : Measure Γ)
      let H₁ := fun ij => ∫ x, a ij (R.observe ij x) * Y ij x ∂P
      let H₂ := fun ij => ∫ x, U ij.1 x * W ij.2 (d ij.1) x ∂Q
      H₁ =ᵐ[R.pay] H₂ ∧
      Integrable (fun ij => c ij * H₁ ij) R.pay ∧ Integrable (fun ij => c ij * H₂ ij) R.pay ∧
      (∫ ij, c ij * H₁ ij ∂(R.pay)) = ∫ ij, c ij * H₂ ij ∂(R.pay)

end SKUpper
