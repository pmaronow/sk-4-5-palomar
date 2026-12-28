module
public import SKUpper.Definitions.Local.II.Projection

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace SKUpper

def ReceivingRuleCancellationStatement : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Hd Hz : MeasurableSpace Ω), Hd ≤ Hz → Hz ≤ m →
    ∀ (r : Ω → ℝ), Integrable r P →
      ((∀ W : Ω → ℝ, Measurable[Hz] W → (∃ C : ℝ, ∀ᵐ x ∂P, |W x| ≤ C) →
          P[(fun x => W x * r x) | Hd] =ᵐ[P] 0) ↔
        P[r | Hz] =ᵐ[P] 0)

def ReceivingRuleUnusedPairStatement : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Hz : MeasurableSpace Ω) (n : ℕ), Hz ≤ m →
    ∀ (y y' c : Ω → Fin n → ℝ),
    Measurable y → Measurable y' → Measurable[Hz] c →
    (∀ x j, |y x j| ≤ 1 ∧ |y' x j| ≤ 1 ∧ |c x j| ≤ 1) →
    (∀ (f g : (Fin n → ℝ) → ℝ), Measurable f → Measurable g →
      (∀ v, |f v| ≤ 1 ∧ |g v| ≤ 1) →
      P[(fun x => f (y x) * g (y' x)) | Hz] =ᵐ[P]
        (fun x => P[(f ∘ y) | Hz] x * P[(g ∘ y') | Hz] x)) →
    (∀ j, P[(fun x => y x j) | Hz] =ᵐ[P] (fun x => c x j)) →
    (∀ j, P[(fun x => y' x j) | Hz] =ᵐ[P] (fun x => c x j)) →
    P[(fun x => ∑ j, (y x j * y' x j - (c x j)^2)) | Hz] =ᵐ[P] 0

def ReceivingRuleSharedTerminalStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r W H : Ω → ℝ) (b : ℝ),
    Measurable r → Measurable W → MemLp H 2 P → 0 ≤ b →
    (∀ᵐ x ∂P, |r x| ≤ 2) → (∀ᵐ x ∂P, |W x| ≤ b) →
    let Y := fun x => W x * r x
    MemLp Y 2 P ∧ lpNorm Y 2 P ≤ b * lpNorm r 2 P ∧
    (∀ᵐ x ∂P, |Y x| ≤ 2 * b) ∧
    Integrable (fun x => H x * Y x) P ∧
    |∫ x, H x * Y x ∂P| ≤ lpNorm H 2 P * (b * lpNorm r 2 P)

def ReceivingRuleKernelFubiniStatement : Prop :=
  ∀ (E Ω : Type) [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E Ω) [IsMarkovKernel κ]
    (Y : E × Ω → ℝ) (B : ℝ), Measurable Y → (∀ z, |Y z| ≤ B) →
    Integrable (fun e => ∫ x, Y (e,x) ∂κ e) μ ∧
    (∫ e, ∫ x, Y (e,x) ∂κ e ∂μ) = ∫ z, Y z ∂(μ ⊗ₘ κ)

def ReceivingRuleFixedMarkFubiniStatement : Prop :=
  ReceivingRuleCancellationStatement ∧ ReceivingRuleUnusedPairStatement ∧
    ReceivingRuleSharedTerminalStatement ∧ ReceivingRuleKernelFubiniStatement

def covarianceProductOn {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration Paper.Overlap m) (Z Z' : Ω → ℝ) (q : Paper.Overlap) : ℝ :=
  ∫ x, P[Z | F q] x * P[Z' | F q] x ∂P

def ReceivingRuleCovarianceProductBVStatement : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Paper.Overlap m) (Z Z' : Ω → ℝ), MemLp Z 2 P → MemLp Z' 2 P →
    ∀ (n : ℕ) (t : ℕ → Paper.Overlap), Monotone t →
      (∑ j ∈ Finset.range n, |covarianceProductOn P F Z Z' (t (j + 1)) -
        covarianceProductOn P F Z Z' (t j)|) ≤ lpNorm Z 2 P * lpNorm Z' 2 P

end SKUpper
