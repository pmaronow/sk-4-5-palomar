module
public import SKUpper.Definitions.Local.II.ProjectionPin
public import SKUpper.Definitions.Local.II.RankProjection

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace SKUpper

def bandRankProjectionTest {Ω : Type*} (D : Trial) (band : ℕ) (sample : Ω → Sample D)
    (useClip : Bool) (w : ℝ) (x : Ω) : ℝ :=
  if freeQuantile D w ∈ cdfBand D band then unaryProjectionTest D sample useClip (freeQuantile D w) x else 0

def BoundedPinFamily {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (P : Measure Ω) (U : I → Ω → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ Measurable (Function.uncurry U) ∧ ∀ i, ∀ᵐ x ∂P, |U i x| ≤ B

def SignedBinaryProjectionFamilyOn {Ω : Type} [MeasurableSpace Ω] (D : Trial)
    (P : Measure Ω) (sample : Ω → Sample D) (Λ : SignedMeasure (Level × Level))
    (A₁ A₂ : BinaryPinInput D Ω) (a : ℝ≥0)
    (Ψ Ψ₀ : (Level × Level) × (ℝ × ℝ) → ℝ) (σ : Level × Level → ℝ) : Prop :=
  AnchoredProjectionVersion Λ a Ψ Ψ₀ ∧ Measurable σ ∧
  (∀ q, |σ q| ≤ 1) ∧ Λ.totalVariation.withDensityᵥ σ = Λ ∧
  BoundedPinFamily P
    (fun q x => σ q * centeredBinaryPinTest P (A₁.value sample) (A₂.value sample) Ψ₀ q x)
    (4 * (a : ℝ))

def SingleProjectionRankBoundsOn {I Ω : Type*} [MeasurableSpace I] [m : MeasurableSpace Ω]
    (μ : Measure I) (ν : Measure ℝ) (P : Measure Ω) (k : I → ℝ → ℝ)
    (U : I → Ω → ℝ) (V : ℝ → Ω → ℝ) (Amax Bmax price : ℝ) : Prop :=
  RankProjectionPriceOn μ ν P k (fun i _ => U i) (fun _ => V) price ∧
  ∀ (F : Filtration Level m), UsualProjectionFiltration P F →
    (∀ (d : I → Level), Measurable d →
      ∃ W, JointProjectionVersion ν P F V Bmax W ∧
        RankProjectionPriceOn μ ν P k (fun i _ => U i) (fun i w => W w (d i)) price) ∧
    (∀ (d : ℝ → Level), Measurable d →
      ∃ W, JointProjectionVersion μ P F U Amax W ∧
        RankProjectionPriceOn μ ν P k (fun i w => W i (d w)) (fun _ => V) price)

end SKUpper
