module
public import SKUpper.Definitions.Local.II.RankPin
public import SKUpper.Definitions.Observables

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace SKUpper

def SingleProjectionRanksStatement : Prop :=
  ∀ (β precision Cdom : ℝ), 1 < β → 0 < precision → 0 < Cdom →
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β →
      2 ≤ D.N → SectionFive D K tag → ∀ (i j : ℕ),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
      (sample firstRank : Ω → Sample D),
      Measurable sample → (P : Measure Ω).map sample = physicalLaw D →
      Measurable firstRank → (P : Measure Ω).map firstRank = physicalLaw D →
    let Q := (P : Measure Ω)
    let ν := freeRanks D.s
    let M := clockMass D.N D.β D.ρ
    let price := C * (logSize D.N)^p * (M⁻¹ + (D.N : ℝ)^(-precision))
    ∀ (useRankClip : Bool),
      let V := bandRankProjectionTest D j firstRank useRankClip
      Measurable (Function.uncurry V) →
      (∀ (useClip : Bool) (f : Level → ℝ) (a : ℝ),
        Measurable (Function.uncurry (unaryProjectionTest D sample useClip)) →
        Measurable f → 0 ≤ a →
        let μ := (freeMeasure D).restrict (cdfBand D i)
        (∀ᵐ q ∂μ, |f q| ≤ a) →
        ∀ (S : Set (Level × ℝ)) (k : Level → ℝ → ℝ) (b₀ : ℝ),
          RankCoefficientOn D S k b₀ →
          SingleProjectionRankBoundsOn μ ν Q k (fun q x => f q * unaryProjectionTest D sample useClip q x)
            V (2*a) 2 (price * a * b₀)) ∧
      (∀ (useClip : Bool) (μ : Measure ℝ) (f : ℝ → ℝ) (a : ℝ),
        μ ≤ ν → Measurable (Function.uncurry (bandRankProjectionTest D i sample useClip)) →
        Measurable f → 0 ≤ a → (∀ᵐ r ∂μ, |f r| ≤ a) →
        ∀ (S : Set (ℝ × ℝ)) (k : ℝ → ℝ → ℝ) (b₀ : ℝ),
          RankCoefficientOn D S k b₀ →
          SingleProjectionRankBoundsOn μ ν Q k (fun r x => f r * bandRankProjectionTest D i sample useClip r x)
            V (2*a) 2 (price * a * b₀)) ∧
      (∀ (Λ : SignedMeasure (Level × Level)) (A₁ A₂ : BinaryPinInput D Ω) (a : ℝ≥0)
        (Ψ : (Level × Level) × (ℝ × ℝ) → ℝ),
        BinaryProjectionTestOn D Q sample i Cdom Λ A₁ A₂ a Ψ →
        ∃ Ψ₀ σ, SignedBinaryProjectionFamilyOn D Q sample Λ A₁ A₂ a Ψ Ψ₀ σ ∧
          let U := fun q x => σ q * centeredBinaryPinTest Q (A₁.value sample) (A₂.value sample) Ψ₀ q x
          ∀ (S : Set ((Level × Level) × ℝ)) (k : Level × Level → ℝ → ℝ) (b₀ : ℝ),
            RankCoefficientOn D S k b₀ →
            SingleProjectionRankBoundsOn Λ.totalVariation ν Q k U V (4*a) 2 (price * a * b₀))

end SKUpper
