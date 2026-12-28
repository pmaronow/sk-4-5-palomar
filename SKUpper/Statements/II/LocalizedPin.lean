module
public import SKUpper.Definitions.Local.II.PinTests

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
namespace SKUpper

def LocalizedPinStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ Cdom : ℝ, 0 < Cdom →
  ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β →
    2 ≤ D.N → SectionFive D K tag →
  ∀ (i n : ℕ) (Λ : Fin n → SignedMeasure (Level × Level)) (a : ℝ≥0)
    (Ψ : Fin n → (Level × Level) × (ℝ × ℝ) → ℝ),
    (∀ j, (Λ j).totalVariation {p | ¬ p.2 ≤ p.1} = 0) →
    OccurrenceBounds D i Cdom (List.ofFn Λ) →
    (∀ j, AnchoredBinaryTest (Λ j) a (Ψ j)) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (sample : Ω → Sample D),
    Measurable sample → (P : Measure Ω).map sample = physicalLaw D →
  ∀ A B : BinaryPinInput D Ω,
    A.IsGenuine (P : Measure Ω) sample ((occurrenceVariation (List.ofFn Λ)).map Prod.fst) →
    B.IsGenuine (P : Measure Ω) sample ((occurrenceVariation (List.ofFn Λ)).map Prod.snd) →
    ∃ Ψ₀ : Fin n → (Level × Level) × (ℝ × ℝ) → ℝ,
      (∀ j, Measurable (Ψ₀ j) ∧ AnchoredBinaryTest (Λ j) a (Ψ₀ j) ∧
        (∀ p, Ψ₀ j (p, (0, 0)) = 0) ∧
        ∀ᵐ p ∂(Λ j).totalVariation, ∀ x y : ℝ,
          Ψ₀ j (p, (x,y)) = Ψ j (p, (x,y)) - Ψ j (p, (0,0))) ∧
      let b := (occurrenceVariation (List.ofFn Λ)).real univ
      let v := bandValue D.s i
      let M := clockMass D.N D.β D.ρ
      let price := C * (logSize D.N)^k * (a : ℝ)^2
      let integralSquare := ∑ j : Fin n, ∫ ω,
        (signedIntegral (Λ j)
          (fun p => centeredBinaryPinTest (P : Measure Ω) (A.value sample) (B.value sample)
            (Ψ₀ j) p ω))^2 ∂(P : Measure Ω)
      integralSquare ≤ price * b / (M * v) ∧
      integralSquare ≤ price * (2 * Cdom) / M ∧
      ∀ Θ : ℝ, 0 ≤ Θ → b ≤ Cdom * v * Θ →
        integralSquare ≤ price * Cdom * Θ / M

end SKUpper
