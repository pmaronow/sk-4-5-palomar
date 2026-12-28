module
public import SKUpper.Definitions.Local.II.ProjectionPin
public import SKUpper.Definitions.Observables

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
namespace SKUpper

def MovingProjectionStatement : Prop :=
  ∀ (β precision Cdom : ℝ), 1 < β → 0 < precision → 0 < Cdom →
    ∃ C k p : ℝ, 0 < C ∧ 0 ≤ k ∧ 0 ≤ p ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β →
      2 ≤ D.N → SectionFive D K tag → ∀ (i : ℕ),
    ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
      (sample : Ω → Sample D), Measurable sample → (P : Measure Ω).map sample = physicalLaw D →
    let Q := (P : Measure Ω)
    ∀ (F : Filtration Level m), UsualProjectionFiltration Q F →
    ∀ (Z : Ω → ℝ) (B : ℝ), Measurable Z → 0 ≤ B → (∀ᵐ x ∂Q, |Z x| ≤ B) →
      ∃ (V : Level → Ω → ℝ),
        JointProjectionVersion (Measure.dirac ()) Q F (fun (_ : Unit) => Z) B (fun _ => V) ∧
        let v := bandValue D.s i
        let M := clockMass D.N D.β D.ρ
        let ν := (freeMeasure D).restrict (cdfBand D i)
        let price := C * (logSize D.N)^p
        let ε := (D.N : ℝ) ^ (-precision)
        (∀ (useClip : Bool) (f : Level → ℝ) (fmax : ℝ) (d : Level → Level),
          Measurable (Function.uncurry (unaryProjectionTest D sample useClip)) →
          Measurable f → 0 ≤ fmax → (∀ᵐ q ∂ν, |f q| ≤ fmax) → Measurable d →
          DepartureEstimateOn ν Q (fun q x => f q * unaryProjectionTest D sample useClip q x)
            V d (price * (pinScale D v 1 k * lpNorm f 2 ν * lpNorm Z 2 Q +
              ε * fmax * B * ν.real univ))) ∧
        (∀ (Λ : SignedMeasure (Level × Level)) (A₁ A₂ : BinaryPinInput D Ω) (a : ℝ≥0)
          (Ψ : (Level × Level) × (ℝ × ℝ) → ℝ) (d : Level × Level → Level),
          BinaryProjectionTestOn D Q sample i Cdom Λ A₁ A₂ a Ψ → Measurable d →
          ∃ Ψ₀, AnchoredProjectionVersion Λ a Ψ Ψ₀ ∧
            let b := Λ.totalVariation.real univ
            SignedDepartureEstimateOn Λ Q
              (centeredBinaryPinTest Q (A₁.value sample) (A₂.value sample) Ψ₀)
              V d (price * ((a : ℝ) * Real.sqrt (b / (M * v)) * lpNorm Z 2 Q +
                ε * (a : ℝ) * B * b)))

end SKUpper
