module
public import SKUpper.Definitions.Local.II.Projection
public import SKUpper.Definitions.Local.II.PinTests

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace SKUpper

def unaryProjectionTest {Ω : Type*} (D : Trial) (sample : Ω → Sample D)
    (useClip : Bool) (q : Level) (x : Ω) : ℝ :=
  if useClip then projectedClip D q (sample x) else centeredSelf D q (sample x)

def BinaryProjectionTestOn {Ω : Type} [MeasurableSpace Ω] (D : Trial)
    (P : Measure Ω) (sample : Ω → Sample D) (i : ℕ) (Cdom : ℝ)
    (Λ : SignedMeasure (Level × Level)) (A B : BinaryPinInput D Ω) (a : ℝ≥0)
    (Ψ : (Level × Level) × (ℝ × ℝ) → ℝ) : Prop :=
  Λ.totalVariation {q | ¬ q.2 ≤ q.1} = 0 ∧
  OccurrenceBounds D i Cdom [Λ] ∧ AnchoredBinaryTest Λ a Ψ ∧
  A.IsGenuine P sample (Λ.totalVariation.map Prod.fst) ∧
  B.IsGenuine P sample (Λ.totalVariation.map Prod.snd)

def AnchoredProjectionVersion (Λ : SignedMeasure (Level × Level)) (a : ℝ≥0)
    (Ψ Ψ₀ : (Level × Level) × (ℝ × ℝ) → ℝ) : Prop :=
  Measurable Ψ₀ ∧ AnchoredBinaryTest Λ a Ψ₀ ∧ (∀ p, Ψ₀ (p,(0,0)) = 0) ∧
    ∀ᵐ p ∂Λ.totalVariation, ∀ x y : ℝ, Ψ₀ (p,(x,y)) = Ψ (p,(x,y)) - Ψ (p,(0,0))

def SignedDepartureEstimateOn {I : Type} {Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (Λ : SignedMeasure I) (P : Measure Ω) (A : I → Ω → ℝ)
    (V : Level → Ω → ℝ) (d : I → Level) (bound : ℝ) : Prop :=
  let H := fun (x : Ω) => signedIntegral Λ (fun (i : I) => A i x * V (d i) x)
  Integrable H P ∧ lpNorm H 1 P ≤ bound ∧
  ∀ (W : Ω → ℝ) (B : ℝ), Measurable W → (∀ᵐ x ∂P, |W x| ≤ B) →
    Integrable (fun x => W x * H x) P ∧ |∫ x, W x * H x ∂P| ≤ B * bound

end SKUpper
