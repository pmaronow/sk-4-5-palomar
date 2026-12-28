module
public import SKUpper.Definitions.Response

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper
open scoped ENNReal NNReal BigOperators
namespace SKUpper

def plantedPinArgument (D : Trial) (q : Level) (z : Sample D) : ℝ :=
  2 * spinScore D q z - expectedSelfOverlap D q

def AnchoredPinTest {L : Type} [MeasurableSpace L] (μ : Measure L) (a : ℝ≥0)
    (Ψ : L × (ℝ × ℝ) → ℝ) : Prop :=
  (∀ p y, LipschitzWith a (fun x : ℝ => Ψ (p, (x, y)))) ∧
  (∀ p x, LipschitzWith a (fun y : ℝ => Ψ (p, (x, y)))) ∧
  ∀ x y : ℚ, AEMeasurable
    (fun p => Ψ (p, ((x : ℝ), (y : ℝ))) - Ψ (p, (0, 0))) μ

def AnchoredBinaryTest (Λ : SignedMeasure (Level × Level)) (a : ℝ≥0)
    (Ψ : (Level × Level) × (ℝ × ℝ) → ℝ) : Prop :=
  AnchoredPinTest Λ.totalVariation a Ψ

def centeredBinaryPinTest {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Level × Ω → ℝ) (Ψ : (Level × Level) × (ℝ × ℝ) → ℝ)
    (label : Level × Level) (ω : Ω) : ℝ :=
  Ψ (label, (A (label.1, ω), B (label.2, ω))) -
    ∫ u, Ψ (label, (A (label.1, u), B (label.2, u))) ∂P

def localizedRankVariation (D : Trial) (i : ℕ) (Λ : List (SignedMeasure (Level × Level))) :
    Measure Level × Measure Level :=
  (((occurrenceVariation Λ).map Prod.fst).restrict (cdfBand D i),
   ((occurrenceVariation Λ).map Prod.snd).restrict (cdfBand D i))

inductive BinaryPinInput (D : Trial) (Ω : Type)
  | self
  | prefixClip
  | rawClip (pair : Level × Ω → Configuration D.N × Configuration D.N)

def BinaryPinInput.value {D : Trial} {Ω : Type} (A : BinaryPinInput D Ω)
    (sample : Ω → Sample D) (u : Level × Ω) : ℝ :=
  match A with
  | .self => centeredSelf D u.1 (sample u.2)
  | .prefixClip => projectedClip D u.1 (sample u.2)
  | .rawClip pair => centeredPairClip D u.1 (pair u).1 (pair u).2

def BinaryPinInput.IsGenuine {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (A : BinaryPinInput D Ω) (P : Measure Ω) (sample : Ω → Sample D)
    (marks : Measure Level) : Prop :=
  Measurable (A.value sample) ∧
  match A with
  | .self | .prefixClip => True
  | .rawClip pair => Measurable pair ∧ ∀ᵐ q ∂marks,
      P.map (fun ω => (sample ω, pair (q, ω))) = replicaLaw D q

end SKUpper
