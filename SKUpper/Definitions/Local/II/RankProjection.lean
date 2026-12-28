module
public import SKUpper.Definitions.Local.II.Projection
public import SKUpper.Definitions.MarkedReceiving

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal Topology Classical
namespace SKUpper

def WeightedPinBound {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (μ : Measure I) (P : Measure Ω) (U : I → Ω → ℝ) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ (n : ℕ) (b : Fin n → I → ℝ), (∀ j, Measurable (b j)) →
    (∀ᵐ i ∂μ, (∑ j, |b j i|) ≤ 1) →
    (∑ j, lpNorm (fun x => ∫ i, b j i * U i x ∂μ) 2 P ^ 2) ≤ R ^ 2

def RankPinBound {Ω : Type*} [MeasurableSpace Ω] (D : Trial) (band : ℕ)
    (P : Measure Ω) (V : ℝ → Ω → ℝ) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ (n : ℕ) (b : Fin n → ℝ → ℝ), (∀ j, Measurable (b j)) →
    (∀ᵐ w ∂freeRanks D.s, (∑ j, (b j w)^2) ≤ if freeQuantile D w ∈ cdfBand D band then 1 else 0) →
    (∑ j, lpNorm (fun x => ∫ w, b j w * V w x ∂freeRanks D.s) 2 P ^ 2) ≤ R ^ 2

def RankCoefficientOn {I : Type} [MeasurableSpace I] (D : Trial)
    (S : Set (I × ℝ)) (k : I → ℝ → ℝ) (b₀ : ℝ) : Prop :=
  MeasurableSet S ∧ Measurable (Function.uncurry k) ∧
  (∀ i w, (i,w) ∉ S ∨ w ∉ Ioo 0 (1-D.s) → k i w = 0) ∧ RankVariationBound k b₀

def RankProjectionPriceOn {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (μ : Measure I) (ν : Measure ℝ) (P : Measure Ω) (k : I → ℝ → ℝ)
    (A B : I → ℝ → Ω → ℝ) (bound : ℝ) : Prop :=
  let H := fun x => ∫ i, ∫ w, k i w * A i w x * B i w x ∂ν ∂μ
  Integrable H P ∧ lpNorm H 1 P ≤ bound ∧
  ∀ (W : Ω → ℝ) (C : ℝ), Measurable W → (∀ᵐ x ∂P, |W x| ≤ C) →
    Integrable (fun x => W x * H x) P ∧ |∫ x, W x * H x ∂P| ≤ C * bound

def rankExpansion (D : Trial) (band J : ℕ) {I : Type}
    (k : I → ℝ → ℝ) (i : I) (w : ℝ) : ℝ :=
  ((none :: (List.range J).map some).map fun depth =>
    ((rankCells depth).map fun h =>
      rankContrast D.s k depth h i * rankBasis D band depth h w).sum).sum

end SKUpper
