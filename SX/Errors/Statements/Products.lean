module
public import SX.Errors.Interface
public import UShortProductMoments
public import LowerBudgetOrders
public import MovingProduct
public import SitesCharges

@[expose] public section

open MeasureTheory Set

namespace SKSharp
noncomputable section
open UpperFlank

def errProductData {X : Type} [MeasurableSpace X] (μ : Measure X)
    (K : ℝ) (p j : ℕ) (u v : Fin j → X → ℝ) (ε : ℝ) : Prop :=
  let m := 2*(j+1)
  (∀ i, Measurable (u i) ∧ Measurable (v i) ∧
    Integrable (fun x => |u i x|^m) μ ∧ (∫ x, |u i x|^m ∂μ) ≤ (K*(m:ℝ)^p)^m) ∧
  (∀ᵐ x ∂μ, ∀ i, |u i x - v i x| ≤ ε)

def errProductSquares {X : Type} [MeasurableSpace X] (μ : Measure X)
    (B ε : ℝ) (F G : X → ℝ) : Prop :=
  Measurable F ∧ Measurable G ∧
  Integrable (fun x => (F x)^2) μ ∧ (∫ x, (F x)^2 ∂μ) ≤ B ∧
  Integrable (fun x => (F x-G x)^2) μ ∧ (∫ x, (F x-G x)^2 ∂μ) ≤ B*ε^2

def errProductEnvelope (j : ℕ) (u : Fin j → ℝ) : ℝ :=
  let m := 2*(j+1)
  ((j:ℝ)+1)^2 * 2^m * (1 + ∑ i, |u i|^m)

def errProductAllowance (K : ℝ) (p j : ℕ) : ℝ :=
  let m := 2*(j+1)
  ((j:ℝ)+1)^2 * 2^m * (1 + (j:ℝ)*(K*(m:ℝ)^p)^m)

def ErrProductPointwiseStatement : Prop :=
  ∀ (j : ℕ) (u v : Fin j → ℝ) (ε : ℝ), ε ∈ Icc (0:ℝ) 1 →
    (∀ i, |u i - v i| ≤ ε) →
    (∏ i, u i)^2 ≤ errProductEnvelope j u ∧
    ((∏ i, u i) - ∏ i, v i)^2 ≤ errProductEnvelope j u * ε^2

def ErrProductEnvelopeStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (K : ℝ) (p j : ℕ) (u : Fin j → X → ℝ),
    let m := 2*(j+1)
    let D := fun x => errProductEnvelope j (fun i => u i x)
    (∀ i, Integrable (fun x => |u i x|^m) μ ∧ (∫ x, |u i x|^m ∂μ) ≤ (K*(m:ℝ)^p)^m) →
    Integrable D μ ∧ (∫ x, D x ∂μ) ≤ errProductAllowance K p j

def ErrProductArithmeticStatement : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ p j : ℕ, errProductAllowance K p j ≤
    (2:ℝ)^((5 + 2*⌈K⌉₊ + 4*p)*(j+1)^2)

def ErrProductDominationStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (D F G : X → ℝ) (B ε : ℝ),
    Measurable F → Measurable G → Integrable D μ → (∫ x, D x ∂μ) ≤ B →
    (∀ᵐ x ∂μ, (F x)^2 ≤ D x ∧ (F x-G x)^2 ≤ D x * ε^2) →
    errProductSquares μ B ε F G

def ErrProductRestrictionStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (B : ℝ), AEStronglyMeasurable f μ →
    Integrable (fun x => (f x)^2) μ → (∫ x, (f x)^2 ∂μ) ≤ B →
    Integrable f μ ∧ |∫ x, f x ∂μ| ≤ Real.sqrt B ∧
    ∀ E : Set X, MeasurableSet E → (∫ x in E, |f x| ∂μ) ≤ Real.sqrt (B * μ.real E)

def errProductBlocks {T X : Type} [MeasurableSpace X] (μ : Measure X)
    (U : ℕ → T → X → ℝ) (z : T) (h : ℕ → ℕ) (n D : ℕ) : Prop :=
  ∀ i k, i < k → k ≤ n →
    Integrable (chainSuffix U i k z) μ ∧
    |∫ x, chainSuffix U i k z x ∂μ| ≤ (2:ℝ)^(D*(h k-h i)^2)

def ErrProductRecurrenceStatement : Prop :=
  ∀ (T X : Type) [MeasurableSpace X] (μ : Measure X) (U : ℕ → T → X → ℝ)
    (z : T) (n : ℕ), (∀ i k, i < k → k ≤ n → Integrable (chainSuffix U i k z) μ) →
    ∀ k, 0 < k → k ≤ n → chainCoefficient μ U k z =
      -(∑ i ∈ Finset.range k, chainCoefficient μ U i z * (∫ x, chainSuffix U i k z x ∂μ))

def ErrProductBlockSumStatement : Prop :=
  ∀ (h : ℕ → ℕ) (n D : ℕ) (a : ℕ → ℝ) (b : ℕ → ℕ → ℝ),
    StrictMono h → a 0 = 1 →
    (∀ i k, i < k → k ≤ n → |b i k| ≤ (2:ℝ)^(D*(h k-h i)^2)) →
    (∀ k, 0 < k → k ≤ n → a k = -(∑ i ∈ Finset.range k, a i * b i k)) →
    (∑ i ∈ Finset.range (n+1), |a i|) ≤ (2:ℝ)^((D+1)*(h n+1)^2)

def ErrProductCoefficientsStatement : Prop :=
  ∀ (T X : Type) [MeasurableSpace X] (μ : Measure X) (U : ℕ → T → X → ℝ)
    (z : T) (h : ℕ → ℕ) (n D : ℕ), StrictMono h → errProductBlocks μ U z h n D →
    (∑ i ∈ Finset.range (n+1), |chainCoefficient μ U i z|) ≤ (2:ℝ)^((D+1)*(h n+1)^2)

def ErrProductSumSquaresStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (A B ε : ℝ)
    (n : ℕ) (a : ℕ → ℝ) (F G : ℕ → X → ℝ),
    0 ≤ B → (∑ i ∈ Finset.range n, |a i|) ≤ A →
    (∀ i, i < n → errProductSquares μ B ε (F i) (G i)) →
    ∀ r, r ≤ n → errProductSquares μ (A^2*B) ε
      (fun x => ∑ i ∈ Finset.range r, a i * F i x)
      (fun x => ∑ i ∈ Finset.range r, a i * G i x)

def errProductCoupling {T X : Type} [MeasurableSpace X] (μ : Measure X) (K : ℝ)
    (p : ℕ) (ε : ℝ) (U V : ℕ → T → X → ℝ) (z : T) (h : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i k, i < k → k ≤ n → ∃ u v : Fin (h k-h i) → X → ℝ,
    errProductData μ K p (h k-h i) u v ε ∧
    chainSuffix U i k z = (fun x => ∏ l, u l x) ∧
    chainSuffix V i k z = (fun x => ∏ l, v l x)

def ErrProductSuffixesStatement : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ p : ℕ, ∃ C : ℕ,
    ∀ (T X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (U V : ℕ → T → X → ℝ) (z : T) (h : ℕ → ℕ) (n : ℕ) (ε : ℝ),
    StrictMono h → ε ∈ Icc (0:ℝ) 1 → errProductCoupling μ K p ε U V z h n →
    errProductBlocks μ U z h n (4*C) ∧
    ∀ i, i ≤ n → errProductSquares μ ((2:ℝ)^(C*(h n+1)^2)) ε
      (chainSuffix U i n z) (chainSuffix V i n z)

def errProductFrozen {T X : Type} [MeasurableSpace X] (μ : Measure X)
    (U V : ℕ → T → X → ℝ) (z : T) (n r : ℕ) (x : X) : ℝ :=
  ∑ i ∈ Finset.range r, chainCoefficient μ U i z * chainSuffix V i n z x

def ErrProductExpansionStatement : Prop :=
  ∀ (T X : Type) [MeasurableSpace X] (μ : Measure X) (U : ℕ → T → X → ℝ)
    (z : T) (n : ℕ),
    errProductFrozen μ U U z (n+1) (n+1) = recenteredChain μ U n z ∧
    errProductFrozen μ U U z (n+1) (n+2) = centeredListTest μ (recenteredChain μ U n) z

def ErrProductChainStatement : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ p : ℕ, ∃ C : ℕ,
    ∀ (T X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (U V : ℕ → T → X → ℝ) (z : T) (h : ℕ → ℕ) (n : ℕ) (ε : ℝ),
    StrictMono h → ε ∈ Icc (0:ℝ) 1 → errProductCoupling μ K p ε U V z h (n+1) →
    let B := (2:ℝ)^(C*(h (n+1)+1)^2)
    errProductSquares μ B ε (recenteredChain μ U n z)
      (errProductFrozen μ U V z (n+1) (n+1)) ∧
    errProductSquares μ B ε (centeredListTest μ (recenteredChain μ U n) z)
      (errProductFrozen μ U V z (n+1) (n+2))

def ErrProductsDecisionStatement : Prop :=
  JointProductStatement ∧ ErrProductCoefficientsStatement ∧ ErrProductChainStatement ∧
  ErrProductRestrictionStatement

end
end SKSharp
