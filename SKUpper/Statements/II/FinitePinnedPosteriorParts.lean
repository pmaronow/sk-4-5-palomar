module
public import SKUpper.Definitions.Local.II.FinitePin

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open scoped ENNReal BigOperators ContDiff InnerProductSpace Topology
namespace SKUpper

def FinitePinnedPosteriorLiftedFinitePosteriorStatement : Prop :=
  ∀ (N k : ℕ) (G : FinitePinGrid N k), 0 < N →
  ∀ ε : ℝ, 0 ≤ ε →
    0 < G.rootNormalizer ε ∧ IsProbabilityMeasure (G.markedLaw ε) ∧
    (∀ σ : Configuration N,
      0 < G.pinNormalizer ε σ ∧ IsProbabilityMeasure (G.posterior ε σ) ∧
      ((G.markedLaw ε).restrict {u | u.2 = σ}).map Prod.fst =
        (G.markedLaw ε) {u | u.2 = σ} • G.posterior ε σ ∧
      0 < (G.markedLaw ε) {u | u.2 = σ} ∧
      ContDiff ℝ ∞ (G.potential ε σ) ∧
      (∀ z h, ‖h‖ ^ 2 ≤ directionalHessian (G.potential ε σ) z h) ∧
      (∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n (G.potential ε σ) z‖ ≤ C)) ∧
    (∀ (F : VectorGaussianSpace N k → Configuration N → ℝ),
      BoundedSmoothPinTest F → PinGaugeInvariant F →
      ∀ σ τ : Configuration N,
        (∫ z, F z σ ∂G.posterior ε σ) = ∫ z, F z τ ∂G.posterior ε τ)

def FinitePinnedPosteriorBlockHessianCutoffStatement : Prop :=
  ∀ (N k : ℕ) (G : FinitePinGrid N k), 0 < N →
  (∀ ε : ℝ, 0 ≤ ε →
    ∀ F : VectorGaussianSpace N k → Configuration N → ℝ,
    BoundedSmoothPinTest F →
    (∀ σ : Configuration N,
      variance (fun z => F z σ) (G.posterior ε σ) ≤
        ∫ z, G.inverseEnergy ε σ (fun w => F w σ) z ∂G.posterior ε σ) ∧
    (PinGaugeInvariant F →
      variance (fun z => F z.1 z.2) (G.markedLaw ε) ≤
        ∫ z, G.inverseEnergy ε z.2 (fun w => F w z.2) z.1 ∂G.markedLaw ε)) ∧
  (∀ ε : ℝ, 0 < ε →
    ∀ (σ : Configuration N) (F : VectorGaussianSpace N k → ℝ)
      (z : VectorGaussianSpace N k) (e : Fin (k+2) → Field N),
    gradient F z = (∑ i, G.freeMass i • G.mixedHessian ε i z (e i)) →
    G.inverseEnergy ε σ F z ≤ ∑ i, G.freeMass i *
      inner ℝ (e i) (G.fieldHessian ε i z (e i))) ∧
  (∀ F : ℝ → VectorGaussianSpace N k × Configuration N → ℝ,
    (∀ ε, Measurable (F ε)) →
    (∃ C : ℝ, ∀ ε ∈ Icc 0 1, ∀ z, |F ε z| ≤ C) →
    (∀ z, Tendsto (fun ε => F ε z) (𝓝[>] 0) (𝓝 (F 0 z))) →
    Tendsto (fun ε => ∫ z, F ε z ∂G.markedLaw ε) (𝓝[>] 0)
      (𝓝 (∫ z, F 0 z ∂G.markedLaw 0)))

end SKUpper
