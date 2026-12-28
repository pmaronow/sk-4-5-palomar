module
public import SKUpper.Definitions.Local.I.GaussianVariance

@[expose] public section
noncomputable section

open MeasureTheory Set QuantitativeFollowup
open scoped BigOperators

namespace SKUpper
open GaussianVarianceGrid

def AffineVarianceConcavityLabelledGaussianDerivativesStatement : Prop :=
  ∀ {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ), θ ∈ Ioo G.left G.right →
    DifferentiableAt ℝ G.root θ ∧ DifferentiableAt ℝ (deriv G.root) θ ∧
    deriv (deriv G.root) θ = G.singleExpectation θ (G.energySecondDerivative θ) +
      ∑ i : Fin (K + 2), G.weight i * G.singleExpectation θ (fun z σ =>
        (G.energyDerivative θ z σ - G.prefixExpectation θ i z (G.energyDerivative θ)) ^ 2)

def AffineVarianceConcavityPrefixMartingaleOrthogonalityStatement : Prop :=
  ∀ {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ), θ ∈ Ioo G.left G.right →
    ∀ i : Fin (K + 2),
      G.pairExpectation θ i (fun σ τ z => (G.contrast θ i σ τ z) ^ 2) =
        2 * G.singleExpectation θ (fun z σ =>
          (G.energyDerivative θ z σ - G.prefixExpectation θ i z (G.energyDerivative θ)) ^ 2) ∧
      G.pairExpectation θ i (G.contrastGradientSq θ i) =
        2 * ∑ k : Fin J, (G.energyCoefficient θ k) ^ 2 *
          (1 - if (G.block k).val < i.val then
            G.singleExpectation θ (fun z _ =>
              (G.prefixExpectation θ i z (fun _ σ => (G.character k).eval σ)) ^ 2)
          else 0)

def AffineVarianceConcavityNormalizedPosteriorHessianStatement : Prop :=
  ∀ {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ), θ ∈ Ioo G.left G.right →
    ∀ (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N),
      let V := G.pinPotential θ i σ τ
      let P := posteriorDensityMeasure V
      let f := G.contrast θ i σ τ
      IsProbabilityMeasure P ∧ ContDiff ℝ 4 V ∧
      (∀ x d : PairDrivers J, ‖d‖ ^ 2 ≤ directionalHessian V x d) ∧
      (∃ A B : ℝ, ∀ x, ‖iteratedFDeriv ℝ 3 V x‖ ≤ A ∧ ‖iteratedFDeriv ℝ 4 V x‖ ≤ B) ∧
      MemLp f 2 P ∧ (∫ z, f z ∂P) = 0

def AffineVarianceConcavityCutoffIntegrationByPartsStatement : Prop :=
  AffineVarianceConcavityPrefixMartingaleOrthogonalityStatement →
  ∀ {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ), θ ∈ Ioo G.left G.right →
    G.singleExpectation θ (G.energySecondDerivative θ) =
      -(1 / 2 : ℝ) * ∑ i : Fin (K + 2),
        G.weight i * G.pairExpectation θ i (G.contrastGradientSq θ i)

def AffineVarianceConcavityPosteriorCutoffStatement : Prop :=
  AffineVarianceConcavityNormalizedPosteriorHessianStatement →
  ∀ {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ), θ ∈ Ioo G.left G.right →
    ∀ i : Fin (K + 2),
      G.pairExpectation θ i (fun σ τ z => (G.contrast θ i σ τ z) ^ 2) ≤
        G.pairExpectation θ i (G.contrastGradientSq θ i)

def AffineVarianceConcavityEndpointVarianceLimitStatement : Prop :=
  ∀ {N J K : ℕ} (G : GaussianVarianceGrid N J K), ContinuousOn G.root (Icc G.left G.right)

end SKUpper
