module
public import SKUpper.Statements.I.AffineVarianceConcavity
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
noncomputable section

open Set
open scoped BigOperators

namespace SKUpper

theorem affineVarianceConcavity_of_deps :
    AffineVarianceConcavityLabelledGaussianDerivativesStatement →
    AffineVarianceConcavityPrefixMartingaleOrthogonalityStatement →
    AffineVarianceConcavityNormalizedPosteriorHessianStatement →
    AffineVarianceConcavityCutoffIntegrationByPartsStatement →
    AffineVarianceConcavityEndpointVarianceLimitStatement →
    AffineVarianceConcavityPosteriorCutoffStatement →
    AffineVarianceConcavityStatement := by
  intro hdiff hprefix hpin hibp hcont hcut N J K hN G
  have hweights (i : Fin (K + 2)) : 0 ≤ G.weight i := by
    unfold GaussianVarianceGrid.weight GaussianVarianceGrid.previousMass
    split_ifs with hi
    · rw [hi, sub_zero]
      exact G.oldMass.1.le
    · exact sub_nonneg.mpr (G.monotoneMass (Nat.sub_le _ _))
  have hroot : ConcaveOn ℝ (Icc G.left G.right) G.root := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) (hcont G)
    · rw [interior_Icc]
      exact fun θ hθ => (hdiff G θ hθ).1.differentiableWithinAt
    · rw [interior_Icc]
      exact fun θ hθ => (hdiff G θ hθ).2.1.differentiableWithinAt
    · rw [interior_Icc]
      intro θ hθ
      change deriv (deriv G.root) θ ≤ 0
      rw [(hdiff G θ hθ).2.2, hibp hprefix G θ hθ]
      have hweighted :
          (∑ i : Fin (K + 2), G.weight i * G.singleExpectation θ (fun z σ =>
            (G.energyDerivative θ z σ - G.prefixExpectation θ i z (G.energyDerivative θ)) ^ 2)) ≤
          (1 / 2 : ℝ) * ∑ i : Fin (K + 2),
            G.weight i * G.pairExpectation θ i (G.contrastGradientSq θ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (hweights i)
        have hc := hcut hpin G θ hθ i
        rw [(hprefix G θ hθ i).1] at hc
        linarith
      linarith
  have hn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  simpa [div_eq_inv_mul] using hroot.smul (c := (N : ℝ)⁻¹) hn

end SKUpper
