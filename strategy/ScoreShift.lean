module
public import ScorePower

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology ContDiff
namespace SKSharp.Planted
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

namespace Test
variable (T : Test)

lemma euclid_shift (hn : 0 < n) (s : RSBScheme k) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (σ : Configuration n) (z : VectorGaussianSpace n k) :
    posteriorFeatureShift (vectorPosteriorFeatureHessian s β t z)
      (vectorPosteriorFeatureWeight s a) (T.multiplier s β t σ z)
      (vectorPosteriorScoreShift s β t σ z) =
      (n:ℝ) • gradient (T.euclid s β t a σ) z := by
  classical
  have hd (i : vectorPosteriorFeatureIndex k) :
      Differentiable ℝ (vectorEuclideanOverlapScore s β t σ (vectorPosteriorFeatureTime i)) :=
    (boundedJets_vectorEuclideanOverlapScore s β t σ _).1.differentiable (by simp)
  have hv (i : vectorPosteriorFeatureIndex k) : Differentiable ℝ
      (fun y => T.value (vectorProfileAtom s i)
        (vectorEuclideanOverlapScore s β t σ (vectorPosteriorFeatureTime i) y)) :=
    (T.value_jets (boundedJets_vectorEuclideanOverlapScore s β t σ _) _).1.differentiable (by simp)
  unfold euclid
  rw [gradient_finite_sum]
  · have he (i : vectorPosteriorFeatureIndex k) :
        hessianOperator (vectorEuclideanHistoryPotential s β t (vectorPosteriorFeatureTime i)) z
          (vectorEuclideanScoreShift s β t σ (vectorPosteriorFeatureFinTime i) z) =
        (n:ℝ) • gradient (vectorEuclideanOverlapScore s β t σ (vectorPosteriorFeatureTime i)) z :=
      vectorEuclideanOverlapScore_hessian_shift_all hn s β t hβ ht σ (vectorPosteriorFeatureFinTime i) z
    unfold posteriorFeatureShift vectorPosteriorFeatureHessian vectorPosteriorScoreShift multiplier
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gradient_const_mul _ (hv i),T.gradient_value (hd i),he i,smul_comm _ (n:ℝ),mul_smul]
  exact fun i _ => (hv i).const_mul _

lemma euclid_metric (hn : 0 < n) (s : RSBScheme k) (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (ha : a ≤ s.m 1) (σ : Configuration n) (z : VectorGaussianSpace n k) :
    inner ℝ (gradient (T.euclid s β t a σ) z)
      (Ring.inverse (hessianOperator (vectorPosteriorPotential s β t a σ) z)
        (gradient (T.euclid s β t a σ) z)) ≤ T.euclidEnergy s β t a σ z := by
  classical
  have h := vectorPosteriorFeature_inverse_energy_le s β t a ha σ z
    (T.multiplier s β t σ z) (vectorPosteriorScoreShift s β t σ z)
  rw [T.euclid_shift hn s β t a hβ ht σ z] at h
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right] at h
  apply (le_div_iff₀ (show 0 < (n:ℝ)^2 from by positivity)).mpr
  calc
    _ ≤ ∑ i, vectorPosteriorFeatureWeight s a i * T.multiplier s β t σ z i ^ 2 *
        inner ℝ (vectorPosteriorScoreShift s β t σ z i)
          (vectorPosteriorFeatureHessian s β t z i (vectorPosteriorScoreShift s β t σ z i)) := by
      convert h using 1
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (vectorEuclideanScoreShift_energy_le s β t hβ ht σ (vectorPosteriorFeatureFinTime i) z)
      (mul_nonneg (vectorPosteriorFeatureWeight_nonneg s a ha i) (sq_nonneg _))

end Test

end
end SKSharp.Planted
