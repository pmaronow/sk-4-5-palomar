module
public import LowerFiniteMeanSquare
public import EnergyPosterior
public import QuantitativePaper.VectorDyadicHessianPassage
public import QuantitativePaper.VectorCovarianceTrace

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass SpinGlass.Targets
open scoped InnerProductSpace Classical ContDiff

namespace SKSharp.LowerMeanSquare
noncomputable section

variable {n k : ℕ}

def stateMeanSquare (s : RSBScheme k) (β t : ℝ) (i : ℕ) (x : VectorState n) : ℝ :=
  ‖vectorMagnetization s β t x.1 (k+2-i) x.2‖^2/(n:ℝ)

def stateMeanSquareEnergy (s : RSBScheme k) (β t : ℝ) (i : ℕ) (x : VectorState n) : ℝ :=
  inner ℝ (vectorMagnetization s β t x.1 (k+2-i) x.2)
    (vectorFieldHessian s β t x.1 (k+2-i) x.2 (vectorMagnetization s β t x.1 (k+2-i) x.2))/(n:ℝ)^2

theorem euclidean_eq_state (s : RSBScheme k) (β t : ℝ) (i : ℕ) (z : VectorGaussianSpace n k) :
    meanSquare s β t i z = stateMeanSquare s β t i (vectorEuclideanStateLinear s β t i z) := rfl

theorem euclideanEnergy_eq_state (s : RSBScheme k) (β t : ℝ) (i : ℕ) (z : VectorGaussianSpace n k) :
    meanSquareEnergy s β t i z =
      stateMeanSquareEnergy s β t i (vectorEuclideanStateLinear s β t i z) := rfl

theorem fieldMean_norm_sq_le (s : RSBScheme k) (β t : ℝ) (i : ℕ) (x : VectorState n) :
    ‖vectorMagnetization s β t x.1 i x.2‖^2 ≤ (n:ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _l : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro l _
      have h := vectorMagnetization_component_bound s β t x.1 i x.2 l
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by simp

theorem stateMeanSquare_bounds (hn : 0 < n) (s : RSBScheme k) (β t : ℝ)
    (i : ℕ) (x : VectorState n) :
    stateMeanSquare s β t i x ∈ Set.Icc (0:ℝ) 1 := by
  unfold stateMeanSquare
  exact ⟨by positivity, (div_le_one₀ (by positivity)).mpr (fieldMean_norm_sq_le s β t _ x)⟩

theorem stateMeanSquareEnergy_abs_le (hn : 0 < n) (s : RSBScheme k) (β t : ℝ)
    (i : ℕ) (x : VectorState n) : |stateMeanSquareEnergy s β t i x| ≤ 1 := by
  unfold stateMeanSquareEnergy
  rw [abs_div, abs_of_nonneg (sq_nonneg (n:ℝ))]
  apply (div_le_one₀ (by positivity)).mpr
  rw [real_inner_comm]
  exact (vectorFieldHessian_quadratic_bound s β t x.1 _ x.2 _).trans
    ((mul_le_mul_of_nonneg_left (fieldMean_norm_sq_le s β t _ x) (by positivity)).trans_eq
      (by ring))

theorem continuous_stateMeanSquare (s : RSBScheme k) (β t : ℝ) (i : ℕ) :
    Continuous (stateMeanSquare (n := n) s β t i) := by
  unfold stateMeanSquare
  have hm : Continuous (fun x : VectorState n => vectorMagnetization s β t x.1 (k+2-i) x.2) :=
    (contDiff_piLp' 2 (fun l =>
      (boundedJets_vectorMagnetization_component s β t (k+2-i) l).1)).continuous
  exact (hm.norm.pow 2).div_const _

theorem continuous_stateMeanSquareEnergy (s : RSBScheme k) (β t : ℝ) (i : ℕ) :
    Continuous (stateMeanSquareEnergy (n := n) s β t i) := by
  unfold stateMeanSquareEnergy
  simp_rw [euclidean_clm_quadratic_eq_sum]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro l _
  apply continuous_finsetSum
  intro j _
  exact ((continuous_vectorFieldHessian_component s β t (k+2-i) j l).mul
    (boundedJets_vectorMagnetization_component s β t (k+2-i) l).1.continuous).mul
    (boundedJets_vectorMagnetization_component s β t (k+2-i) j).1.continuous

private theorem integrable_weightedEnergy (hn : 0 < n) (s : RSBScheme k) (β t a : ℝ)
    (κ : ℝ → ℝ) (hq : s.q 1 = 0) (σ : Configuration n) :
    Integrable (fun z => 4*weightedMeanSquareEnergy (n := n) s β t a κ z)
      (vectorSpinPosteriorLaw s β t a σ) := by
  let : IsProbabilityMeasure (vectorSpinPosteriorLaw s β t a σ) :=
    vectorSpinPosteriorLaw_probability s β t a hq σ
  unfold weightedMeanSquareEnergy
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  refine Integrable.const_mul ?_ _
  rw [show meanSquareEnergy (n := n) s β t (vectorPosteriorFeatureTime i) = fun z =>
    stateMeanSquareEnergy s β t (vectorPosteriorFeatureTime i)
      (vectorEuclideanStateLinear s β t (vectorPosteriorFeatureTime i) z) by rfl]
  refine Integrable.of_bound (((continuous_stateMeanSquareEnergy s β t _).comp
    (vectorEuclideanStateLinear s β t _).continuous).aestronglyMeasurable) 1 (.of_forall fun z => ?_)
  simpa only [Real.norm_eq_abs] using stateMeanSquareEnergy_abs_le hn s β t _
    (vectorEuclideanStateLinear s β t _ z)

theorem finiteMeanSquarePowerVariance (hn : 0 < n) (s : RSBScheme k)
    (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1) (hq : s.q 1 = 0) (ha : a ≤ s.m 1)
    (κ : ℝ → ℝ) (c : ℝ) (m : ℕ) :
    let F := fun z : VectorGaussianSpace n k => weightedMeanSquare s β t a κ z - c
    variance (fun p => (F p.1)^(m+1)) (vectorEuclideanJointLaw s β t a) ≤
      (∫ p, (((m:ℝ)+1)*(F p.1)^m)^2 * (4*weightedMeanSquareEnergy s β t a κ p.1)
        ∂vectorEuclideanJointLaw s β t a) := by
  exact Energy.finitePosteriorPowerVariance s β t a hq ha _ _
    (fun _ => boundedJets_weightedMeanSquare s β t a κ)
    (integrable_weightedEnergy hn s β t a κ hq)
    (fun η _ z => weightedMeanSquare_gauge s β t a κ η z)
    (weightedMeanSquare_inverse_energy_le hn s β t a hβ ht ha κ) c m

end
end SKSharp.LowerMeanSquare
