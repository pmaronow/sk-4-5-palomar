module
public import ScoreFinite
public import EnergyPosteriorLimit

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

def history (s : RSBScheme k) (β t a : ℝ)
    (p : FiniteHistory (VectorState n) (k+2) × Configuration n) :=
  ∑ i, vectorPosteriorFeatureWeight s a i * T.value (vectorProfileAtom s i)
    (vectorHistoryScore s β t (vectorPosteriorFeatureTime i) p)

def budget (s : RSBScheme k) (β t a : ℝ)
    (p : FiniteHistory (VectorState n) (k+2) × Configuration n) :=
  (∑ i, vectorPosteriorFeatureWeight s a i * (T.slope (vectorProfileAtom s i)
      (vectorHistoryScore s β t (vectorPosteriorFeatureTime i) p))^2 *
    vectorSpinHessianEnergy s β t (k+2-vectorPosteriorFeatureTime i) p.2
      (p.1 (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)))) / (n:ℝ)^2

lemma history_meas (s : RSBScheme k) (β t a : ℝ) : Measurable (T.history (n := n) s β t a) := by
  unfold history value
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul
    (measurable_const.mul (((measurable_vectorHistoryScore s β t _).sub_const _).pow_const _))

lemma budget_meas (s : RSBScheme k) (β t a : ℝ) : Measurable (T.budget (n := n) s β t a) := by
  unfold budget slope
  refine (Finset.measurable_sum _ fun i _ => (measurable_const.mul
    ((measurable_const.mul (measurable_const.mul
      (((measurable_vectorHistoryScore s β t _).sub_const _).pow_const _))).pow_const 2)).mul
        ?_).div_const _
  apply measurable_from_prod_countable_left
  intro σ
  exact ((continuous_vectorSpinHessianEnergy s β t (k+2-vectorPosteriorFeatureTime i) σ).comp
    (continuous_apply (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)))).measurable

lemma history_map (s : RSBScheme k) (β t a : ℝ) (p : VectorGaussianSpace n k × Configuration n) :
    T.history s β t a (vectorEuclideanJointMap s β t p) = T.euclid s β t a p.2 p.1 := by
  simp only [history,euclid,vectorHistoryScore_euclidean]

lemma budget_map (s : RSBScheme k) (β t a : ℝ) (p : VectorGaussianSpace n k × Configuration n) :
    T.budget s β t a (vectorEuclideanJointMap s β t p) = T.euclidEnergy s β t a p.2 p.1 := by
  have he (i : vectorPosteriorFeatureIndex k) : (vectorEuclideanJointMap s β t p).1
      (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)) =
      vectorEuclideanStateLinear s β t (vectorPosteriorFeatureTime i) p.1 :=
    (vectorEuclideanStateLinear_apply s β t _ p.1).symm
  simp only [budget,euclidEnergy,multiplier,vectorHistoryScore_euclidean,he]
  rfl

lemma history_eq (s : RSBScheme k) (β t a : ℝ) (ht : t ≤ 1)
    (ha₀ : 0 ≤ a) (ha : a ≤ s.m 1) (hq : s.q 1 = 0)
    (p : VectorDisorderBrownianSample n × Configuration n) :
    T.history s β t a (vectorFiniteHistory s β t ht (k+2) p.1,p.2) =
      ∫ q, T.value q (vectorFiniteOverlapScore s β t ht q p)
        ∂parisiFreeMeasure (Paper.parisiSchemeMeasure s) a := by
  rw [← vectorProfileFreeMeasure_eq_actual_free s a ha₀ ha hq,
    integral_vectorProfileFreeMeasure s a ha]
  unfold history
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : vectorPosteriorFeatureTime i ≤ k+2 := by
    cases i <;> dsimp [vectorPosteriorFeatureTime] <;> omega
  rw [vectorHistoryScore_finite s β t ht _ hi]
  rfl

lemma budget_eq (s : RSBScheme k) (β t a : ℝ) (ht : t ≤ 1)
    (ha₀ : 0 ≤ a) (ha : a ≤ s.m 1) (hq : s.q 1 = 0)
    (p : VectorDisorderBrownianSample n × Configuration n) :
    T.budget s β t a (vectorFiniteHistory s β t ht (k+2) p.1,p.2) =
      (∫ q, T.slope q (vectorFiniteOverlapScore s β t ht q p)^2 *
        Energy.finiteMarkedEnergy s β t ht q p
        ∂parisiFreeMeasure (Paper.parisiSchemeMeasure s) a) / (n:ℝ)^2 := by
  rw [← vectorProfileFreeMeasure_eq_actual_free s a ha₀ ha hq,
    integral_vectorProfileFreeMeasure s a ha]
  unfold budget
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : vectorPosteriorFeatureTime i ≤ k+2 := by
    cases i <;> dsimp [vectorPosteriorFeatureTime] <;> omega
  have he : (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)).val = vectorPosteriorFeatureTime i := by
    simp only [Fin.ofNat_eq_cast,Fin.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  rw [vectorHistoryScore_finite s β t ht _ hi,← mul_assoc]
  congr 1
  change vectorSpinHessianEnergy s β t (k+2-vectorPosteriorFeatureTime i) p.2
    (vectorFiniteHistory s β t ht (k+2) p.1 (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i))) =
    Energy.finiteMarkedEnergy s β t ht
      ⟨s.q (vectorPosteriorFeatureTime i),s.q_nonneg hi,s.q_le_one hi⟩ p
  unfold vectorFiniteHistory historySample vectorFiniteJointState Energy.finiteMarkedEnergy
  simp only [he]
  rw [vectorFiniteTailGradient_at_node s β t _ hi]
  unfold vectorFiniteTailHessian
  rw [vectorTailRecursion_at_node s β t _ hi]
  rfl

end Test

end
end SKSharp.Planted
