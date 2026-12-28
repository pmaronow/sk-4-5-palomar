module
public import ScoreShift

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

lemma energy_int (s : RSBScheme k) (β t a : ℝ) (hq : s.q 1 = 0) (σ : Configuration n) :
    Integrable (T.euclidEnergy s β t a σ) (vectorSpinPosteriorLaw s β t a σ) := by
  let := vectorSpinPosteriorLaw_probability s β t a hq σ
  unfold euclidEnergy
  apply Integrable.div_const
  refine integrable_finsetSum _ fun i _ => ?_
  let E := fun z : VectorGaussianSpace n k =>
    vectorSpinHessianEnergy s β t (k+2-vectorPosteriorFeatureTime i) σ
      (vectorEuclideanStateLinear s β t (vectorPosteriorFeatureTime i) z)
  have hi : Integrable E (vectorSpinPosteriorLaw s β t a σ) := by
    obtain ⟨D,_,hd⟩ := exists_vectorSpinHessianEnergy_bound
      (n := n) s β t (k+2-vectorPosteriorFeatureTime i)
    exact (integrable_const D).mono'
      ((continuous_vectorSpinHessianEnergy s β t _ σ).comp
        (vectorEuclideanStateLinear s β t _).continuous).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hd _ _)
  have hL : BoundedJets (fun z => vectorPosteriorFeatureWeight s a i *
      T.multiplier s β t σ z i ^ 2) := by
    have hu := T.slope_jets (boundedJets_vectorEuclideanOverlapScore s β t σ
      (vectorPosteriorFeatureTime i)) (vectorProfileAtom s i)
    simp only [sq]
    exact (hu.mul hu).const_mul _
  obtain ⟨K,_,hk⟩ := hL.2 0
  exact hi.bdd_mul (c := K) hL.1.continuous.aestronglyMeasurable
    (.of_forall fun z => by simpa only [norm_iteratedFDeriv_zero] using hk z)

theorem finite (hn : 0 < n) (s : RSBScheme k) (β t a : ℝ) (hβ : β ≠ 0)
    (ht : t < 1) (hq : s.q 1 = 0) (ha : a ≤ s.m 1) (c : ℝ) (m : ℕ) :
    let F := fun (σ : Configuration n) z => T.euclid s β t a σ z - c
    variance (fun p => (F p.2 p.1)^(m+1)) (vectorEuclideanJointLaw s β t a) ≤
      ∫ p, (((m:ℝ)+1)*(F p.2 p.1)^m)^2 * T.euclidEnergy s β t a p.2 p.1
        ∂vectorEuclideanJointLaw s β t a :=
  Energy.finitePosteriorPowerVariance s β t a hq ha _ _
    (T.euclid_jets s β t a) (T.energy_int s β t a hq)
    (T.euclid_gauge s β t a) (T.euclid_metric hn s β t a hβ ht ha) c m

end Test

end
end SKSharp.Planted
