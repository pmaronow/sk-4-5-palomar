module
public import EnergyMarkedFinite

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology ContDiff
namespace SKSharp.Planted
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

structure Test where
  κ : Paper.Overlap → ℝ
  b : Paper.Overlap → ℝ
  j : ℕ

namespace Test
variable (T : Test)

def value (q : Paper.Overlap) (x : ℝ) := T.κ q * (x - T.b q)^(T.j+1)
def slope (q : Paper.Overlap) (x : ℝ) := T.κ q * (((T.j:ℝ)+1) * (x - T.b q)^T.j)

def size (K B : ℝ) := K * (3/2+B)^(T.j+1)
def lip (K B : ℝ) := K * (((T.j:ℝ)+1) * (3/2+B)^T.j)

lemma value_bound {x K B : ℝ} {q : Paper.Overlap} (hk : |T.κ q| ≤ K)
    (hb : |T.b q| ≤ B) (hx : |x| ≤ 3/2) : |T.value q x| ≤ T.size K B := by
  rw [value,size,abs_mul,abs_pow]
  exact mul_le_mul hk (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add hx hb)) _) (by positivity) ((abs_nonneg _).trans hk)

lemma slope_bound {x K B : ℝ} {q : Paper.Overlap} (hk : |T.κ q| ≤ K)
    (hb : |T.b q| ≤ B) (hx : |x| ≤ 3/2) : |T.slope q x| ≤ T.lip K B := by
  rw [slope,lip,abs_mul,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < (T.j:ℝ)+1)]
  exact mul_le_mul hk (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add hx hb)) _) (by positivity)) (by positivity)
    ((abs_nonneg _).trans hk)

section Jets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

lemma shifted (hf : BoundedJets f) (q : Paper.Overlap) (m : ℕ) :
    BoundedJets (fun x => (f x-T.b q)^m) := by
  have hg : BoundedJets (fun z : E => f z-T.b q) := by
    simpa only [sub_eq_add_neg] using hf.add (boundedJets_const (-T.b q))
  induction m with
  | zero => simpa only [pow_zero] using boundedJets_const (E := E) 1
  | succ m ih => simpa only [pow_succ] using ih.mul hg

lemma value_jets (hf : BoundedJets f) (q : Paper.Overlap) :
    BoundedJets (fun x => T.value q (f x)) := (T.shifted hf q _).const_mul _

lemma slope_jets (hf : BoundedJets f) (q : Paper.Overlap) :
    BoundedJets (fun x => T.slope q (f x)) := ((T.shifted hf q _).const_mul _).const_mul _

end Jets

lemma gradient_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : Differentiable ℝ f) (q : Paper.Overlap) (z : E) :
    gradient (fun x => T.value q (f x)) z = T.slope q (f z) • gradient f z := by
  unfold value
  have h : Differentiable ℝ (fun x => (f x-T.b q)^(T.j+1)) := (hf.sub_const _).pow _
  rw [gradient_const_mul _ h]
  have hd := ((hf z).hasFDerivAt.sub_const (T.b q)).pow (T.j+1)
  rw [gradient,hd.fderiv,map_smul,gradient]
  simp only [add_tsub_cancel_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,slope,mul_smul]

def euclid (s : RSBScheme k) (β t a : ℝ) (σ : Configuration n) (z : VectorGaussianSpace n k) :=
  ∑ i, vectorPosteriorFeatureWeight s a i * T.value (vectorProfileAtom s i)
    (vectorEuclideanOverlapScore s β t σ (vectorPosteriorFeatureTime i) z)

def multiplier (s : RSBScheme k) (β t : ℝ) (σ : Configuration n) (z : VectorGaussianSpace n k)
    (i : vectorPosteriorFeatureIndex k) := T.slope (vectorProfileAtom s i)
      (vectorEuclideanOverlapScore s β t σ (vectorPosteriorFeatureTime i) z)

def euclidEnergy (s : RSBScheme k) (β t a : ℝ) (σ : Configuration n) (z : VectorGaussianSpace n k) :=
  (∑ i, vectorPosteriorFeatureWeight s a i * T.multiplier s β t σ z i ^ 2 *
    vectorSpinHessianEnergy s β t (k+2-vectorPosteriorFeatureTime i) σ
      (vectorEuclideanStateLinear s β t (vectorPosteriorFeatureTime i) z)) / (n:ℝ)^2

lemma euclid_jets (s : RSBScheme k) (β t a : ℝ) (σ : Configuration n) :
    BoundedJets (T.euclid s β t a σ) :=
  boundedJets_finite_sum Finset.univ _ fun _ _ =>
    (T.value_jets (boundedJets_vectorEuclideanOverlapScore s β t σ _) _).const_mul _

lemma euclid_gauge (s : RSBScheme k) (β t a : ℝ) (η σ : Configuration n) (z : VectorGaussianSpace n k) :
    T.euclid s β t a σ (vectorGaussianGauge η z) = T.euclid s β t a (spinGauge η σ) z := by
  simp only [euclid, vectorEuclideanOverlapScore_gauge]

end Test

end
end SKSharp.Planted
