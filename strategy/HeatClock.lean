module
public import HeatContinuity
public import HeatGaussianContraction
public import HeatSecond
public import HeatRate

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon Signed

variable {S I : Type*} {X : Type} [Fintype S] [Fintype I]

structure Clock (d : Cascade S I X) where
  domain : Set ℝ
  isOpen : IsOpen domain
  left : I → X
  right : I → X
  distinct : ∀ i, left i ≠ right i
  feature_eq : ∀ i, d.feature (left i) = d.feature (right i)
  amp : ℕ → I → ℝ → ℝ
  derivative : ℕ → I → ℝ → ℝ
  rate : ℕ → I → ℝ
  hasDeriv : ∀ n i t, t ∈ domain → HasDerivAt (amp n i) (derivative n i t) t
  derivative_continuous : ∀ n i, ContinuousOn (derivative n i) domain
  amp_bound : ∀ n i, ∃ B ≥ 0, ∀ t ∈ domain, |amp n i t| ≤ B
  variance_rate : ∀ n i t, t ∈ domain → derivative n i t * amp n i t = rate n i/2

namespace Clock

variable {d : Cascade S I X} (c : Clock d)

def edge (n : ℕ) (t : ℝ) : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S :=
  coordinateMap (fun i => d.feature (c.left i)) (fun i => c.amp n i t)

theorem edge_bounded (n : ℕ) : ∃ B ≥ 0, ∀ t ∈ c.domain, ‖c.edge n t‖ ≤ B := by
  choose B hB hb using c.amp_bound n
  let L (i : I) : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S :=
    (EuclideanSpace.proj i).smulRight (d.feature (c.left i))
  refine ⟨∑ i, B i*‖L i‖,Finset.sum_nonneg (fun i _ => mul_nonneg (hB i) (norm_nonneg _)),fun t ht => ?_⟩
  change ‖∑ i, c.amp n i t • L i‖ ≤ _
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb i t ht) (norm_nonneg _))

def schedule : Schedule S I where
  domain := c.domain
  edge := c.edge
  edge_continuous := fun n => continuous_coordinateMap _ (fun i t ht =>
    (c.hasDeriv n i t ht).continuousAt.continuousWithinAt)
  edge_bound := c.edge_bounded

abbrev atTime (t : ℝ) : Cascade S I X := c.schedule.cascade d t

def available (n : ℕ) (A : Tree X n) : Prop :=
  ∀ i, c.left i ∉ labels n A ∧ c.right i ∉ labels n A

theorem available_child {n : ℕ} {A : Tree X (n+1)} (hA : c.available (n+1) A)
    {B : Tree X n} (hB : B ∈ A) : c.available n B :=
  fun i => ⟨fun h => (hA i).1 (label_of_child hB h),fun h => (hA i).2 (label_of_child hB h)⟩

@[simp] theorem available_blank (n : ℕ) : c.available n 0 := by
  simp [available]

def halfRate (i : I) (n : ℕ) : ℝ := c.rate n i/2

def pairRate (i : I) (n : ℕ) : Tree X n → ℝ := commonRate (c.left i) (c.right i) (c.halfRate i) n

def pairDerivative (n : ℕ) (u : ℝ) (A : Tree X n) : SumFn (Tree X n) :=
  fun f => ∑ i, weightedPair d.mass (c.left i) (c.right i) n u A (c.pairRate i n) f

theorem pairDerivative_finite (n : ℕ) (u : ℝ) (A : Tree X n) :
    FiniteSum (c.pairDerivative n u A) :=
  finite_combo Finset.univ _ (fun i => finite_weightedPair d.mass (c.left i) (c.right i) n u A (c.pairRate i n))

def edgeDerivative (n : ℕ) (A : Tree X n) : SumFn (Tree X n) :=
  fun f => ∑ i, weightedPair d.mass (c.left i) (c.right i) n (d.mass n) A
    (fun B => c.halfRate i n+c.pairRate i n B) f

theorem edgeDerivative_finite (n : ℕ) (A : Tree X n) : FiniteSum (c.edgeDerivative n A) :=
  finite_combo Finset.univ _ (fun i => finite_weightedPair d.mass (c.left i) (c.right i) n (d.mass n) A _)

theorem edgeDerivative_split (n : ℕ) (A : Tree X n) (f : Tree X n → ℝ) :
    c.edgeDerivative n A f = c.pairDerivative n (d.mass n) A f +
      ∑ i, c.halfRate i n*many d.mass n (d.mass n) [c.left i,c.right i] A f := by
  simp only [edgeDerivative,pairDerivative,weightedPair_add d.mass _ _ n (d.mass n) A
    (fun _ => c.halfRate _ n) (c.pairRate _ n),weightedPair_const]
  rw [Finset.sum_add_distrib,add_comm]

def blankDerivative (n : ℕ) : SumFn (Tree X n) := fun f =>
  ∑ i, choose d.mass (c.right i) n (d.mass n) (twig (c.left i) n)
    (fun B => (c.halfRate i n+c.pairRate i n B)*f B)

theorem blankDerivative_finite (n : ℕ) : FiniteSum (c.blankDerivative n) :=
  finite_combo Finset.univ _ (fun i =>
    (finite_choose d.mass (c.right i) n (d.mass n) (twig (c.left i) n)).compose
      (fun B => .scale _ (.point B)))

theorem edgeDerivative_blank (n : ℕ) (f : Tree X n → ℝ) :
    c.edgeDerivative n 0 f = d.mass n*c.blankDerivative n f := by
  simp only [edgeDerivative,blankDerivative,weightedPair_blank,Finset.mul_sum]

theorem pairDerivative_lift (n : ℕ) (u : ℝ) (A : Tree X (n+1)) (hA : c.available (n+1) A)
    (f : Tree X (n+1) → ℝ) :
    c.pairDerivative (n+1) u A f =
      liftNode (c.edgeDerivative n) (c.blankDerivative n) (d.mass n) A u f := by
  change (∑ i, weightedPair d.mass (c.left i) (c.right i) _ _ _ _ f) =
    liftNode (fun B g => ∑ i, weightedPair d.mass (c.left i) (c.right i) n (d.mass n) B
      (fun V => c.halfRate i n+c.pairRate i n V) g)
      (fun g => ∑ i, choose d.mass (c.right i) n (d.mass n) (twig (c.left i) n)
        (fun V => (c.halfRate i n+c.pairRate i n V)*g V)) (d.mass n) A u f
  rw [liftNode_sum]
  exact Finset.sum_congr rfl fun i _ => weightedPair_successor d.mass (c.left i) (c.right i)
    (c.distinct i) (c.halfRate i) n u A (hA i).1 (hA i).2 f

end Clock
end
end SKSharp.Heat
