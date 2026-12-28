module
public import HeatAverage
public import Node
public import FourPapersCommon.GenericFiniteStateCascadeC1

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset
open scoped BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon SpinGlass.AT Signed

variable {S I : Type*} {X : Type} [Fintype S] [Fintype I]

structure Cascade (S I X : Type*) [Fintype S] [Fintype I] where
  energy : S → ℝ
  observation : X → S → ℝ
  mass : ℕ → ℝ
  mass_one : mass 0 = 1
  mass_pos : ∀ n, 0 < mass n
  edge : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S

namespace Cascade

variable (d : Cascade S I X)

abbrev potential := finiteStateGaussianTerminalCascade d.energy d.mass d.edge

def markBound (x : X) : ℝ := ∑ σ, |d.observation x σ|

def bound : (n : ℕ) → Signed.Tree X n → ℝ
  | 0, T => (T.map d.markBound).prod
  | n+1, T => (T.map (bound n)).prod

theorem bound_nonneg (n : ℕ) (T : Signed.Tree X n) : 0 ≤ d.bound n T := by
  induction n with
  | zero =>
    change 0 ≤ (T.map d.markBound).prod
    exact Multiset.prod_nonneg (by
      intro b hb
      obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hb
      exact Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  | succ n ih =>
    change 0 ≤ (T.map (d.bound n)).prod
    exact Multiset.prod_nonneg (by
      intro b hb
      obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hb
      exact ih a)

def value : (n : ℕ) → ℝ → Signed.Tree X n → FiniteStateField S → ℝ
  | 0, _, T, H => ∑ σ, Real.exp (H σ+d.energy σ) * (T.map (fun x => d.observation x σ)).prod
  | n+1, u, T, H => node (d.potential (n+1) H)
      (fun child => average (d.edge n) (value n (d.mass n) child) H) (d.mass n) u T

theorem value_succ (n : ℕ) (u : ℝ) (T : Signed.Tree X (n+1)) (H : FiniteStateField S) :
    d.value (n+1) u T H = node (d.potential (n+1) H)
      (fun child => average (d.edge n) (d.value n (d.mass n) child) H) (d.mass n) u T := rfl

theorem value_zero (u : ℝ) (T : Signed.Tree X 0) (H : FiniteStateField S) :
    d.value 0 u T H = ∑ σ, Real.exp (H σ+d.energy σ) * (T.map (fun x => d.observation x σ)).prod := rfl

variable [Nonempty S]

theorem potential_lipschitz (n : ℕ) : LipschitzWith 1 (d.potential n) :=
  finiteStateGaussianTerminalCascade_lipschitz _ _ (fun n => (d.mass_pos n).le) _ n

theorem potential_contDiff_one (n : ℕ) : ContDiff ℝ 1 (d.potential n) :=
  contDiff_one_finiteStateGaussianTerminalCascade _ _ (fun n => (d.mass_pos n).le) _ n

theorem edge_normalizer (n : ℕ) (H : FiniteStateField S) :
    average (d.edge n) (fun y => Real.exp (d.mass n*d.potential n y)) H =
      Real.exp (d.mass n*d.potential (n+1) H) := by
  let P := stdGaussian (FiniteStateGaussianInput I)
  let F := fun g => d.potential n (H+d.edge n g)
  change (∫ g, Real.exp (d.mass n*F g) ∂P) =
    Real.exp (d.mass n*OverlapPaper.sourceLogAverage P (d.mass n) F)
  have hp := integral_exp_pos (integrable_exp_finiteStateGaussian_lipschitz
    (d.potential n) (d.potential_lipschitz n) (d.edge n) H (d.mass n))
  simp only [OverlapPaper.sourceLogAverage, ite_eq_right (d.mass_pos n).ne']
  rw [mul_div_cancel₀ _ (d.mass_pos n).ne', Real.exp_log hp]

theorem exp_terminal (H : FiniteStateField S) :
    Real.exp (d.potential 0 H) = ∑ σ, Real.exp (H σ+d.energy σ) := by
  change Real.exp (Real.log (gtStatePartition d.energy H)) = _
  rw [Real.exp_log (gtStatePartition_pos _ _)]
  rfl

theorem value_empty (n : ℕ) (u : ℝ) (H : FiniteStateField S) (hu : n = 0 → u = 1) :
    d.value n u 0 H = Real.exp (u*d.potential n H) := by
  cases n with
  | zero => simp only [value_zero, map_zero, prod_zero, mul_one, hu rfl, one_mul, exp_terminal]
  | succ n => rw [value_succ, node_empty]

theorem value_control (n : ℕ) (u : ℝ) (T : Signed.Tree X n) (hu : n = 0 → u = 1) :
    Continuous (d.value n u T) ∧
      ∀ H, |d.value n u T H| ≤ d.bound n T * Real.exp (u*d.potential n H) := by
  induction n generalizing u with
  | zero =>
    simp only [hu rfl, value_zero, one_mul, exp_terminal]
    refine ⟨continuous_finsetSum _ (fun σ _ => ?_),fun H => ?_⟩
    · exact (Real.continuous_exp.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) σ).continuous.add continuous_const)).mul continuous_const
    · rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), mul_comm (d.bound 0 T)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      change |(T.map (fun x => d.observation x σ)).prod| ≤ (T.map d.markBound).prod
      induction T using Multiset.induction_on with
      | empty => simp
      | cons x T ih =>
        simp only [map_cons, prod_cons, abs_mul]
        exact mul_le_mul (Finset.single_le_sum (fun z _ => abs_nonneg (d.observation x z))
          (Finset.mem_univ σ)) ih (abs_nonneg _) (Finset.sum_nonneg fun z _ => abs_nonneg (d.observation x z))
  | succ n ih =>
    let U := d.potential (n+1)
    let E := fun t : Signed.Tree X n => average (d.edge n) (d.value n (d.mass n) t)
    have hB (t : Signed.Tree X n) := ih (d.mass n) t (fun h => by rw [h, d.mass_one])
    have cont (t : Signed.Tree X n) : Continuous (E t) :=
      continuous_average _ (d.potential_lipschitz n) (hB t).1 (d.bound_nonneg n t) (hB t).2
    have edgeBound (t : Signed.Tree X n) (H : FiniteStateField S) :
        |E t H| ≤ d.bound n t * Real.exp (d.mass n*U H) := by
      rw [← d.edge_normalizer n H]
      exact abs_average_le _ (d.potential_lipschitz n) (hB t).1 (hB t).2 H
    change Continuous (fun H => node (U H) (fun t => E t H) (d.mass n) u T) ∧
      ∀ H, |node (U H) (fun t => E t H) (d.mass n) u T| ≤
        (T.map (d.bound n)).prod * Real.exp (u*U H)
    induction T using Multiset.induction_on generalizing u with
    | empty =>
      simp only [node_empty, map_zero, prod_zero, one_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact ⟨Real.continuous_exp.comp ((d.potential_contDiff_one _).continuous.const_mul u),fun _ => le_rfl⟩
    | cons t T ht =>
      simp only [node_cons, map_cons, prod_cons]
      have hi := ht (u-d.mass n) (fun h => by omega)
      refine ⟨(cont t).mul hi.1,fun H => ?_⟩
      rw [abs_mul]
      refine (mul_le_mul (edgeBound t H) (hi.2 H) (abs_nonneg _)
        (mul_nonneg (d.bound_nonneg _ _) (Real.exp_nonneg _))).trans_eq ?_
      rw [show (u-d.mass n)*U H = u*U H - d.mass n*U H by ring, Real.exp_sub]
      field_simp

end Cascade
end
end SKSharp.Heat
