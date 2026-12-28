module
public import HeatGridShapes
public import HeatNative
public import FourPapersCommon.FiniteStateCascadeZeroInput

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.Cascade
noncomputable section

open Signed FourPapersCommon SpinGlass.AT

variable {S I : Type} {X : Type} [Fintype S] [Fintype I] [Nonempty S]
variable (d : Cascade S I X)

abbrev step (j : ℕ) : Kernel (FiniteStateField S) (FiniteStateField S) :=
  finiteStateGaussianCascadeKernel d.mass d.edge (gtStateLogPartition d.energy) j

instance step_markov (j : ℕ) : IsMarkovKernel (d.step j) :=
  isMarkovKernel_finiteStateGaussianTerminalCascadeKernel _ _ (fun i => (d.mass_pos i).le) _ j

def normalized (j : ℕ) (A : Tree X j) (H : FiniteStateField S) : ℝ :=
  d.value j (d.mass j) A H / Real.exp (d.mass j*d.potential j H)

theorem normalized_continuous (j : ℕ) (A : Tree X j) : Continuous (d.normalized j A) :=
  ((d.value_control j (d.mass j) A (fun h => h ▸ d.mass_one)).1).div
    (Real.continuous_exp.comp ((d.potential_lipschitz j).continuous.const_mul _)) (fun _ => Real.exp_ne_zero _)

theorem normalized_bound (j : ℕ) (A : Tree X j) (H : FiniteStateField S) :
    |d.normalized j A H| ≤ d.bound j A := by
  unfold normalized
  rw [abs_div,abs_of_pos (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  exact (d.value_control j (d.mass j) A (fun h => h ▸ d.mass_one)).2 H

theorem normalized_integrable (j : ℕ) (A : Tree X j) (μ : Measure (FiniteStateField S)) [IsFiniteMeasure μ] :
    Integrable (d.normalized j A) μ := by
  exact (integrable_const (d.bound j A)).mono' (d.normalized_continuous j A).measurable.aestronglyMeasurable
    (.of_forall fun H => by simpa only [Real.norm_eq_abs] using d.normalized_bound j A H)

theorem step_apply (j : ℕ) (H : FiniteStateField S) :
    d.step j H = finiteStateGaussianStepLaw (d.mass j) (d.edge j) (d.potential j) H :=
  finiteStateGaussianStepKernel_apply _ _ _ (d.potential_lipschitz j).continuous.measurable H

theorem integral_step_normalized (j : ℕ) (A : Tree X j) (H : FiniteStateField S) :
    (∫ K, d.normalized j A K ∂d.step j H) =
      average (d.edge j) (d.value j (d.mass j) A) H / Real.exp (d.mass j*d.potential (j+1) H) := by
  rw [d.step_apply,integral_finiteStateGaussianStepLaw_gaussian _ _ _ _ (d.potential_lipschitz j).continuous.measurable
    (d.normalized_continuous j A).measurable H]
  change average (d.edge j) (fun K => Real.exp (d.mass j*d.potential j K)*d.normalized j A K) H /
    average (d.edge j) (fun K => Real.exp (d.mass j*d.potential j K)) H = _
  rw [d.edge_normalizer]
  congr 2
  funext K
  unfold normalized
  rw [←mul_div_assoc]
  exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)

private theorem node_normalize {Y : Type} (U : ℝ) (E : Y → ℝ) (v u : ℝ) (A : Multiset Y) :
    node U E v u A = Real.exp (u*U) * (A.map (fun a => E a / Real.exp (v*U))).prod := by
  induction A using Multiset.induction_on generalizing u with
  | empty => simp only [node_empty,map_zero,prod_zero,mul_one]
  | cons a A ih =>
    rw [node_cons,ih,show (u-v)*U=u*U-v*U by ring,Real.exp_sub,map_cons,prod_cons]
    ring

theorem normalized_succ (j : ℕ) (A : Tree X (j+1)) (H : FiniteStateField S) :
    d.normalized (j+1) A H = (A.map (fun B => ∫ K, d.normalized j B K ∂d.step j H)).prod := by
  unfold normalized
  rw [d.value_succ,node_normalize]
  simp_rw [← d.integral_step_normalized]
  exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)

theorem normalized_pad_one (j : ℕ) (A : Tree X j) (H : FiniteStateField S) :
    d.normalized (j+1) (A ::ₘ 0) H = ∫ K, d.normalized j A K ∂d.step j H := by
  rw [d.normalized_succ,map_cons,map_zero,prod_cons,prod_zero,mul_one]

variable [MeasurableSpace S] [MeasurableSingletonClass S]

theorem normalized_leaf (A : Multiset X) (H : FiniteStateField S) :
    d.normalized 0 A H = ∫ σ, (A.map (fun x => d.observation x σ)).prod ∂finiteStateGibbsKernel d.energy H := by
  have e := MarkedGenealogy.value_eq_integral d (.leaf A) 1 (fun _ => rfl) H
  have hK : MarkedGenealogy.kernel d (.leaf 0) = finiteStateGibbsKernel d.energy := by
    simp only [finiteStateCascadeGibbsKernel,
      finiteStateCascadeFieldKernel,OverlapPaper.sourceKernelLaw,Kernel.comp_id]
  rw [hK] at e
  change d.value 0 1 A H = Real.exp (1*d.potential 0 H) *
    ∫ σ, (A.map (fun x => d.observation x σ)).prod ∂finiteStateGibbsKernel d.energy H at e
  unfold normalized
  rw [d.mass_one,e,one_mul]
  exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)

end
end SKSharp.Heat.Cascade
