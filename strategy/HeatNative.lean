module
public import HeatTree
public import FourPapersCommon.FiniteCascadeGenealogy
public import FourPapersCommon.FiniteStateGaussianConvolutionKernels
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon Signed FiniteCascadeGenealogy SpinGlass.AT

inductive MarkedGenealogy (X : Type) : {j : ℕ} → FiniteCascadeGenealogy j → Type
  | leaf (marks : Multiset X) : MarkedGenealogy X (.leaf 0)
  | advance {j : ℕ} {T : FiniteCascadeGenealogy j} (t : MarkedGenealogy X T) : MarkedGenealogy X (.advance T)
  | fork {j : ℕ} {T U : FiniteCascadeGenealogy (j+1)} (t : MarkedGenealogy X T)
      (u : MarkedGenealogy X U) : MarkedGenealogy X (.fork T U)

namespace MarkedGenealogy

variable {X S I : Type} [Fintype S] [Fintype I]

def geometry : {j : ℕ} → {T : FiniteCascadeGenealogy j} → MarkedGenealogy X T → Tree X j
  | _, _, .leaf A => A
  | _, _, .advance t => geometry t ::ₘ 0
  | _, _, .fork t u => geometry t + geometry u

omit [Fintype S] [Fintype I] in
def terminalTest (f : X → S → ℝ) : {j : ℕ} → {T : FiniteCascadeGenealogy j} →
    MarkedGenealogy X T → Samples S T → ℝ
  | _, _, .leaf A, σ => (A.map (fun x => f x σ)).prod
  | _, _, .advance t, σ => terminalTest f t σ
  | _, _, .fork t u, σ => terminalTest f t σ.1 * terminalTest f u σ.2

omit [Fintype I] in
theorem sampleFinite {j : ℕ} (T : FiniteCascadeGenealogy j) : Finite (Samples S T) := by
  induction T with
  | leaf => exact Finite.of_fintype S
  | advance _ ih => exact ih
  | fork T U ihT ihU =>
    let _ : Finite (Samples S T) := ihT
    let _ : Finite (Samples S U) := ihU
    change Finite (Samples S T × Samples S U)
    infer_instance

omit [Fintype S] [Fintype I] in
theorem sampleSingleton [MeasurableSpace S] [MeasurableSingletonClass S]
    {j : ℕ} (T : FiniteCascadeGenealogy j) : MeasurableSingletonClass (Samples S T) := by
  induction T with
  | leaf => exact inferInstanceAs (MeasurableSingletonClass S)
  | advance _ ih => exact ih
  | fork T U ihT ihU =>
    let _ : MeasurableSingletonClass (Samples S T) := ihT
    let _ : MeasurableSingletonClass (Samples S U) := ihU
    change MeasurableSingletonClass (Samples S T × Samples S U)
    infer_instance

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]

abbrev kernel (d : Cascade S I X) {j : ℕ} (T : FiniteCascadeGenealogy j) :
    Kernel (FiniteStateField S) (Samples S T) := finiteCascadeGenealogyKernel d.energy d.mass d.edge T

theorem isMarkov (d : Cascade S I X) {j : ℕ} (T : FiniteCascadeGenealogy j) : IsMarkovKernel (kernel d T) :=
  isMarkovKernel_finiteCascadeGenealogyKernel _ _ (fun j => (d.mass_pos j).le) _ _

theorem test_integrable (d : Cascade S I X) {j : ℕ} {T : FiniteCascadeGenealogy j} (t : MarkedGenealogy X T)
    (H : FiniteStateField S) : Integrable (terminalTest d.observation t) (kernel d T H) := by
  let _ : Finite (Samples S T) := sampleFinite T
  let _ : MeasurableSingletonClass (Samples S T) := sampleSingleton T
  let _ : IsMarkovKernel (kernel d T) := isMarkov d T
  exact Integrable.of_finite

omit [Nonempty S] in
theorem test_measurable (d : Cascade S I X) {j : ℕ} {T : FiniteCascadeGenealogy j} (t : MarkedGenealogy X T) :
    Measurable (terminalTest d.observation t) := by
  let _ : Finite (Samples S T) := sampleFinite T
  let _ : MeasurableSingletonClass (Samples S T) := sampleSingleton T
  exact measurable_of_finite _

private theorem node_add (A B : Multiset X) (U : ℝ) (E : X → ℝ) (v u : ℝ) :
    node U E v u (A+B) = Real.exp (-u*U) * (node U E v u A * node U E v u B) := by
  simp only [node,card_add,Nat.cast_add,map_add,prod_add]
  have he : (u-((A.card:ℝ)+B.card)*v)*U = -u*U+((u-(A.card:ℝ)*v)*U+(u-(B.card:ℝ)*v)*U) := by ring
  rw [he,Real.exp_add,Real.exp_add]
  ring

theorem value_eq_integral (d : Cascade S I X) {j : ℕ} {T : FiniteCascadeGenealogy j} (t : MarkedGenealogy X T)
    (u : ℝ) (hu : j=0 → u=1) (H : FiniteStateField S) :
    d.value j u (geometry t) H = Real.exp (u*d.potential j H) *
      ∫ σ, terminalTest d.observation t σ ∂kernel d T H := by
  induction t generalizing u H with
  | leaf A =>
    have hK : kernel d (.leaf 0) = finiteStateGibbsKernel d.energy := by
      simp only [finiteStateCascadeGibbsKernel,finiteStateCascadeFieldKernel,
        OverlapPaper.sourceKernelLaw,Kernel.comp_id]
    rw [hK]
    change d.value 0 u A H = Real.exp (u*d.potential 0 H) *
      ∫ σ, (A.map (fun x => d.observation x σ)).prod ∂finiteStateGibbsKernel d.energy H
    have _ := isMarkovKernel_finiteStateGibbsKernel d.energy
    rw [d.value_zero,hu rfl,one_mul,integral_fintype Integrable.of_finite,d.exp_terminal,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [measureReal_def,finiteStateGibbsKernel_singleton,ENNReal.toReal_ofReal (gtStateGibbs_nonneg _ _ _),smul_eq_mul]
    unfold gtStateGibbs
    change _ = gtStatePartition d.energy H * _
    field_simp [gtStatePartition_ne_zero d.energy H]
  | @advance j T t ih =>
    let v := d.mass j
    let L := d.edge j
    let U := d.potential j
    let f := terminalTest d.observation t
    let F (Y : FiniteStateField S) := ∫ σ, f σ ∂kernel d T Y
    let Q := finiteStateGaussianCascadeKernel d.mass d.edge (gtStateLogPartition d.energy) j
    let _ := isMarkov d T
    let _ := isMarkovKernel_finiteStateGaussianTerminalCascadeKernel d.energy d.mass
      (fun i => (d.mass_pos i).le) d.edge j
    let _ : Finite (Samples S T) := sampleFinite T
    let _ : MeasurableSingletonClass (Samples S T) := sampleSingleton T
    have hF : Measurable F := (test_measurable d t).stronglyMeasurable.integral_kernel.measurable
    have hv : j=0 → v=1 := fun h => by rw [show v = d.mass j from rfl,h,d.mass_one]
    have he : average L (d.value j v (geometry t)) H = average L (fun Y => Real.exp (v*U Y)*F Y) H :=
      congrArg (fun g => average L g H) (funext (ih v hv))
    have hq : Q H = finiteStateGaussianStepLaw v L U H :=
      finiteStateGaussianStepKernel_apply _ _ _ (d.potential_lipschitz j).continuous.measurable H
    have hnorm : average L (fun Y => Real.exp (v*U Y)) H = Real.exp (v*d.potential (j+1) H) :=
      d.edge_normalizer j H
    change d.value (j+1) u (geometry t ::ₘ 0) H =
      Real.exp (u*d.potential (j+1) H) * ∫ σ, f σ ∂(kernel d T ∘ₖ Q) H
    rw [d.value_succ,node_cons,node_empty]
    change average L (d.value j v (geometry t)) H * Real.exp ((u-v)*d.potential (j+1) H) = _
    rw [he,Kernel.integral_comp Integrable.of_finite,hq,
      integral_finiteStateGaussianStepLaw_gaussian _ _ _ _ (d.potential_lipschitz j).continuous.measurable hF H]
    change _ = _ * (average L (fun Y => Real.exp (v*U Y)*F Y) H / average L (fun Y => Real.exp (v*U Y)) H)
    rw [hnorm,show (u-v)*d.potential (j+1) H = u*d.potential (j+1) H-v*d.potential (j+1) H by ring,Real.exp_sub]
    ring
  | @fork j T U t w iht ihw =>
    let _ := isMarkov d T
    let _ := isMarkov d U
    change d.value (j+1) u (geometry t+geometry w) H =
      Real.exp (u*d.potential (j+1) H) * ∫ p, terminalTest d.observation t p.1 * terminalTest d.observation w p.2
        ∂(kernel d T ×ₖ kernel d U) H
    rw [Kernel.prod_apply,integral_prod_mul,d.value_succ,node_add]
    rw [← d.value_succ,← d.value_succ,iht u hu H,ihw u hu H,neg_mul,Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']

end MarkedGenealogy
end
end SKSharp.Heat
