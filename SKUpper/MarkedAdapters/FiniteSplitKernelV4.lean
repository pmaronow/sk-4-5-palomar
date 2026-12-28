module
public import FourPapersCommon.FiniteCascadeTerminalTranslation
public import FourPapersCommon.FiniteStateGaussianLaw
import all FourPapersCommon.FiniteCascadeTerminalTranslation

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon OverlapPaper SpinGlass.AT
open scoped Classical
namespace SKUpper.Marked

variable {S I J : Type} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype I] [Fintype J]

def finiteSplitKernelV4 (V : S → ℝ) (a : ℕ → ℝ)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (p k : ℕ) :
    Kernel (FiniteStateField S) (S × S) :=
  (finiteStateCascadeGibbsKernel V a L p ×ₖ finiteStateCascadeGibbsKernel V a L p) ∘ₖ
    sourceKernelLaw (fun j => finiteStateGaussianCascadeKernel a L (gtStateLogPartition V) (p+j)) k

omit [Nonempty S] [MeasurableSingletonClass S] in
theorem finiteSplitKernelV4_apply (V : S → ℝ) (a : ℕ → ℝ)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (p k : ℕ) (H : FiniteStateField S) :
    finiteSplitKernelV4 V a L p k H = finiteStateCascadeSplitLaw V a L p k H := rfl

omit [Nonempty S] [MeasurableSingletonClass S] in
theorem finiteSplitKernelV4_succ (V : S → ℝ) (a : ℕ → ℝ)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (p k : ℕ) :
    finiteSplitKernelV4 V a L p (k+1) = finiteSplitKernelV4 V a L p k ∘ₖ
      finiteStateGaussianCascadeKernel a L (gtStateLogPartition V) (p+k) := by
  simp only [finiteSplitKernelV4,sourceKernelLaw,Kernel.comp_assoc]

theorem finiteSplitKernel_terminal_addV4 (V : S → ℝ) (K : FiniteStateField S)
    (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (p k : ℕ) :
    finiteSplitKernelV4 (fun σ => V σ + K σ) a L p k =
      (finiteSplitKernelV4 V a L p k).comap (fun H => H+K) (by fun_prop) := by
  induction k with
  | zero =>
    simp only [finiteSplitKernelV4,sourceKernelLaw,Kernel.comp_id]
    let _ := isMarkovKernel_finiteStateCascadeGibbsKernel V a ha L p
    rw [finiteStateCascadeGibbsKernel_terminal_add V K a ha L p,Kernel.comap_prod]
  | succ k ih =>
    rw [finiteSplitKernelV4_succ,finiteSplitKernelV4_succ,ih,
      ← Kernel.comp_map _ _ (by fun_prop),
      finiteStateGaussianCascadeKernel_terminal_add V K a ha L (p+k),
      ← FourPapersCommon.comp_comap_initial]

omit [Nonempty S] [MeasurableSingletonClass S] in

theorem finiteSplitKernel_congrV4 (V : S → ℝ) (a b : ℕ → ℝ)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (M : ℕ → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (p k : ℕ)
    (hp : finiteStateCascadeGibbsKernel V a L p = finiteStateCascadeGibbsKernel V b M p)
    (common : ∀ j < k, finiteStateGaussianCascadeKernel a L (gtStateLogPartition V) (p+j) =
                         finiteStateGaussianCascadeKernel b M (gtStateLogPartition V) (p+j)) :
    finiteSplitKernelV4 V a L p k = finiteSplitKernelV4 V b M p k := by
  induction k with
  | zero => simp only [finiteSplitKernelV4,sourceKernelLaw,Kernel.comp_id,hp]
  | succ k ih =>
    rw [finiteSplitKernelV4_succ,finiteSplitKernelV4_succ,
      ih (fun j hj => common j (Nat.lt_succ_of_lt hj)),common k (Nat.lt_succ_self k)]

end SKUpper.Marked
