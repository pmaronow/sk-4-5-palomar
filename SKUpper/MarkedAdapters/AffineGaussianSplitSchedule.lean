module
public import SKUpper.MarkedAdapters.FiniteCumulativeClock
public import FourPapersCommon.FiniteStateCovarianceScheduleTrace
import FourPapersCommon.FiniteStateSameMassResponses
import FourPapersCommon.FiniteStateGaussianConvolutionKernels
import all SKUpper.MarkedAdapters.FiniteCumulativeClock
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon OverlapPaper SpinGlass.AT
open scoped BigOperators NNReal Topology Classical

namespace SKUpper.Marked

open private covariance_smul from SKUpper.MarkedAdapters.FiniteCumulativeClock

variable {S I : Type} [Fintype S] [Fintype I] [DecidableEq I] [DecidableEq S] [Nonempty S]
  [MeasurableSpace S] [MeasurableSingletonClass S]

def pairedMass (b : ℕ → ℝ) (j : ℕ) : ℝ := b (j/2)

def pairedInput (A B : ℕ → ClockGaussianInput (S := S) (I := I)) (j : ℕ) :=
  if j % 2 = 0 then A (j/2) else B (j/2)

def pairedIncreasing (j : ℕ) : Bool := decide (j % 2 ≠ 0)

def pairedCurrent (A B : ℕ → ClockGaussianInput (S := S) (I := I)) (t : ℝ) (j : ℕ) :=
  finiteStateScheduleScale (pairedIncreasing j) t • pairedInput A B j

@[simp] private theorem pairedMass_even (b : ℕ → ℝ) (j : ℕ) : pairedMass b (2*j) = b j := by
  simp [pairedMass, Nat.mul_comm]

@[simp] private theorem pairedMass_odd (b : ℕ → ℝ) (j : ℕ) : pairedMass b (2*j+1) = b j := by
  simp [pairedMass, Nat.mul_comm, Nat.add_div]

omit [DecidableEq I] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] in
@[simp] private theorem pairedInput_even (A B : ℕ → ClockGaussianInput (S := S) (I := I)) (j : ℕ) :
    pairedInput A B (2*j) = A j := by simp [pairedInput, Nat.mul_comm]

omit [DecidableEq I] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] in
@[simp] private theorem pairedInput_odd (A B : ℕ → ClockGaussianInput (S := S) (I := I)) (j : ℕ) :
    pairedInput A B (2*j+1) = B j := by simp [pairedInput, Nat.mul_comm, Nat.add_div, Nat.add_mod]

@[simp] private theorem pairedIncreasing_even (j : ℕ) : pairedIncreasing (2*j) = false := by
  simp [pairedIncreasing, Nat.mul_comm]

@[simp] private theorem pairedIncreasing_odd (j : ℕ) : pairedIncreasing (2*j+1) = true := by
  simp [pairedIncreasing, Nat.mul_comm, Nat.add_mod]

@[simp] private theorem pairedCurrent_even (A B : ℕ → ClockGaussianInput (S := S) (I := I)) (t : ℝ) (j : ℕ) :
    pairedCurrent A B t (2*j) = Real.sqrt (1-t) • A j := by simp [pairedCurrent, finiteStateScheduleScale]

@[simp] private theorem pairedCurrent_odd (A B : ℕ → ClockGaussianInput (S := S) (I := I)) (t : ℝ) (j : ℕ) :
    pairedCurrent A B t (2*j+1) = Real.sqrt t • B j := by simp [pairedCurrent, finiteStateScheduleScale]

theorem sum_pairedRange {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    (∑ j ∈ Finset.range (2*n), f j) = ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ac_rfl

omit [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem pairedCovariance_eq (A B L : ℕ → ClockGaussianInput (S := S) (I := I))
    {t : ℝ} (ht : t ∈ Icc 0 1) (hL : ∀ j σ τ, finiteStateSpectralCovariance (L j) σ τ =
      (1-t) * finiteStateSpectralCovariance (A j) σ τ + t * finiteStateSpectralCovariance (B j) σ τ)
    (j : ℕ) (σ τ : S) :
    finiteStateSpectralCovariance (L j) σ τ =
      finiteStateSpectralCovariance (Real.sqrt t • B j) σ τ +
        finiteStateSpectralCovariance (Real.sqrt (1-t) • A j) σ τ := by
  rw [hL,covariance_smul,covariance_smul,Real.sq_sqrt ht.1,Real.sq_sqrt (sub_nonneg.mpr ht.2),add_comm]

theorem affinePairedPotential_eq (V : S → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (A B L : ℕ → ClockGaussianInput (S := S) (I := I)) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hL : ∀ j σ τ, finiteStateSpectralCovariance (L j) σ τ =
      (1-t) * finiteStateSpectralCovariance (A j) σ τ + t * finiteStateSpectralCovariance (B j) σ τ)
    (n : ℕ) :
    finiteStateGaussianTerminalCascade V (pairedMass b) (pairedCurrent A B t) (2*n) =
      finiteStateGaussianTerminalCascade V b L n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let U := finiteStateGaussianTerminalCascade V b L n
    have hU : LipschitzWith 1 U := finiteStateGaussianTerminalCascade_lipschitz V b hb L n
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    change finiteStateGaussianStep (pairedMass b (2*n+1)) (pairedCurrent A B t (2*n+1))
      (finiteStateGaussianStep (pairedMass b (2*n)) (pairedCurrent A B t (2*n))
        (finiteStateGaussianTerminalCascade V (pairedMass b) (pairedCurrent A B t) (2*n))) =
      finiteStateGaussianStep (b n) (L n) U
    rw [ih,pairedMass_odd,pairedMass_even,pairedCurrent_odd,pairedCurrent_even]
    exact funext (finiteStateGaussianStep_convolution_of_covariance _ _ _ _ (pairedCovariance_eq A B L ht hL n) U hU)

private theorem affinePairedKernel_eq (V : S → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (A B L : ℕ → ClockGaussianInput (S := S) (I := I)) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hL : ∀ j σ τ, finiteStateSpectralCovariance (L j) σ τ =
      (1-t) * finiteStateSpectralCovariance (A j) σ τ + t * finiteStateSpectralCovariance (B j) σ τ)
    (n : ℕ) :
    let Q := finiteStateGaussianCascadeKernel (pairedMass b) (pairedCurrent A B t) (gtStateLogPartition V)
    Q (2*n) ∘ₖ Q (2*n+1) = finiteStateGaussianCascadeKernel b L (gtStateLogPartition V) n := by
  intro Q
  let U := finiteStateGaussianTerminalCascade V b L n
  let W := finiteStateGaussianTerminalCascade V (pairedMass b) (pairedCurrent A B t)
  have hU : LipschitzWith 1 U := finiteStateGaussianTerminalCascade_lipschitz V b hb L n
  have h0 : W (2*n) = U := affinePairedPotential_eq V b hb A B L ht hL n
  have h1 : W (2*n+1) = finiteStateGaussianStep (b n) (Real.sqrt (1-t) • A n) U := by
    change finiteStateGaussianStep (pairedMass b (2*n)) (pairedCurrent A B t (2*n)) (W (2*n)) = _
    rw [h0,pairedMass_even,pairedCurrent_even]
  change (finiteStateGaussianStepKernel (pairedMass b (2*n)) (pairedCurrent A B t (2*n)) (W (2*n))) ∘ₖ
      (finiteStateGaussianStepKernel (pairedMass b (2*n+1)) (pairedCurrent A B t (2*n+1)) (W (2*n+1))) =
    finiteStateGaussianStepKernel (b n) (L n) U
  rw [h0,h1,pairedMass_even,pairedMass_odd,pairedCurrent_even,pairedCurrent_odd]
  exact finiteStateGaussianStepKernel_convolution_of_covariance _ (hb n) _ _ _ (pairedCovariance_eq A B L ht hL n) U hU

private theorem sourceKernelLaw_pair_group {E : Type*} [MeasurableSpace E] (Q : ℕ → Kernel E E)
    (hQ : ∀ j, IsMarkovKernel (Q j)) (n : ℕ) :
    sourceKernelLaw (fun j => Q (2*j) ∘ₖ Q (2*j+1)) n = sourceKernelLaw Q (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let _ := isMarkovKernel_sourceKernelLaw Q hQ (2*n)
    let _ := hQ (2*n)
    let _ := hQ (2*n+1)
    rw [sourceKernelLaw,ih,show 2*(n+1) = (2*n+1)+1 by omega,sourceKernelLaw,sourceKernelLaw]
    simp only [Kernel.comp_assoc]

private theorem affinePairedPrefix_eq (V : S → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (A B L : ℕ → ClockGaussianInput (S := S) (I := I)) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hL : ∀ j σ τ, finiteStateSpectralCovariance (L j) σ τ =
      (1-t) * finiteStateSpectralCovariance (A j) σ τ + t * finiteStateSpectralCovariance (B j) σ τ)
    (p n : ℕ) :
    sourceKernelLaw (fun j => finiteStateGaussianCascadeKernel (pairedMass b) (pairedCurrent A B t)
        (gtStateLogPartition V) (2*p+j)) (2*n) =
      sourceKernelLaw (fun j => finiteStateGaussianCascadeKernel b L (gtStateLogPartition V) (p+j)) n := by
  let Q := finiteStateGaussianCascadeKernel (pairedMass b) (pairedCurrent A B t) (gtStateLogPartition V)
  let Q' := fun j => Q (2*p+j)
  change sourceKernelLaw Q' (2*n) = _
  rw [← sourceKernelLaw_pair_group Q' (fun j => isMarkovKernel_finiteStateGaussianTerminalCascadeKernel
    V (pairedMass b) (fun j => hb (j/2)) (pairedCurrent A B t) (2*p+j))]
  congr 1
  funext j
  dsimp only [Q']
  rw [show 2*p+2*j = 2*(p+j) by omega, show 2*p+(2*j+1) = 2*(p+j)+1 by omega]
  exact affinePairedKernel_eq V b hb A B L ht hL (p+j)

theorem affinePairedGibbs_eq (V : S → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (A B L : ℕ → ClockGaussianInput (S := S) (I := I)) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hL : ∀ j σ τ, finiteStateSpectralCovariance (L j) σ τ =
      (1-t) * finiteStateSpectralCovariance (A j) σ τ + t * finiteStateSpectralCovariance (B j) σ τ)
    (n : ℕ) :
    finiteStateCascadeGibbsKernel V (pairedMass b) (pairedCurrent A B t) (2*n) =
      finiteStateCascadeGibbsKernel V b L n := by
  unfold finiteStateCascadeGibbsKernel finiteStateCascadeFieldKernel
  have h := affinePairedPrefix_eq V b hb A B L ht hL 0 n
  simp only [Nat.mul_zero,Nat.zero_add] at h
  rw [h]

theorem affinePairedSplit_eq (V : S → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (A B L : ℕ → ClockGaussianInput (S := S) (I := I)) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hL : ∀ j σ τ, finiteStateSpectralCovariance (L j) σ τ =
      (1-t) * finiteStateSpectralCovariance (A j) σ τ + t * finiteStateSpectralCovariance (B j) σ τ)
    (p n : ℕ) (H : FiniteStateField S) :
    finiteStateCascadeSplitLaw V (pairedMass b) (pairedCurrent A B t) (2*p) (2*n) H =
      finiteStateCascadeSplitLaw V b L p n H := by
  simp only [finiteStateCascadeSplitLaw, affinePairedGibbs_eq V b hb A B L ht hL p,
    affinePairedPrefix_eq V b hb A B L ht hL p n]

end SKUpper.Marked
