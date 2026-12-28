module
public import FourPapersCommon.FiniteStateRankOneResponse
import FourPapersCommon.FiniteStateSameMassResponses
import FourPapersCommon.FiniteTransportSummationFull
import FourPapersCommon.KernelExpectationTripleGrouping
import FourPapersCommon.FiniteStateGaussianConvolutionKernels
import FourPapersCommon.GenericFiniteStateCascadeEndpointContinuity

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal Topology ENNReal ContDiff Classical

namespace SKUpper.Marked

open FourPapersCommon OverlapPaper SpinGlass.AT

section Finite

variable {S I : Type} [Fintype S] [Fintype I]

abbrev ClockGaussianInput := FiniteStateGaussianInput I →L[ℝ] FiniteStateField S

private def splitMass (b : ℕ → ℝ) (j : ℕ) : ℝ := b (j / 3)

private def splitInput (A B : ℕ → ClockGaussianInput (S := S) (I := I)) (j : ℕ) :=
  if j % 3 = 2 then B (j / 3) else A (j / 3)

private def increasing (j : ℕ) : Bool := decide (j % 3 ≠ 0)

private def splitCurrent (A B : ℕ → ClockGaussianInput (S := S) (I := I)) (t : ℝ) (j : ℕ) :
    ClockGaussianInput (S := S) (I := I) :=
  finiteStateScheduleScale (increasing j) t • splitInput A B j

@[simp] private theorem splitMass_zero (b : ℕ → ℝ) (j : ℕ) :
    splitMass b (3 * j) = b j := by simp [splitMass, Nat.mul_comm]

@[simp] private theorem splitMass_one (b : ℕ → ℝ) (j : ℕ) :
    splitMass b (3 * j + 1) = b j := by simp [splitMass, Nat.mul_comm, Nat.add_div]

@[simp] private theorem splitMass_two (b : ℕ → ℝ) (j : ℕ) :
    splitMass b (3 * j + 2) = b j := by simp [splitMass, Nat.mul_comm, Nat.add_div]

@[simp] private theorem splitCurrent_zero (A B : ℕ → ClockGaussianInput (S := S) (I := I))
    (t : ℝ) (j : ℕ) : splitCurrent A B t (3 * j) = Real.sqrt (1 - t) • A j := by
  simp [splitCurrent, finiteStateScheduleScale, splitInput, increasing, Nat.mul_comm]

@[simp] private theorem splitCurrent_one (A B : ℕ → ClockGaussianInput (S := S) (I := I))
    (t : ℝ) (j : ℕ) : splitCurrent A B t (3 * j + 1) = Real.sqrt t • A j := by
  simp [splitCurrent, finiteStateScheduleScale, splitInput, increasing, Nat.mul_comm,
    Nat.add_mod, Nat.add_div]

@[simp] private theorem splitCurrent_two (A B : ℕ → ClockGaussianInput (S := S) (I := I))
    (t : ℝ) (j : ℕ) : splitCurrent A B t (3 * j + 2) = Real.sqrt t • B j := by
  simp [splitCurrent, finiteStateScheduleScale, splitInput, increasing, Nat.mul_comm,
    Nat.add_mod, Nat.add_div]

variable [DecidableEq I]

private theorem covariance_smul (v : ℝ) (A : ClockGaussianInput (S := S) (I := I)) (σ τ : S) :
    finiteStateSpectralCovariance (v • A) σ τ = v ^ 2 * finiteStateSpectralCovariance A σ τ := by
  simp only [finiteStateSpectralCovariance, smul_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [Nonempty S]

private theorem splitCascade_eq (V : S → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (A B L : ℕ → ClockGaussianInput (S := S) (I := I)) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hL : ∀ j σ τ, finiteStateSpectralCovariance (L j) σ τ =
      finiteStateSpectralCovariance (A j) σ τ + t * finiteStateSpectralCovariance (B j) σ τ)
    (n : ℕ) :
    finiteStateGaussianTerminalCascade V (splitMass b) (splitCurrent A B t) (3 * n) =
      finiteStateGaussianTerminalCascade V b L n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let U := finiteStateGaussianTerminalCascade V b L n
    have hU : LipschitzWith 1 U := finiteStateGaussianTerminalCascade_lipschitz V b hb L n
    have hBase (σ τ : S) : finiteStateSpectralCovariance (A n) σ τ =
        finiteStateSpectralCovariance (Real.sqrt t • A n) σ τ +
          finiteStateSpectralCovariance (Real.sqrt (1 - t) • A n) σ τ := by
      rw [covariance_smul, covariance_smul, Real.sq_sqrt ht.1,
        Real.sq_sqrt (sub_nonneg.mpr ht.2)]
      ring
    have hTotal (σ τ : S) : finiteStateSpectralCovariance (L n) σ τ =
        finiteStateSpectralCovariance (Real.sqrt t • B n) σ τ +
          finiteStateSpectralCovariance (A n) σ τ := by
      rw [hL, covariance_smul, Real.sq_sqrt ht.1, add_comm]
    rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega]
    change finiteStateGaussianStep (splitMass b (3 * n + 2)) (splitCurrent A B t (3 * n + 2))
      (finiteStateGaussianStep (splitMass b (3 * n + 1)) (splitCurrent A B t (3 * n + 1))
        (finiteStateGaussianStep (splitMass b (3 * n)) (splitCurrent A B t (3 * n))
          (finiteStateGaussianTerminalCascade V (splitMass b) (splitCurrent A B t) (3 * n)))) =
      finiteStateGaussianStep (b n) (L n) U
    rw [ih, splitMass_zero, splitMass_one, splitMass_two, splitCurrent_zero,
      splitCurrent_one, splitCurrent_two]
    have h := funext (finiteStateGaussianStep_convolution_of_covariance (b n) _ _ _ hBase U hU)
    rw [show finiteStateGaussianTerminalCascade V b L n = U from rfl, h]
    exact funext (finiteStateGaussianStep_convolution_of_covariance _ _ _ _ hTotal U hU)

private theorem splitKernel_eq (V : S → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (A B L : ℕ → ClockGaussianInput (S := S) (I := I)) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hL : ∀ j σ τ, finiteStateSpectralCovariance (L j) σ τ =
      finiteStateSpectralCovariance (A j) σ τ + t * finiteStateSpectralCovariance (B j) σ τ)
    (n : ℕ) :
    tripleGroupedKernel
      (finiteStateGaussianCascadeKernel (splitMass b) (splitCurrent A B t) (gtStateLogPartition V)) n =
      finiteStateGaussianCascadeKernel b L (gtStateLogPartition V) n := by
  let U := finiteStateGaussianTerminalCascade V b L n
  let W := finiteStateGaussianTerminalCascade V (splitMass b) (splitCurrent A B t)
  have hU : LipschitzWith 1 U := finiteStateGaussianTerminalCascade_lipschitz V b hb L n
  have hBase (σ τ : S) : finiteStateSpectralCovariance (A n) σ τ =
      finiteStateSpectralCovariance (Real.sqrt t • A n) σ τ +
        finiteStateSpectralCovariance (Real.sqrt (1 - t) • A n) σ τ := by
    rw [covariance_smul, covariance_smul, Real.sq_sqrt ht.1,
      Real.sq_sqrt (sub_nonneg.mpr ht.2)]
    ring
  have hTotal (σ τ : S) : finiteStateSpectralCovariance (L n) σ τ =
      finiteStateSpectralCovariance (Real.sqrt t • B n) σ τ +
        finiteStateSpectralCovariance (A n) σ τ := by
    rw [hL, covariance_smul, Real.sq_sqrt ht.1, add_comm]
  have h0 : W (3 * n) = U := splitCascade_eq V b hb A B L ht hL n
  have h1 : W (3 * n + 1) = finiteStateGaussianStep (b n) (Real.sqrt (1 - t) • A n) U := by
    change finiteStateGaussianStep (splitMass b (3 * n))
      (splitCurrent A B t (3 * n)) (W (3 * n)) = _
    rw [h0, splitMass_zero, splitCurrent_zero]
  have h2 : W (3 * n + 2) = finiteStateGaussianStep (b n) (A n) U := by
    change finiteStateGaussianStep (splitMass b (3 * n + 1))
      (splitCurrent A B t (3 * n + 1)) (W (3 * n + 1)) = _
    rw [h1, splitMass_one, splitCurrent_one]
    exact funext (finiteStateGaussianStep_convolution_of_covariance _ _ _ _ hBase U hU)
  change ((finiteStateGaussianStepKernel (splitMass b (3 * n))
      (splitCurrent A B t (3 * n)) (W (3 * n))) ∘ₖ
    (finiteStateGaussianStepKernel (splitMass b (3 * n + 1))
      (splitCurrent A B t (3 * n + 1)) (W (3 * n + 1)))) ∘ₖ
    (finiteStateGaussianStepKernel (splitMass b (3 * n + 2))
      (splitCurrent A B t (3 * n + 2)) (W (3 * n + 2))) =
    finiteStateGaussianStepKernel (b n) (L n) U
  rw [h0, h1, h2, splitMass_zero, splitMass_one, splitMass_two, splitCurrent_zero,
    splitCurrent_one, splitCurrent_two,
    finiteStateGaussianStepKernel_convolution_of_covariance _ (hb n) _ _ _ hBase U hU]
  exact finiteStateGaussianStepKernel_convolution_of_covariance _ (hb n) _ _ _ hTotal U hU

private theorem splitPair_eq (V : S → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (A B L : ℕ → ClockGaussianInput (S := S) (I := I)) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hL : ∀ j σ τ, finiteStateSpectralCovariance (L j) σ τ =
      finiteStateSpectralCovariance (A j) σ τ + t * finiteStateSpectralCovariance (B j) σ τ)
    (p q : ℕ) (H K : FiniteStateField S) :
    finiteStateCascadePairMoment V (splitMass b) (splitCurrent A B t) (3 * p) (3 * q) H K K =
      finiteStateCascadePairMoment V b L p q H K K := by
  let W := finiteStateGaussianTerminalCascade V (splitMass b) (splitCurrent A B t)
  let Q := finiteStateGaussianCascadeKernel (splitMass b) (splitCurrent A B t) (gtStateLogPartition V)
  let U := finiteStateGaussianTerminalCascade V b L
  change sourceKernelExpectation (fun j => Q (3 * p + j)) (3 * q)
    (fun y => fderiv ℝ (W (3 * p)) y K * fderiv ℝ (W (3 * p)) y K) H = _
  rw [show W (3 * p) = U p from splitCascade_eq V b hb A B L ht hL p]
  let F := fun y => fderiv ℝ (U p) y K * fderiv ℝ (U p) y K
  have hc := (contDiff_one_finiteStateGaussianTerminalCascade V b hb L p).continuous_fderiv
    (by norm_num)
  have hm : Measurable F := ((hc.clm_apply continuous_const).mul
    (hc.clm_apply continuous_const)).measurable
  have hBound (y : FiniteStateField S) : |F y| ≤ ‖K‖ * ‖K‖ := by
    rw [show |F y| = |fderiv ℝ (U p) y K| * |fderiv ℝ (U p) y K| by simp [F, abs_mul]]
    have h := finiteStateCascadeFirst_abs_le V b hb L p y K
    exact mul_le_mul h h (abs_nonneg _) (norm_nonneg _)
  rw [sourceKernelExpectation_triple_group _
    (fun j => isMarkovKernel_finiteStateGaussianTerminalCascadeKernel V (splitMass b)
      (fun j => hb (j / 3)) (splitCurrent A B t) (3 * p + j)) F hm _ hBound q H]
  change sourceKernelExpectation _ _ F H = sourceKernelExpectation _ _ F H
  congr 2
  funext j
  simp only [tripleGroupedKernel]
  simp_rw [show 3 * p + 3 * j = 3 * (p + j) by omega,
    show 3 * p + (3 * j + 1) = 3 * (p + j) + 1 by omega,
    show 3 * p + (3 * j + 2) = 3 * (p + j) + 2 by omega]
  exact splitKernel_eq V b hb A B L ht hL (p + j)

variable [MeasurableSpace S] [MeasurableSingletonClass S]

omit [DecidableEq I] in
private theorem unitSpin_square_derivative (V : S → ℝ) (b : ℕ → ℝ)
    (hb : ∀ j, 0 ≤ b j) (L : ℕ → ClockGaussianInput (S := S) (I := I)) (n : ℕ)
    (H K : FiniteStateField S) (hK : ∀ σ, K σ * K σ = 1) :
    fderiv ℝ (finiteStateGaussianTerminalCascade V b L n) H
      (finiteStatePointwiseProduct K K) = 1 := by
  let _ := isMarkovKernel_finiteStateCascadeGibbsKernel V b hb L n
  rw [fderiv_finiteStateGaussianTerminalCascade_eq_gibbsMean V b hb L n]
  simp [hK]

def finiteStateClockRankOne (i : I) (K : FiniteStateField S) (v : ℝ) : ClockGaussianInput (S := S) (I := I) :=
  Real.sqrt v • (EuclideanSpace.proj i : FiniteStateGaussianInput I →L[ℝ] ℝ).smulRight K

private theorem splitResponse_rankOne (V : S → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hTop : b 0 = 1) (A L : ℕ → ClockGaussianInput (S := S) (I := I)) (i : I)
    (H K : FiniteStateField S) (hK : ∀ σ, K σ * K σ = 1)
    (d : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hL : ∀ j σ τ, finiteStateSpectralCovariance (L j) σ τ =
      finiteStateSpectralCovariance (A j) σ τ +
        t * finiteStateSpectralCovariance (finiteStateClockRankOne i K (d j)) σ τ)
    (n j : ℕ) (hj : j < n) :
    finiteStateCascadeCovarianceResponse V (splitMass b) (splitCurrent A (fun j => finiteStateClockRankOne i K (d j)) t)
      (3 * j + 2) (3 * n - (3 * j + 2)) H (finiteStateClockRankOne i K (d j)) =
      d j * (1 + ∑ p ∈ Finset.range j, (b (p + 1) - b p) *
        finiteStateCascadePairMoment V b L (p + 1) (n - (p + 1)) H K K) := by
  let B := fun j => finiteStateClockRankOne i K (d j)
  let W := splitCurrent A B t
  have hn : 3 * j + 2 + (3 * n - (3 * j + 2)) = 3 * n := by omega
  change finiteStateCascadeCovarianceResponse V (splitMass b) W (3 * j + 2)
    (3 * n - (3 * j + 2)) H (finiteStateClockRankOne i K (d j)) = _
  rw [finiteStateClockRankOne, finiteStateCascadeCovarianceResponse_rank_one, Real.sq_sqrt (hd j)]
  simp only [pow_two, ← mul_assoc]
  rw [finiteStateCascadeHessian_propagated_pair_decomposition V (splitMass b) (fun j => hb (j / 3)),
    hn, unitSpin_square_derivative V (splitMass b) (fun j => hb (j / 3)) W _ H K hK]
  simp only [splitMass, Nat.zero_div, hTop, sub_self, zero_mul, add_zero]
  rw [sum_threefold_mass_differences b
    (fun p => finiteStateCascadePairMoment V (splitMass b) W p (3 * n - p) H K K) j]
  congr 2
  apply Finset.sum_congr rfl
  intro p hp
  have hpn : p < n := (Finset.mem_range.mp hp).trans hj
  rw [show 3 * n - 3 * (p + 1) = 3 * (n - (p + 1)) by omega]
  rw [splitPair_eq V b hb A B L ht hL]

theorem finiteStateCumulativeClock_derivative
    (V : S → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (hTop : b 0 = 1)
    (A : ℕ → ClockGaussianInput (S := S) (I := I)) (L : ℝ → ℕ → ClockGaussianInput (S := S) (I := I))
    (i : I) (H K : FiniteStateField S) (hK : ∀ σ, K σ * K σ = 1)
    (v : ℕ → ℝ) (hv : Antitone v)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j σ τ, finiteStateSpectralCovariance (L t j) σ τ =
      finiteStateSpectralCovariance (A j) σ τ + t *
        finiteStateSpectralCovariance (finiteStateClockRankOne i K (v j - v (j + 1))) σ τ)
    (n : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 1) :
    let P p := finiteStateCascadePairMoment V b (L t) (p + 1) (n - (p + 1)) H K K
    HasDerivWithinAt (fun u => finiteStateGaussianTerminalCascade V b (L u) n H)
      ((v 0 - v n - ∑ p ∈ Finset.range n, (b p - b (p + 1)) * P p * (v (p + 1) - v n)) / 2)
      (Icc 0 1) t := by
  dsimp only
  let d (j : ℕ) := v j - v (j + 1)
  let B (j : ℕ) := finiteStateClockRankOne i K (d j)
  let u (p : ℕ) := (b (p + 1) - b p) *
    finiteStateCascadePairMoment V b (L t) (p + 1) (n - (p + 1)) H K K
  have hd (j : ℕ) : 0 ≤ d j := sub_nonneg.mpr (hv (Nat.le_succ j))
  have ht' := Ioo_subset_Icc_self ht
  have h := hasDerivAt_finiteStateGaussianScheduledTerminal_time V (splitMass b)
    (fun j => hb (j / 3)) (splitInput A B) increasing (3 * n) t ht H
  rw [finiteStateGaussianScheduledTerminal_time_threefold V (splitMass b) (fun j => hb (j / 3))
    (splitInput A B) increasing n
    (fun j _ => by simp [increasing, Nat.mul_comm, Nat.add_mod])
    (fun j _ => by simp)
    (fun j _ => by simp [splitInput, Nat.mul_comm, Nat.add_mod, Nat.add_div]) t ht H] at h
  have hInput (j : ℕ) : splitInput A B (3 * j + 2) = B j := by
    simp [splitInput, Nat.mul_comm, Nat.add_mod, Nat.add_div]
  simp_rw [hInput] at h
  have e (j : ℕ) (hj : j ∈ Finset.range n) :
      finiteStateCascadeCovarianceResponse V (splitMass b) (splitCurrent A B t)
        (3 * j + 2) (3 * n - (3 * j + 2)) H (B j) =
        d j * (1 + ∑ p ∈ Finset.range j, u p) :=
    splitResponse_rankOne V b hb hTop A (L t) i H K hK d hd ht' (hL t ht') n j
      (Finset.mem_range.mp hj)
  have hsum := Finset.sum_congr rfl e
  change HasDerivAt _ ((1 / 2 : ℝ) * ∑ j ∈ Finset.range n,
    finiteStateCascadeCovarianceResponse V (splitMass b) (splitCurrent A B t)
      (3 * j + 2) (3 * n - (3 * j + 2)) H (B j)) _ at h
  rw [hsum, show (∑ j ∈ Finset.range n, d j * (1 + ∑ p ∈ Finset.range j, u p)) =
    v 0 - v n + ∑ p ∈ Finset.range n, u p * (v (p + 1) - v n)
    from sum_transport_cell_response v u n] at h
  have hEq (z : ℝ) (hz : z ∈ Icc 0 1) :
      finiteStateGaussianTerminalCascade V b (L z) n H =
        finiteStateGaussianScheduledTerminalCascade V (splitMass b) (splitInput A B)
          increasing (3 * n) z H := by
    rw [finiteStateGaussianScheduledTerminalCascade_eq_current]
    exact (congrFun (splitCascade_eq V b hb A B (L z) hz (hL z hz) n) H).symm
  have hh := h.hasDerivWithinAt.congr (s := Icc (0 : ℝ) 1) hEq (hEq t ht')
  apply hh.congr_deriv
  have hsum' : (∑ p ∈ Finset.range n, u p * (v (p + 1) - v n)) =
      -(∑ p ∈ Finset.range n, (b p - b (p + 1)) *
        finiteStateCascadePairMoment V b (L t) (p + 1) (n - (p + 1)) H K K * (v (p + 1) - v n)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [u]
    ring
  rw [hsum']
  ring

end Finite

private theorem finite_clock_continuous
    {S I : Type} [Fintype S] [Nonempty S] [Fintype I]
    (V : S → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (A B : ℕ → ClockGaussianInput (S := S) (I := I)) (n : ℕ) :
    Continuous (fun p : ℝ × FiniteStateField S => finiteStateGaussianTerminalCascade V
      (splitMass b) (splitCurrent A B p.1) n p.2) := by
  induction n with
  | zero => exact (contDiff_gtStateLogPartition V).continuous.comp continuous_snd
  | succ n ih =>
    let E := ℝ × FiniteStateField S
    let U (p : E) := finiteStateGaussianTerminalCascade V (splitMass b)
      (splitCurrent A B p.1) n
    have hc : Continuous (fun p : E => splitCurrent A B p.1 n) := by
      unfold splitCurrent finiteStateScheduleScale
      split <;> fun_prop
    exact continuous_finiteStateGaussianStep_family (splitMass b n) U
      (ih.comp (continuous_fst.fst.prodMk continuous_snd)) 1
      (fun p => finiteStateGaussianTerminalCascade_lipschitz V (splitMass b) (fun j => hb (j / 3))
        (splitCurrent A B p.1) n)
      _ hc Prod.snd continuous_snd

theorem finiteStateCumulativeClock_continuousOn {S I : Type} [Fintype S] [Nonempty S]
    [Fintype I] [DecidableEq I] (V : S → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (A B : ℕ → ClockGaussianInput (S := S) (I := I)) (L : ℝ → ℕ → ClockGaussianInput (S := S) (I := I))
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j σ τ, finiteStateSpectralCovariance (L t j) σ τ =
      finiteStateSpectralCovariance (A j) σ τ + t * finiteStateSpectralCovariance (B j) σ τ)
    (n : ℕ) (H : FiniteStateField S) :
    ContinuousOn (fun t => finiteStateGaussianTerminalCascade V b (L t) n H) (Icc 0 1) := by
  have h := (finite_clock_continuous V b hb A B (3*n)).comp
    (continuous_id.prodMk (continuous_const (y := H)))
  exact h.continuousOn.congr (fun t ht => (congrFun (splitCascade_eq V b hb A B (L t) ht (hc t ht) n) H).symm)

end SKUpper.Marked
