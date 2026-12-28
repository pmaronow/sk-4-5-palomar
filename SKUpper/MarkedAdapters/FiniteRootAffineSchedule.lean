module
public import SKUpper.MarkedAdapters.FiniteProfileCovarianceAtCutV4
public import FourPapersCommon.FiniteStateGaussianConvolutionCovariance
import FourPapersCommon.FiniteStateGaussianLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set QuantitativePaper FourPapersCommon SpinGlass.AT
open scoped Classical BigOperators

namespace SKUpper.Marked

def finiteRootScheduleInput {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (n j : ℕ) :
    FiniteStateGaussianInput (Fin m ⊕ Edge m) →L[ℝ] FiniteStateField (Configuration m) :=
  if j < n then finiteStateGaussianSumMap (rowGaussianInput R (q (j+1)) (q j)) 0 else
    finiteStateGaussianSumMap 0 (rowBondGaussianInput R)

def finiteRootScheduleMass {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (n j : ℕ) : ℝ :=
  if j < n then Paper.parisiCDF R.μ (q (j+1)) else R.s

private theorem finiteStateSpectralCovariance_zero {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (σ τ : S) : finiteStateSpectralCovariance
      (0 : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) σ τ = 0 := by
  simp [finiteStateSpectralCovariance]

theorem finiteRootScheduleInput_covariance {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (n j : ℕ) (σ τ : Configuration m) :
    finiteStateSpectralCovariance (finiteRootScheduleInput R q n j) σ τ =
      if j < n then finiteStateSpectralCovariance (rowGaussianInput R (q (j+1)) (q j)) σ τ else
        finiteStateSpectralCovariance (rowBondGaussianInput R) σ τ := by
  by_cases h : j < n <;> simp [finiteRootScheduleInput,h,finiteStateSpectralCovariance_sumMap,
    finiteStateSpectralCovariance_zero]

theorem finiteRootSchedule_prefixPotential {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (n p : ℕ) (hp : p ≤ n) :
    finiteStateGaussianTerminalCascade (rowEnergy R 0 0) (finiteRootScheduleMass R q n) (finiteRootScheduleInput R q n) p =
      finiteStateGaussianTerminalCascade (rowEnergy R 0 0) (fun l => Paper.parisiCDF R.μ (q (l+1)))
        (fun l => rowGaussianInput R (q (l+1)) (q l)) p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    let V := rowEnergy R 0 0
    let U := finiteStateGaussianTerminalCascade V (fun l => Paper.parisiCDF R.μ (q (l+1)))
      (fun l => rowGaussianInput R (q (l+1)) (q l)) p
    have hlt : p < n := Nat.lt_of_succ_le hp
    change finiteStateGaussianStep (finiteRootScheduleMass R q n p) (finiteRootScheduleInput R q n p)
      (finiteStateGaussianTerminalCascade V (finiteRootScheduleMass R q n) (finiteRootScheduleInput R q n) p) =
      finiteStateGaussianStep (Paper.parisiCDF R.μ (q (p+1))) (rowGaussianInput R (q (p+1)) (q p)) U
    rw [ih (Nat.le_of_succ_le hp)]
    simp only [finiteRootScheduleMass, ite_eq_left hlt]
    have hm : Measurable U := (finiteStateGaussianTerminalCascade_lipschitz V _
      (fun _ => Paper.parisiCDF_nonneg _ _) _ p).continuous.measurable
    funext H
    refine finiteStateGaussianStep_eq_of_spectral_covariance _ _ ?_ _ _ hm H
    intro σ τ
    rw [finiteRootScheduleInput_covariance, ite_eq_left hlt]

theorem logRootNormalizer_eq_finiteRootSchedule {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (n : ℕ) (hn : q n = 0)
    (hMass : ∀ j < n, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0) :
    Real.log (rootNormalizer R) / R.s =
      finiteStateGaussianTerminalCascade (rowEnergy R 0 0) (finiteRootScheduleMass R q n)
        (finiteRootScheduleInput R q n) (n+1) 0 := by
  rw [logRootNormalizer_eq_finiteGaussianV3 R hr q h0 hq n hn hMass]
  let U := finiteStateGaussianTerminalCascade (rowEnergy R 0 0)
    (fun l => Paper.parisiCDF R.μ (q (l+1))) (fun l => rowGaussianInput R (q (l+1)) (q l)) n
  change finiteStateGaussianStep R.s (rowBondGaussianInput R) U 0 =
    finiteStateGaussianStep (finiteRootScheduleMass R q n n) (finiteRootScheduleInput R q n n)
      (finiteStateGaussianTerminalCascade (rowEnergy R 0 0) (finiteRootScheduleMass R q n)
        (finiteRootScheduleInput R q n) n) 0
  rw [finiteRootSchedule_prefixPotential R q n n le_rfl]
  simp only [finiteRootScheduleMass, lt_self_iff_false, ite_false]
  have hm : Measurable U := (finiteStateGaussianTerminalCascade_lipschitz (rowEnergy R 0 0) _
    (fun _ => Paper.parisiCDF_nonneg _ _) _ n).continuous.measurable
  refine finiteStateGaussianStep_eq_of_spectral_covariance _ _ ?_ _ _ hm _
  intro σ τ
  rw [finiteRootScheduleInput_covariance, ite_eq_right (lt_irrefl n)]

theorem finiteRootSchedule_covariance_affine {fixed : Set Level} (M : RetainedMesh fixed) (l : ℕ)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hd : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (q : ℕ → Level) (hq : Antitone q) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : ℕ) (σ τ : SourceSpin D) :
    let R := fun u => M.row (twoProbeRow D (sourceAxis ζ color u)) l
    finiteStateSpectralCovariance (finiteRootScheduleInput (R t) q n j) σ τ =
      (1-t) * finiteStateSpectralCovariance (finiteRootScheduleInput (R 0) q n j) σ τ +
        t * finiteStateSpectralCovariance (finiteRootScheduleInput (R 1) q n j) σ τ := by
  intro R
  have hR (u : ℝ) := (physicalTrialRowsV4 D K tag hd.2.1 hd.2.2).1 (sourceAxis ζ color u)
  simp only [finiteRootScheduleInput_covariance]
  by_cases hj : j < n
  · simp only [ite_eq_left hj]
    have hc (u : ℝ) (i) : Monotone ((R u).clock i) := ((hR u).2.2.2 i).2.1
    have hle := hq (Nat.le_succ j)
    rw [rowGaussianInput_covariance (R t) (hc t) hle, rowGaussianInput_covariance (R 0) (hc 0) hle,
      rowGaussianInput_covariance (R 1) (hc 1) hle]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [R, RetainedMesh.row]
    rw [sourceAxis_clock_affineV3 D ζ color ht i (q j), sourceAxis_clock_affineV3 D ζ color ht i (q (j+1))]
    ring
  · simp only [ite_eq_right hj]
    rw [rowBondGaussianInput_covarianceV4 (R t) (hR t).2.2.1,
      rowBondGaussianInput_covarianceV4 (R 0) (hR 0).2.2.1,
      rowBondGaussianInput_covarianceV4 (R 1) (hR 1).2.2.1]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [R, RetainedMesh.row]
    rw [sourceAxis_bondVar_affineV3 D ζ color ht e]
    ring

end SKUpper.Marked
