module
public import SKUpper.MarkedAdapters.SourceFiniteCovarianceV3
public import SKUpper.MarkedAdapters.FiniteProfileRootGaussianV3
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4

@[expose] public section
noncomputable section
open Set
open scoped BigOperators Classical
namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper

theorem rowBondGaussianInput_singleV4 {m : ℕ} (R : CascadeRow m)
    (e : Edge m) (σ : Configuration m) :
    rowBondGaussianInput R (EuclideanSpace.single e 1) σ =
      Real.sqrt (R.bondVar e) * Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2) := by
  rw [rowBondGaussianInput_apply, Finset.sum_eq_single e]
  · simp
  · intro f _ hfe
    simp [hfe]
  · simp

theorem rowBondGaussianInput_covarianceV4 {m : ℕ} (R : CascadeRow m)
    (v : ∀ e, 0 ≤ R.bondVar e) (σ τ : Configuration m) :
    finiteStateSpectralCovariance (rowBondGaussianInput R) σ τ =
      ∑ e : Edge m, R.bondVar e *
        (Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2) *
          (Paper.spinSign (τ e.val.1) * Paper.spinSign (τ e.val.2))) := by
  unfold finiteStateSpectralCovariance
  apply Finset.sum_congr rfl
  intro e _
  simp only [rowBondGaussianInput_singleV4]
  calc
    _ = Real.sqrt (R.bondVar e) ^ 2 * (Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2) *
      (Paper.spinSign (τ e.val.1) * Paper.spinSign (τ e.val.2))) := by ring
    _ = _ := by rw [Real.sq_sqrt (v e)]

def finiteGaussianCovarianceAtCutV4 {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (j l : ℕ) (σ τ : Configuration m) : ℝ :=
  finiteStateSpectralCovariance (rowBondGaussianInput R) σ τ +
    ∑ a ∈ Finset.range l, finiteStateSpectralCovariance
      (rowGaussianInput R (q (j+a+1)) (q (j+a))) σ τ

theorem finiteGaussianCovarianceAtCut_eqV4 {m : ℕ} (R : CascadeRow m) (adm : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (j l : ℕ) (hzero : q (j+l) = 0)
    (σ τ : Configuration m) :
    finiteGaussianCovarianceAtCutV4 R q j l σ τ =
      NumeratorCovariance.rowEnergyCovariance R (q j) σ τ := by
  unfold finiteGaussianCovarianceAtCutV4 NumeratorCovariance.rowEnergyCovariance
  rw [rowBondGaussianInput_covarianceV4 R adm.2.2.1]
  congr 1
  simp_rw [rowGaussianInput_covariance R (fun i => (adm.2.2.2 i).2.1)
    (hq (Nat.le_succ _))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have ht := Finset.sum_range_sub' (fun a => R.clock i (q (j+a))) l
  simp only [Nat.add_zero,hzero,(adm.2.2.2 i).1,sub_zero] at ht
  rw [← mul_assoc, ← ht]
  rfl

theorem finiteGaussianCovarianceAtCut_heatV4 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    (q : ℕ → Level) (hq : Antitone q) (j l : ℕ) (hzero : q (j+l) = 0)
    (σ τ : SourceSpin D) :
    HasDerivWithinAt
      (fun x => finiteGaussianCovarianceAtCutV4 (twoProbeRow D (sourceAxis ζ color x)) q j l σ τ)
      (incidentVariance D * sourcePairTest D color (sourceDefect D) (q j) σ τ)
      (Icc 0 1) (ζ color : ℝ) := by
  apply (NumeratorCovariance.axis_covariance_heat D ζ color (q j) σ τ).congr_of_mem _ (ζ color).property
  intro x _
  exact finiteGaussianCovarianceAtCut_eqV4 _ ((physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 _)
    q hq j l hzero σ τ

end SKUpper.Marked
