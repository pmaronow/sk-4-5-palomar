module
public import SKUpper.MarkedAdapters.FiniteRootAffineSchedule
import FourPapersCommon.FiniteStateGaussianLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper SpinGlass.AT

namespace SKUpper.Marked

theorem finiteRootSchedule_fieldKernel {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (n j : ℕ) (hj : j < n) :
    finiteStateGaussianCascadeKernel (finiteRootScheduleMass R q n) (finiteRootScheduleInput R q n)
      (gtStateLogPartition (rowEnergy R 0 0)) j =
    finiteStateGaussianCascadeKernel (fun l => Paper.parisiCDF R.μ (q (l+1)))
      (fun l => rowGaussianInput R (q (l+1)) (q l)) (gtStateLogPartition (rowEnergy R 0 0)) j := by
  let V := rowEnergy R 0 0
  let b := fun l => Paper.parisiCDF R.μ (q (l+1))
  let A := fun l => rowGaussianInput R (q (l+1)) (q l)
  let U := finiteStateGaussianTerminalCascade V b A j
  have hm : Measurable U := (finiteStateGaussianTerminalCascade_lipschitz V b
    (fun _ => Paper.parisiCDF_nonneg _ _) A j).continuous.measurable
  change finiteStateGaussianStepKernel (finiteRootScheduleMass R q n j) (finiteRootScheduleInput R q n j)
      (finiteStateGaussianTerminalCascade V (finiteRootScheduleMass R q n) (finiteRootScheduleInput R q n) j) =
    finiteStateGaussianStepKernel (b j) (A j) U
  rw [finiteRootSchedule_prefixPotential R q n j hj.le]
  have hb : finiteRootScheduleMass R q n j = b j := ite_eq_left hj
  rw [hb]
  ext H : 1
  rw [finiteStateGaussianStepKernel_apply _ _ _ hm, finiteStateGaussianStepKernel_apply _ _ _ hm]
  refine finiteStateGaussianStepLaw_eq_of_spectral_covariance _ _ ?_ _ _ _
  intro σ τ
  rw [finiteRootScheduleInput_covariance, ite_eq_left hj]

theorem finiteRootSchedule_oldKernel {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (n : ℕ) :
    finiteStateGaussianCascadeKernel (finiteRootScheduleMass R q n) (finiteRootScheduleInput R q n)
      (gtStateLogPartition (rowEnergy R 0 0)) n =
      finiteStateGaussianStepKernel R.s (rowBondGaussianInput R)
        (finiteStateGaussianTerminalCascade (rowEnergy R 0 0)
          (fun l => Paper.parisiCDF R.μ (q (l+1))) (fun l => rowGaussianInput R (q (l+1)) (q l)) n) := by
  let V := rowEnergy R 0 0
  let b := fun l => Paper.parisiCDF R.μ (q (l+1))
  let A := fun l => rowGaussianInput R (q (l+1)) (q l)
  let U := finiteStateGaussianTerminalCascade V b A n
  have hm : Measurable U := (finiteStateGaussianTerminalCascade_lipschitz V b
    (fun _ => Paper.parisiCDF_nonneg _ _) A n).continuous.measurable
  change finiteStateGaussianStepKernel (finiteRootScheduleMass R q n n) (finiteRootScheduleInput R q n n)
      (finiteStateGaussianTerminalCascade V (finiteRootScheduleMass R q n) (finiteRootScheduleInput R q n) n) =
    finiteStateGaussianStepKernel R.s (rowBondGaussianInput R) U
  rw [finiteRootSchedule_prefixPotential R q n n le_rfl]
  simp only [finiteRootScheduleMass, lt_irrefl, ite_false]
  ext H : 1
  rw [finiteStateGaussianStepKernel_apply _ _ _ hm, finiteStateGaussianStepKernel_apply _ _ _ hm]
  refine finiteStateGaussianStepLaw_eq_of_spectral_covariance _ _ ?_ _ _ _
  intro σ τ
  rw [finiteRootScheduleInput_covariance, ite_eq_right (lt_irrefl n)]

end SKUpper.Marked
