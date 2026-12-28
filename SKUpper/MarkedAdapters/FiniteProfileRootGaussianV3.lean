module
public import SKUpper.MarkedAdapters.FiniteProfileNativeCellsV3
public import FourPapersCommon.FiniteCascadeTreeFeatureLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Topology

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open QuantitativePaper FourPapersCommon

def rowBondGaussianInput {m : ℕ} (R : CascadeRow m) :
    FiniteStateGaussianInput (Edge m) →L[ℝ] FiniteStateField (Configuration m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => WithLp.toLp 2 (fun σ => ∑ e : Edge m,
        Real.sqrt (R.bondVar e) * g e * Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2))
      map_add' := by
        intro g h
        ext σ
        simp [mul_add,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c g
        ext σ
        simp [Finset.mul_sum,mul_assoc,mul_left_comm] }

@[simp] theorem rowBondGaussianInput_apply {m : ℕ} (R : CascadeRow m)
    (g : FiniteStateGaussianInput (Edge m)) (σ : Configuration m) :
    rowBondGaussianInput R g σ = ∑ e : Edge m,
      Real.sqrt (R.bondVar e) * g e * Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2) := rfl

private theorem rowEnergy_oldDisorder_eq_add {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (σ : Configuration m) : rowEnergy R g 0 σ =
      rowEnergy R 0 0 σ + rowBondGaussianInput R (WithLp.toLp 2 g) σ := by
  simp only [rowEnergy,rowBondGaussianInput_apply,Pi.zero_apply,zero_mul,zero_add,
    Finset.sum_const_zero, add_mul, Finset.sum_add_distrib, mul_zero]
  exact add_comm _ _

theorem logRootNormalizer_eq_finiteGaussianV3 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (d : ℕ) (hd : q d = 0)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Set.Ioo (q (j+1)) (q j)) = 0) :
    Real.log (rootNormalizer R) / R.s = finiteStateGaussianStep R.s (rowBondGaussianInput R)
      (finiteStateGaussianTerminalCascade (rowEnergy R 0 0)
        (fun l => Paper.parisiCDF R.μ (q (l+1))) (fun l => rowGaussianInput R (q (l+1)) (q l)) d) 0 := by
  let A := fun l => rowGaussianInput R (q (l+1)) (q l)
  let mass := fun l => Paper.parisiCDF R.μ (q (l+1))
  let F := finiteStateGaussianTerminalCascade (rowEnergy R 0 0) mass A d
  have hclock (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hMeas : Measurable (fun g : Couplings m => Real.exp (R.s * rowPotential R g 0 0)) := by
    have hInput : Measurable (fun g : Couplings m => (g,(0:Level),(0 : Fin m → ℝ))) :=
      measurable_id.prodMk (measurable_const.prodMk measurable_const)
    exact Real.measurable_exp.comp (((measurable_rowPotential R hclock).comp hInput).const_mul _)
  have hCouplingLaw : couplingLaw m = (stdGaussian (FiniteStateGaussianInput (Edge m))).map WithLp.ofLp :=
    (stdGaussian_map_ofLp (I := Edge m)).symm
  have hPot (g : Couplings m) : rowPotential R g 0 0 = F (rowBondGaussianInput R (WithLp.toLp 2 g)) := by
    rw [← hd, rowPotential_finiteGaussian_of_openMassZeroV3 R hR g q h0 hq d hMass]
    have hShift : rowEnergy R g 0 = fun σ => rowEnergy R 0 0 σ + rowBondGaussianInput R (WithLp.toLp 2 g) σ :=
      funext (rowEnergy_oldDisorder_eq_add R g)
    rw [hShift, finiteStateGaussianTerminalCascade_terminal_add]
    change F (rowGaussianEnergy m (WithLp.toLp 2 (0 : Fin m → ℝ)) + _) = _
    simp
  unfold rootNormalizer
  rw [hCouplingLaw, integral_map (WithLp.measurable_ofLp 2 _).aemeasurable hMeas.aestronglyMeasurable]
  simp_rw [hPot, WithLp.toLp_ofLp]
  simp [finiteStateGaussianStep, OverlapPaper.sourceLogAverage, hR.1.1.ne', F, mass, A]

end SKUpper.Marked
