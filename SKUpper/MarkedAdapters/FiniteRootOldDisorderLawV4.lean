module
public import SKUpper.MarkedAdapters.FiniteProfileRootGaussianV3
public import FourPapersCommon.FiniteCascadeTerminalTranslation
import all SKUpper.MarkedAdapters.FiniteProfileRootGaussianV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace SKUpper.Marked
open QuantitativePaper FourPapersCommon SpinGlass.AT

def finiteOldDisorderStateV4 {m : ℕ} (R : CascadeRow m) (g : Couplings m) :
    FiniteStateField (Configuration m) := rowBondGaussianInput R (WithLp.toLp 2 g)

theorem measurable_finiteOldDisorderStateV4 {m : ℕ} (R : CascadeRow m) :
    Measurable (finiteOldDisorderStateV4 R) :=
  (rowBondGaussianInput R).measurable.comp (WithLp.measurable_toLp 2 _)

theorem rowEnergy_eq_oldStateV4 {m : ℕ} (R : CascadeRow m) (g : Couplings m) :
    rowEnergy R g 0 = fun σ => rowEnergy R 0 0 σ + finiteOldDisorderStateV4 R g σ :=
  funext (rowEnergy_oldDisorder_eq_add R g)

theorem oldDisorderPotentialV4 {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1) (n : ℕ) (hn : q n = 0)
    (hMass : ∀ j < n, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0) (g : Couplings m) :
    rowPotential R g 0 0 = finiteStateGaussianTerminalCascade (rowEnergy R 0 0)
      (fun j => Paper.parisiCDF R.μ (q (j+1))) (fun j => rowGaussianInput R (q (j+1)) (q j))
      n (finiteOldDisorderStateV4 R g) := by
  rw [← hn, rowPotential_finiteGaussian_of_openMassZeroV3 R hr g q h0 hq n hMass,
      rowEnergy_eq_oldStateV4, finiteStateGaussianTerminalCascade_terminal_add]
  simp

theorem finiteProfile_oldDisorderRootLawV4 {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1) (n : ℕ) (hn : q n = 0)
    (hMass : ∀ j < n, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0) :
    (rowRoot R).map (finiteOldDisorderStateV4 R) =
      finiteStateGaussianStepLaw R.s (rowBondGaussianInput R)
        (finiteStateGaussianTerminalCascade (rowEnergy R 0 0)
          (fun j => Paper.parisiCDF R.μ (q (j+1))) (fun j => rowGaussianInput R (q (j+1)) (q j)) n) 0 := by
  let F := finiteStateGaussianTerminalCascade (rowEnergy R 0 0)
    (fun j => Paper.parisiCDF R.μ (q (j+1))) (fun j => rowGaussianInput R (q (j+1)) (q j)) n
  have hF : Measurable F := (finiteStateGaussianTerminalCascade_lipschitz _ _
    (fun _ => Paper.parisiCDF_nonneg _ _) _ n).continuous.measurable
  have hd : (couplingLaw m).map (finiteOldDisorderStateV4 R) = finiteStateGaussianRawKernel (rowBondGaussianInput R) 0 := by
    have hC : couplingLaw m = (stdGaussian (FiniteStateGaussianInput (Edge m))).map WithLp.ofLp :=
      (stdGaussian_map_ofLp (I := Edge m)).symm
    rw [hC, Measure.map_map (measurable_finiteOldDisorderStateV4 R)
      (WithLp.measurable_ofLp 2 _),finiteStateGaussianRawKernel_apply]
    apply congrArg (fun f => (stdGaussian (FiniteStateGaussianInput (Edge m))).map f)
    funext z
    simp [finiteOldDisorderStateV4]
  change ((couplingLaw m).tilted (fun g => R.s * rowPotential R g 0 0)).map _ =
    (finiteStateGaussianRawKernel (rowBondGaussianInput R) 0).tilted (fun H => R.s * F H)
  rw [← hd,OverlapPaper.tilted_map_eq _ _ (measurable_finiteOldDisorderStateV4 R) _ (hF.const_mul _)]
  congr 2
  funext g
  rw [oldDisorderPotentialV4 R hr q hq h0 n hn hMass g]

end SKUpper.Marked
