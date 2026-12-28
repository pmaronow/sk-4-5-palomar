module
public import SKUpper.MarkedAdapters.FiniteProfileNativeCellsV3
public import SKUpper.MarkedAdapters.NativeTerminalForkV3
public import FourPapersCommon.FiniteCascadeTreeDensity
import all SKUpper.MarkedAdapters.NativeTerminalForkV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open QuantitativePaper FourPapersCommon FiniteTerminalGenealogy SpinGlass.AT

open private fixedRowEdge_eq fixedRowEdge_markov from SKUpper.MarkedAdapters.NativeTerminalForkV3

def finiteProfileField {m : ℕ} (x : Fin m → ℝ) : FiniteStateField (Configuration m) :=
  rowGaussianEnergy m (WithLp.toLp 2 x)

private theorem measurable_finiteProfileField (m : ℕ) : Measurable (@finiteProfileField m) :=
  (rowGaussianEnergy m).continuous.measurable.comp (WithLp.measurable_toLp 2 _)

private theorem rowGibbs_finiteProfileV3 {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) :
    rowGibbs R g x = finiteStateGibbsKernel (rowEnergy R g 0) (finiteProfileField x) := by
  rw [finiteStateGibbsKernel_apply]
  have hE (σ : Configuration m) : rowEnergy R g x σ = rowEnergy R g 0 σ + finiteProfileField x σ := by
    simp [rowEnergy, finiteProfileField, add_comm]
  simp only [rowGibbs, gtStateGibbs, gtStatePartition, hE, add_comm]

theorem finiteProfile_stepV3 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (j : ℕ)
    (hMass : ∀ i ≤ j, (R.μ : Measure Level) (Set.Ioo (q (i+1)) (q i)) = 0)
    (x : Fin m → ℝ) :
    (edgeEndpoint R g (q (j+1)) (q j) x).map finiteProfileField =
      finiteStateGaussianCascadeKernel
        (fun l => Paper.parisiCDF R.μ (q (l+1))) (fun l => rowGaussianInput R (q (l+1)) (q l))
        (gtStateLogPartition (rowEnergy R g 0)) j (finiteProfileField x) := by
  let V := rowEnergy R g 0
  let a := fun l => Paper.parisiCDF R.μ (q (l+1))
  let L := fun l => rowGaussianInput R (q (l+1)) (q l)
  let F := fun l => finiteStateGaussianTerminalCascade V a L l
  let tilt : FiniteStateField (Configuration m) → FiniteStateField (Configuration m) → ℝ≥0∞ :=
    fun Y Z => ENNReal.ofReal (Real.exp (a j * (F j Z - F (j+1) Y)))
  have ha (l : ℕ) : 0 ≤ a l := Paper.parisiCDF_nonneg _ _
  have hTilt : Measurable (Function.uncurry tilt) := by
    have hf (l : ℕ) : Measurable (F l) := (finiteStateGaussianTerminalCascade_lipschitz V a ha L l).continuous.measurable
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((hf j).comp measurable_snd).sub ((hf (j+1)).comp measurable_fst) |>.const_mul (a j)))
  have hP (l : ℕ) (hl : l ≤ j+1) (y : Fin m → ℝ) :
      rowPotential R g (q l) y = F l (finiteProfileField y) :=
    rowPotential_finiteGaussian_of_openMassZeroV3 R hR g q h0 hq l
      (fun i hi => hMass i (by omega)) y
  rw [edgeEndpoint_finiteGaussian_of_openMassZeroV3 R hR g (hq (Nat.le_succ j)) (hMass j le_rfl),
    finiteStateGaussianCascadeKernel_exp_density V a ha L j, Kernel.withDensity_apply _ hTilt]
  simp_rw [hP j (Nat.le_succ j), hP (j+1) le_rfl]
  change ((_ : Measure (Fin m → ℝ)).withDensity (fun y => tilt (finiteProfileField x) (finiteProfileField y))).map
    finiteProfileField = _
  have hTiltAt : Measurable (tilt (finiteProfileField x)) :=
    hTilt.comp (measurable_const.prodMk measurable_id)
  have hDiag : Measurable (fun z : QuantitativePaper.Field m => x + WithLp.ofLp
      (rowGaussianDiagonal (fun i => (R.clock i (q j) - R.clock i (q (j+1))).toNNReal) z)) :=
    measurable_const.add ((WithLp.measurable_ofLp 2 _).comp
      (rowGaussianDiagonal _).continuous.measurable)
  rw [map_withDensity_pullback _ _ (measurable_finiteProfileField m) _ hTiltAt,
    finiteStateGaussianRawKernel_apply, Measure.map_map (measurable_finiteProfileField m) hDiag]
  congr 2
  funext z
  change rowGaussianEnergy m (WithLp.toLp 2 (x + WithLp.ofLp (rowGaussianDiagonal _ z))) =
    rowGaussianEnergy m (WithLp.toLp 2 x) + L j z
  rw [show WithLp.toLp 2 (x + WithLp.ofLp (rowGaussianDiagonal
      (fun i => (R.clock i (q j) - R.clock i (q (j+1))).toNNReal) z)) =
    WithLp.toLp 2 x + rowGaussianDiagonal
      (fun i => (R.clock i (q j) - R.clock i (q (j+1))).toNNReal) z from rfl, map_add]
  rfl

theorem rowSpinKernel_finiteProfileV3 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (T : FiniteTerminalGenealogy d)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Set.Ioo (q (j+1)) (q j)) = 0)
    (g : Couplings m) (x : Fin m → ℝ) :
    rowSpinKernel R q (fun j => rowFixedEdgeKernelV3 R (q (j+1)) (q j)) T (g,x) =
      finiteCascadeGenealogyKernel (rowEnergy R g 0)
        (fun j => Paper.parisiCDF R.μ (q (j+1))) (fun j => rowGaussianInput R (q (j+1)) (q j))
        T.asGenealogy (finiteProfileField x) := by
  let E := fun j => rowFixedEdgeKernelV3 R (q (j+1)) (q j)
  let L := fun j => rowGaussianInput R (q (j+1)) (q j)
  let a := fun j => Paper.parisiCDF R.μ (q (j+1))
  have hE (j : ℕ) : IsMarkovKernel (E j) :=
    fixedRowEdge_markov R hR _ _ (hq (Nat.le_succ j))
  have ha (j : ℕ) : 0 ≤ a j := Paper.parisiCDF_nonneg _ _
  induction T generalizing x with
  | leaf =>
    rw [rowSpinKernel_leaf, rowGibbsKernel_apply]
    simpa only [asGenealogy, finiteCascadeGenealogyKernel, finiteStateCascadeGibbsKernel,
      finiteStateCascadeFieldKernel, OverlapPaper.sourceKernelLaw, Kernel.comp_id] using rowGibbs_finiteProfileV3 R g x
  | @advance j T ih =>
    let := hE j
    let := rowSpinKernel_markov R q E hE T
    let := isMarkovKernel_finiteCascadeGenealogyKernel (rowEnergy R g 0) a ha L T.asGenealogy
    let := isMarkovKernel_finiteStateGaussianTerminalCascadeKernel (rowEnergy R g 0) a ha L j
    rw [rowSpinKernel_advance R q E hE]
    change (_ ∘ₖ rowFieldEndpointV3 R (q (j+1)) (q j)) (g,x) = (_ ∘ₖ _) _
    ext s hs
    rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs,
      rowFieldEndpointV3_apply R hR _ _ (hq (Nat.le_succ j))]
    have hTag : Measurable (fun y : Fin m → ℝ => (g,y)) := measurable_const.prodMk measurable_id
    rw [lintegral_map ((rowSpinKernel R q E T).measurable_coe hs) hTag,
      ← finiteProfile_stepV3 R hR g q h0 hq j (fun i hi => hMass i (by omega)) x,
      lintegral_map ((finiteCascadeGenealogyKernel (rowEnergy R g 0) a L T.asGenealogy).measurable_coe hs)
        (measurable_finiteProfileField m)]
    apply lintegral_congr
    intro y
    exact congrArg (fun μ => μ s) (ih (fun i hi => hMass i (hi.trans (Nat.lt_succ_self j))) y)
  | fork T U ihT ihU =>
    let := rowSpinKernel_markov R q E hE T
    let := rowSpinKernel_markov R q E hE U
    let := isMarkovKernel_finiteCascadeGenealogyKernel (rowEnergy R g 0) a ha L T.asGenealogy
    let := isMarkovKernel_finiteCascadeGenealogyKernel (rowEnergy R g 0) a ha L U.asGenealogy
    rw [rowSpinKernel_fork R q E hE]
    change (_ ×ₖ _) (g,x) = (_ ×ₖ _) (finiteProfileField x)
    rw [Kernel.prod_apply, Kernel.prod_apply, ihT hMass x, ihU hMass x]

end SKUpper.Marked
