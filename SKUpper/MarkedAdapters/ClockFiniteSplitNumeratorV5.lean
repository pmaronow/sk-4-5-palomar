module
public import SKUpper.MarkedAdapters.ClockMovingCellVarianceV5
public import SKUpper.MarkedAdapters.ClockFiniteEntryOnMeshV5
public import FourPapersCommon.FiniteStateGaussianConvolutionCovariance
import all SKUpper.MarkedAdapters.CompensatingClockFiniteEntry
import all SKUpper.MarkedAdapters.ClockVarianceCovariance
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy FiniteCascadeGenealogy
open SpinGlass.AT QuantitativePaper

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.ClockRetained

open private finiteStateClockRankOne_siteCovariance from SKUpper.MarkedAdapters.CompensatingClockFiniteEntry
open private extendedMean_monotone_here sourceDomain_posTime from SKUpper.MarkedAdapters.ClockVarianceCovariance
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

private theorem finiteGaussianSpinNumerator_eq_of_covariance {S I I' J : Type}
    [Fintype S] [Fintype I] [Fintype I'] [Fintype J] [DecidableEq I] [DecidableEq I'] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (L' : ℕ → FiniteStateGaussianInput I' →L[ℝ] FiniteStateField S)
    (hcov : ∀ j σ τ, finiteStateSpectralCovariance (L j) σ τ = finiteStateSpectralCovariance (L' j) σ τ)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (P : Samples S T.asGenealogy → ℝ) :
    finiteGaussianSpinNumeratorV4 V a L s T B P = finiteGaussianSpinNumeratorV4 V a L' s T B P := by
  have hF (j : ℕ) : finiteStateGaussianTerminalCascade V a L j = finiteStateGaussianTerminalCascade V a L' j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext H
      change finiteStateGaussianStep (a j) (L j) (finiteStateGaussianTerminalCascade V a L j) H =
        finiteStateGaussianStep (a j) (L' j) (finiteStateGaussianTerminalCascade V a L' j) H
      rw [ih]
      exact finiteStateGaussianStep_eq_of_spectral_covariance (L j) (L' j) (hcov j) (a j) _
        (finiteStateGaussianTerminalCascade_lipschitz V a ha L' j).continuous.measurable H
  have hQ (j : ℕ) : finiteStateGaussianCascadeKernel a L (gtStateLogPartition V) j =
      finiteStateGaussianCascadeKernel a L' (gtStateLogPartition V) j := by
    ext H E hE
    change finiteStateGaussianStepKernel (a j) (L j) (finiteStateGaussianTerminalCascade V a L j) H E =
      finiteStateGaussianStepKernel (a j) (L' j) (finiteStateGaussianTerminalCascade V a L' j) H E
    rw [hF]
    have hM := (finiteStateGaussianTerminalCascade_lipschitz V a ha L' j).continuous.measurable
    rw [finiteStateGaussianStepKernel_apply _ _ _ hM, finiteStateGaussianStepKernel_apply _ _ _ hM,
      finiteStateGaussianStepLaw_eq_of_spectral_covariance (L j) (L' j) (hcov j)]
  have hG {j : ℕ} (U : FiniteCascadeGenealogy j) :
      finiteCascadeGenealogyKernel V a L U = finiteCascadeGenealogyKernel V a L' U := by
    induction U with
    | leaf j =>
      change finiteStateCascadeGibbsKernel V a L j = finiteStateCascadeGibbsKernel V a L' j
      unfold finiteStateCascadeGibbsKernel finiteStateCascadeFieldKernel
      rw [funext hQ]
    | advance U ih => simp only [finiteCascadeGenealogyKernel,ih,hQ]
    | fork U W ihU ihW => simp only [finiteCascadeGenealogyKernel,ihU,ihW]
  unfold finiteGaussianSpinNumeratorV4
  rw [hF,hG]

def finiteClockSplitFieldMapV5 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (a b : Level) (u : ℝ) :=
  finiteStateGaussianSumMap (rowGaussianInput (compensatingOnlyRow D ζ color 1) a b)
    (finiteStateClockRankOne (probeSite D color) (finiteClockSiteFeature (probeSite D color))
      ((1-u) * (incidentVariance D * (extendedMean D b-extendedMean D a))))

theorem finiteClockSplitFieldMap_applyV5 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (a b : Level) {u : ℝ} (hu : u ≤ 1)
    (z : FiniteStateGaussianInput (Fin ((D.N-1)+2) ⊕ Fin ((D.N-1)+2))) :
    finiteClockSplitFieldMapV5 D ζ color a b u z =
      rowGaussianInput (compensatingOnlyRow D ζ color 1) a b (finiteGaussianLeft z) +
        Real.sqrt (1-u) • finiteStateClockRankOne (probeSite D color) (finiteClockSiteFeature (probeSite D color))
          (incidentVariance D * (extendedMean D b-extendedMean D a)) (finiteGaussianRight z) := by
  simp only [finiteClockSplitFieldMapV5,finiteStateGaussianSumMap_apply,finiteStateClockRankOne,
    Real.sqrt_mul (sub_nonneg.mpr hu),mul_smul,smul_apply]

theorem roundedClockNumerator_eq_splitV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) {k : ℕ} (G : OriginalTree k)
    (P : SourceTest D k) (support : ∀ i < G.depth, Disjoint (range (M.round j))
      (Ioo (G.level (i+1)) (G.level i))) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let R := M.row (compensatingOnlyRow D ζ color u) j
    let a := fun i => Paper.parisiCDF R.μ (G.level (i+1))
    let L := fun i => finiteClockSplitFieldMapV5 D ζ color (G.level (i+1)) (G.level i) u
    rootNormalizer R * rowTestValue D R G P =
      finiteGaussianSpinNumeratorV4 (rowEnergy R 0 0) a L R.s G.tree (rowBondGaussianInput R)
        (finiteProfileLabeledTestV4 D G P) := by
  intro R a L
  have hr := admissible_rounded _ (PartialVarianceDirection.clock.admissible D K tag domain ζ color u) M j
  have hMass (i : ℕ) (hi : i < G.depth) : (R.μ : Measure Level) (Ioo (G.level (i+1)) (G.level i)) = 0 :=
    roundedProfile_zero_openCellV3 M (compensatingOnlyRow D ζ color u) j _ _ (support i hi)
  rw [rowTestValue_mul_root_eq_finiteGaussianSpinNumeratorV4 D R hr G P hMass]
  apply finiteGaussianSpinNumerator_eq_of_covariance _ _ (fun _ => Paper.parisiCDF_nonneg _ _)
  intro i σ τ
  have hq := G.schedule.1 (Nat.le_succ i)
  have hmono := extendedMean_monotone_here D (sourceDomain_posTime domain)
  have hgain : 0 ≤ (1-u)*(incidentVariance D * (extendedMean D (G.level i)-extendedMean D (G.level (i+1)))) :=
    mul_nonneg (sub_nonneg.mpr hu.2) (mul_nonneg (incidentVariance_nonneg D) (sub_nonneg.mpr (hmono hq)))
  change finiteStateSpectralCovariance
      (rowGaussianInput (compensatingOnlyRow D ζ color u) (G.level (i+1)) (G.level i)) σ τ = _
  rw [finiteClockFieldCovariance_affineV5 D K tag domain ζ color hq σ τ hu]
  dsimp only [L,finiteClockSplitFieldMapV5]
  rw [finiteStateSpectralCovariance_sumMap, finiteStateClockRankOne_siteCovariance _ _ hgain]
  all_goals rfl

end SKUpper.Marked.ClockRetained
