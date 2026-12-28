module
public import SKUpper.MarkedAdapters.ClockTerminalHessianV5
public import SKUpper.MarkedAdapters.FiniteGaussianFlatNumeratorV4
import all SKUpper.MarkedAdapters.FiniteGaussianFlatNumeratorV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon FRSB
open scoped Classical

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.ClockRetained
open FiniteTerminalGenealogy FiniteCascadeGenealogy
open private spins_referenceRecordV4 from SKUpper.MarkedAdapters.FiniteGaussianFlatNumeratorV4

private theorem featureNumerator_eq_shiftedFiniteV5 {S I J : Type}
    [Fintype S] [Fintype I] [Fintype J] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (K : FiniteStateField S) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (s : ℝ)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (P : Samples S T.asGenealogy → ℝ) (hP : Measurable P) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ σ, |P σ| ≤ C)
    (t : ℝ) :
    finiteCascadeTreeFeatureNumerator V K a L s T B 0 (fun z => P (spins T z.2)) t =
      finiteGaussianSpinNumeratorV4 (fun σ => V σ + t * K σ) a L s T B P := by
  unfold finiteCascadeTreeFeatureNumerator
  rw [← finiteCascadeTreeGaussianReferenceLaw_eq_flat_gaussian L T B 0]
  have hm : Measurable (fun z : FiniteStateField S × Records (FiniteStateField S) S T =>
      P (spins T z.2) * Real.exp (finiteCascadeTreeFeatureLogNumerator V a L s T z.1 K z.2 t)) :=
    (hP.comp ((measurable_spins T).comp measurable_snd)).mul
      (measurable_finiteCascadeTreeFeatureLogNumerator V K a ha L s t T).exp
  rw [integral_map (measurable_finiteCascadeTreeReferenceRootFlatRecord L T B 0).aemeasurable hm.aestronglyMeasurable,
    finiteGaussianSpinNumeratorV4_eq_flat _ a ha L s T B P hP C hC hb]
  apply integral_congr_ae
  exact .of_forall fun z => by
    let y := finiteCascadeTreeReferenceRootFlatRecord L T B 0 z
    change P (spins T y.2) * Real.exp (finiteCascadeTreeFeatureLogNumerator V a L s T y.1 K y.2 t) =
      Real.exp (s * finiteStateGaussianTerminalCascade (fun σ => V σ + t * K σ) a L d y.1 +
        finiteCascadeTreeLogDensity (fun σ => V σ + t * K σ) a L T y.1 y.2) *
        P (terminalSamplesV4 T z.2)
    have hp : spins T y.2 = terminalSamplesV4 T z.2 := by
      unfold y finiteCascadeTreeReferenceRootFlatRecord finiteCascadeTreeReferenceFlatRecord
      exact spins_referenceRecordV4 _ _ _ _ _
    rw [finiteCascadeTreeFeatureLogNumerator_eq_intrinsic,hp]
    exact mul_comm _ _

def finiteReceivingClockNumeratorV5 (D : Trial) (color : Fin 2)
    (R : CascadeRow ((D.N-1)+2)) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) (v : ℝ) : ℝ :=
  let V := rowEnergy R 0 0
  let a := fun j => Paper.parisiCDF R.μ (G.level (j+1))
  let L := fun j => rowGaussianInput R (G.level (j+1)) (G.level j)
  let B := rowBondGaussianInput R
  let Q := finiteProfileLabeledTestV4 D G P
  gaussianHeatFlow (fun t => finiteGaussianSpinNumeratorV4
    (fun σ => V σ + t * sourceProbeFeature D color σ) a L R.s G.tree B Q) v 0

theorem finiteReceivingClockNumerator_varianceV5 (D : Trial) (color : Fin 2)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R)
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) (v : ℝ) (hv : 0 ≤ v) :
    let V := rowEnergy R 0 0
    let K := WithLp.toLp 2 (sourceProbeFeature D color)
    let a := fun j => Paper.parisiCDF R.μ (G.level (j+1))
    let L := fun j => rowGaussianInput R (G.level (j+1)) (G.level j)
    let B := rowBondGaussianInput R
    let F := fun z => finiteProfileLabeledTestV4 D G P (spins G.tree z.2)
    HasDerivWithinAt (finiteReceivingClockNumeratorV5 D color R G P)
      ((1/2:ℝ)*gaussianHeatFlow (finiteCascadeTreeFeatureNumeratorSecond V K a L R.s G.tree B 0 F) v 0)
      (Ici (0:ℝ)) v := by
  intro V K a L B F
  let Q := finiteProfileLabeledTestV4 D G P
  have hP : Measurable P := Measurable.of_discrete
  have hQ : Measurable Q := hP.comp (Measurable.of_eval fun i =>
    measurable_eval G.tree.asGenealogy (genealogySpinAddress G.tree (G.labels i)))
  have hF : Measurable F := hQ.comp ((measurable_spins G.tree).comp measurable_snd)
  obtain ⟨C,hC⟩ := (Set.finite_range fun σ => |P σ|).bddAbove
  have hC0 : 0 ≤ C := (abs_nonneg (P fun _ _ => false)).trans (hC ⟨_,rfl⟩)
  have hCQ (z) : |Q z| ≤ C := hC ⟨_,rfl⟩
  have hCF (z) : |F z| ≤ C := hCQ (spins G.tree z.2)
  have ha (j : ℕ) : 0 ≤ a j := Paper.parisiCDF_nonneg _ _
  have hanti : Antitone a := fun _ _ h => Paper.parisiCDF_monotone _ (G.schedule.1 (Nat.succ_le_succ h))
  have h0 : a 0 ≤ 1 := Paper.parisiCDF_le_one _ _
  have hs : R.s ≤ finiteCascadeTreeRootCoefficient a G.tree :=
    (scalarFloor_cdf_lower hr.2.1 (G.level (G.depth+1)).property.1).trans
      (finiteCascadeTreeRootCoefficient_ge a ha hanti h0 G.tree)
  have hK (σ) : |K σ| ≤ 1 := by
    change |sourceProbeFeature D color σ| ≤ 1
    rw [← Real.sqrt_sq_eq_abs,probeFeature_sqV5,Real.sqrt_one]
  let N := finiteCascadeTreeFeatureNumerator V K a L R.s G.tree B 0 F
  have hN : HeatC2Datum N := heatC2Datum_finiteCascadeTreeFeatureNumerator
    V K a ha hanti h0 L R.s G.tree hs B 0 1 zero_le_one hK F hF C hC0 hCF
  have hExact : finiteReceivingClockNumeratorV5 D color R G P = fun u => gaussianHeatFlow N u 0 := by
    funext u
    change gaussianHeatFlow (fun t => finiteGaussianSpinNumeratorV4
      (fun σ => V σ+t*K σ) a L R.s G.tree B Q) u 0 = gaussianHeatFlow N u 0
    exact congrArg (fun f => gaussianHeatFlow f u 0) (funext fun t =>
      (featureNumerator_eq_shiftedFiniteV5 V K a ha L R.s G.tree B Q hQ C hC0 hCQ t).symm)
  rw [hExact, ← iteratedDeriv_two_finiteCascadeTreeFeatureNumerator
    V K a ha hanti h0 L R.s G.tree hs B 0 1 zero_le_one hK F hF C hC0 hCF]
  rcases hv.eq_or_lt with hv | hv
  · subst v
    simpa only [gaussianHeatFlow_zero] using hasDerivWithinAt_gaussianHeatFlow_variance_zero hN 0
  · exact (hasDerivAt_gaussianHeatFlow_variance hN hv 0).hasDerivWithinAt

theorem finiteReceivingClockNumerator_zero_eq_nativeV5 (D : Trial) (color : Fin 2)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R)
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (hMass : ∀ j < G.depth, (R.μ : Measure Level) (Ioo (G.level (j+1)) (G.level j)) = 0) :
    finiteReceivingClockNumeratorV5 D color R G P 0 = rootNormalizer R * rowTestValue D R G P := by
  unfold finiteReceivingClockNumeratorV5
  rw [gaussianHeatFlow_zero]
  simpa only [zero_mul,add_zero] using
    (rowTestValue_mul_root_eq_finiteGaussianSpinNumeratorV4 D R hr G P hMass).symm

end SKUpper.Marked.ClockRetained
