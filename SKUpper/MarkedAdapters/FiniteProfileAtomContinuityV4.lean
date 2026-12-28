module
public import SKUpper.MarkedAdapters.FiniteProfileRegularityV4
public import SKUpper.MarkedAdapters.FiniteGaussianNumeratorContinuityV4
public import SKUpper.MarkedAdapters.SourceFiniteCovarianceV3

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper

private theorem continuous_gaussianMap_of_basisV4 {T I : Type} [TopologicalSpace T] [Fintype I]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : T → FiniteStateGaussianInput I →L[ℝ] E)
    (hL : ∀ i, Continuous (fun t => L t (EuclideanSpace.basisFun I ℝ i))) :
    Continuous L := by
  classical
  let basis := EuclideanSpace.basisFun I ℝ
  have h (t : T) :
      L t = ∑ i, (EuclideanSpace.proj i).smulRight (L t (basis i)) := by
    apply ContinuousLinearMap.ext
    intro z
    rw [sum_apply]
    simp_rw [ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, ← map_smul]
    rw [← map_sum]
    congr 1
    simpa only [basis, EuclideanSpace.basisFun_repr] using (basis.sum_repr z).symm
  have hCont : Continuous (fun t => ∑ i, (EuclideanSpace.proj i).smulRight (L t (basis i))) :=
    continuous_finsetSum _ fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ (FiniteStateGaussianInput I) E (EuclideanSpace.proj i)).continuous.comp
        (hL i)
  exact hCont.congr fun t => (h t).symm

private theorem sourceAxis_clipV4 (ζ : SourceParameters) (color : Fin 2) (x : ℝ) :
    sourceAxis ζ color (sourceParameter x : ℝ) = sourceAxis ζ color x := by
  unfold sourceAxis
  congr 1
  change projIcc 0 1 (by norm_num) (sourceParameter x : ℝ) = sourceParameter x
  exact projIcc_of_mem _ (sourceParameter x).property

private theorem continuous_sourceAxisClockV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (i : Fin ((D.N-1)+2)) (q : Level) :
    Continuous (fun x => (twoProbeRow D (sourceAxis ζ color x)).clock i q) := by
  let u := fun x => (sourceParameter x : ℝ)
  have hu : Continuous u := continuous_subtype_val.comp (continuous_projIcc (h := by norm_num))
  have h (x : ℝ) :
      (twoProbeRow D (sourceAxis ζ color x)).clock i q =
        (1-u x) * (twoProbeRow D (sourceAxis ζ color 0)).clock i q +
          u x * (twoProbeRow D (sourceAxis ζ color 1)).clock i q := by
    rw [← sourceAxis_clipV4 ζ color x]
    exact sourceAxis_clock_affineV3 D ζ color (sourceParameter x).property i q
  exact (((continuous_const.sub hu).mul continuous_const).add (hu.mul continuous_const)).congr
    fun x => (h x).symm

private theorem continuous_sourceAxisBondV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (e : Edge ((D.N-1)+2)) :
    Continuous (fun x => (twoProbeRow D (sourceAxis ζ color x)).bondVar e) := by
  let u := fun x => (sourceParameter x : ℝ)
  have hu : Continuous u := continuous_subtype_val.comp (continuous_projIcc (h := by norm_num))
  have h (x : ℝ) :
      (twoProbeRow D (sourceAxis ζ color x)).bondVar e =
        (1-u x) * (twoProbeRow D (sourceAxis ζ color 0)).bondVar e +
          u x * (twoProbeRow D (sourceAxis ζ color 1)).bondVar e := by
    rw [← sourceAxis_clipV4 ζ color x]
    exact sourceAxis_bondVar_affineV3 D ζ color (sourceParameter x).property e
  exact (((continuous_const.sub hu).mul continuous_const).add (hu.mul continuous_const)).congr
    fun x => (h x).symm

theorem continuous_sourceAxisFieldGaussianMapV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (a b : Level) :
    Continuous (fun x => rowGaussianInput (twoProbeRow D (sourceAxis ζ color x)) a b) := by
  apply continuous_gaussianMap_of_basisV4
  intro j
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro σ
  exact continuous_finsetSum _ fun i _ =>
    (((Real.continuous_sqrt.comp (continuous_subtype_val.comp
      (continuous_real_toNNReal.comp ((continuous_sourceAxisClockV4 D ζ color i b).sub
        (continuous_sourceAxisClockV4 D ζ color i a))))).mul continuous_const).mul continuous_const)

theorem continuous_sourceAxisBondGaussianMapV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2) :
    Continuous (fun x => rowBondGaussianInput (twoProbeRow D (sourceAxis ζ color x))) := by
  apply continuous_gaussianMap_of_basisV4
  intro j
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro σ
  exact continuous_finsetSum _ fun e _ =>
    (((Real.continuous_sqrt.comp (continuous_sourceAxisBondV4 D ζ color e)).mul
      continuous_const).mul continuous_const).mul continuous_const

theorem finiteProfileGaussianAtomValue_continuousV4 (D : Trial) {k : ℕ} (H : HistoryTree k)
    (G : OriginalTree k) (ζ : SourceParameters) (color : Fin 2) (j : ℕ) (σ : Fin k → SourceSpin D) :
    Continuous (finiteProfileGaussianAtomV4 D H G ζ color j σ) := by
  let M := sourceMesh H.original
  let R₀ := M.row (twoProbeRow D (sourceAxis ζ color 0)) j
  let V := rowEnergy R₀ 0 0
  let a := fun i => Paper.parisiCDF R₀.μ (G.level (i+1))
  let A := fun x i => rowGaussianInput (twoProbeRow D (sourceAxis ζ color x)) (G.level (i+1)) (G.level i)
  let B := fun x => rowBondGaussianInput (twoProbeRow D (sourceAxis ζ color x))
  let P := finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ)
  have hP : Measurable P := (show Measurable (sourceSpinAtomV4 D σ) from Measurable.of_discrete).comp
    (Measurable.of_eval fun i => FiniteCascadeGenealogy.measurable_eval G.tree.asGenealogy
      (genealogySpinAddress G.tree (G.labels i)))
  have hB (τ : FiniteCascadeGenealogy.Samples (SourceSpin D) G.tree.asGenealogy) :
      |P τ| ≤ 1 := by
    unfold P finiteProfileLabeledTestV4 sourceSpinAtomV4
    split <;> simp
  have hE (x : ℝ) : rowEnergy (M.row (twoProbeRow D (sourceAxis ζ color x)) j) 0 0 = V := by
    funext t
    simp [V,R₀, rowEnergy, RetainedMesh.row, twoProbeRow]
  have h₁ := continuous_finiteGaussianSpinNumeratorFamilyV4 V a (fun i => Paper.parisiCDF_nonneg _ _)
    A (fun i => continuous_sourceAxisFieldGaussianMapV4 D ζ color _ _)
    D.s G.tree B (continuous_sourceAxisBondGaussianMapV4 D ζ color) P hP 1 zero_le_one hB
  apply h₁.congr
  intro x
  change finiteGaussianSpinNumeratorV4 V a (A x) D.s G.tree (B x) P =
    finiteGaussianSpinNumeratorV4 (rowEnergy (M.row (twoProbeRow D (sourceAxis ζ color x)) j) 0 0)
      a (A x) D.s G.tree (B x) P
  rw [hE x]

end SKUpper.Marked
