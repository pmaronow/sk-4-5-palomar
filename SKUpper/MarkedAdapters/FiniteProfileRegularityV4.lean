module
public import SKUpper.MarkedAdapters.SourceRetainedHeatV3
public import SKUpper.MarkedAdapters.FiniteProfileGaussianMomentV4
public import SKUpper.MarkedAdapters.FiniteProfileTreeMeshV3
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import FourPapersCommon.ClosedSecondOrderUniformLimit
import FourPapersCommon.LocalEvenRadialTransform
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical ContDiff

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

def sourceSpinAtomV4 (D : Trial) {k : ℕ} (spins : Fin k → SourceSpin D) : SourceTest D k :=
  fun τ => if τ = spins then 1 else 0

def finiteProfileGaussianAtomV4 (D : Trial) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ) (σ : Fin k → SourceSpin D) (x : ℝ) : ℝ :=
  let R := (sourceMesh H.original).row (twoProbeRow D (sourceAxis ζ color x)) j
  finiteGaussianSpinNumeratorV4 (rowEnergy R 0 0)
    (fun i => Paper.parisiCDF R.μ (G.level (i+1)))
    (fun i => rowGaussianInput R (G.level (i+1)) (G.level i))
    R.s G.tree (rowBondGaussianInput R) (finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ))

def FiniteProfileGaussianAtomInteriorV4 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k →
      ∀ (G : OriginalTree k) (ζ : SourceParameters) (color : Fin 2) (j : ℕ),
        (∀ i < G.depth, Disjoint (range ((sourceMesh H.original).round j))
          (Ioo (G.level (i+1)) (G.level i))) →
        ∀ σ, DifferentiableOn ℝ (finiteProfileGaussianAtomV4 D H G ζ color j σ) (Ioo 0 1)

def FiniteProfileGaussianAtomBoundaryV4 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k →
      ∀ (G : OriginalTree k) (ζ : SourceParameters) (color : Fin 2) (j : ℕ),
        (∀ i < G.depth, Disjoint (range ((sourceMesh H.original).round j))
          (Ioo (G.level (i+1)) (G.level i))) →
        ∀ σ, let f := finiteProfileGaussianAtomV4 D H G ζ color j σ
          ContinuousOn f (Icc 0 1) ∧
          ∃ slope : ℝ → ℝ, ContinuousOn slope (Icc 0 1) ∧ EqOn slope (deriv f) (Ioo 0 1)

theorem finiteProfileGaussianAtom_of_evenAmplitudeV4 (f A : ℝ → ℝ) (r : ℝ)
    (hr : 1 < r) (smooth : ContDiffOn ℝ ∞ A (Ioo (-r) r))
    (even : ∀ u ∈ Ioo (-r) r, A (-u) = A u)
    (agree : EqOn f (fun u => A (Real.sqrt u)) (Icc 0 1)) :
    DifferentiableOn ℝ f (Ioo 0 1) ∧ ContinuousOn f (Icc 0 1) ∧
      ∃ slope : ℝ → ℝ, ContinuousOn slope (Icc 0 1) ∧ EqOn slope (deriv f) (Ioo 0 1) := by
  have hc := (contDiffOn_evenRadialTransform_local A r hr smooth even).congr agree
  have hd := hc.differentiableOn (by simp)
  refine ⟨hd.mono Ioo_subset_Icc_self, hc.continuousOn, derivWithin f (Icc 0 1),
    hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp), ?_⟩
  intro x hx
  exact ((hd x (Ioo_subset_Icc_self hx)).differentiableAt
    (Icc_mem_nhds hx.1 hx.2)).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x (Ioo_subset_Icc_self hx))

private theorem profileMoment_eq_sum_atomsV4 (D : Trial) {k : ℕ} (H : HistoryTree k)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) (j : ℕ) (x : ℝ)
    (hR : AdmissibleRow (twoProbeRow D (sourceAxis ζ color x))) :
    profileMoment D H ζ color P j x = ∑ σ, P σ * profileMoment D H ζ color (sourceSpinAtomV4 D σ) j x := by
  let M := sourceMesh H.original
  let R := M.row (twoProbeRow D (sourceAxis ζ color x)) j
  let G := M.tree H.original j
  let μ := rawLaw R G.level G.tree
  let read := fun w : RawSample ((D.N-1)+2) G.tree => fun i =>
    spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels i) w.2
  have hRead : Measurable read := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin _ _).comp measurable_snd
  have hr : AdmissibleRow R := SKUpper.admissible_rounded _ hR M j
  have : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 _ R hr).2.2.2.2.2.2.2
    _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hTest (w : RawSample ((D.N-1)+2) G.tree) :
      P (read w) = ∑ σ, P σ * sourceSpinAtomV4 D σ (read w) := by
    symm
    simp [sourceSpinAtomV4, mul_ite, eq_comm]
  have hInt (σ : Fin k → SourceSpin D) :
      Integrable (fun w => P σ * sourceSpinAtomV4 D σ (read w)) μ := by
    have hm : Measurable (sourceSpinAtomV4 D σ) := Measurable.of_discrete
    refine (integrable_const ‖P σ‖).mono' (hm.comp hRead |>.const_mul (P σ)).aestronglyMeasurable ?_
    refine .of_forall fun w => ?_
    by_cases hw : read w = σ <;> simp [sourceSpinAtomV4,hw]
  change rootNormalizer R * ∫ w, P (read w) ∂μ =
    ∑ σ, P σ * (rootNormalizer R * ∫ w, sourceSpinAtomV4 D σ (read w) ∂μ)
  simp_rw [hTest]
  rw [integral_finsetSum _ (fun σ _ => hInt σ), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_const_mul]
  ring

private theorem profileMoment_atom_eq_finiteGaussianV4 (D : Trial) {k : ℕ} (H : HistoryTree k)
    (G : OriginalTree k) (ζ : SourceParameters) (color : Fin 2) (j : ℕ)
    (σ : Fin k → SourceSpin D)
    (hMeet : ∀ i l, meetLevel G.level (G.labels i) (G.labels l) =
      meetLevel ((sourceMesh H.original).tree H.original j).level
        (((sourceMesh H.original).tree H.original j).labels i)
        (((sourceMesh H.original).tree H.original j).labels l))
    (hM : ∀ i < G.depth, Disjoint (range ((sourceMesh H.original).round j))
      (Ioo (G.level (i+1)) (G.level i)))
    (x : ℝ) (hR : AdmissibleRow (twoProbeRow D (sourceAxis ζ color x))) :
    profileMoment D H ζ color (sourceSpinAtomV4 D σ) j x = finiteProfileGaussianAtomV4 D H G ζ color j σ x := by
  let M := sourceMesh H.original
  let R := M.row (twoProbeRow D (sourceAxis ζ color x)) j
  let J := M.tree H.original j
  let P := sourceSpinAtomV4 D σ
  have hr : AdmissibleRow R := SKUpper.admissible_rounded _ hR M j
  have hMass (i : ℕ) (hi : i < G.depth) : (R.μ : Measure Level) (Ioo (G.level (i+1)) (G.level i)) = 0 :=
    roundedProfile_zero_openCellV3 M _ j _ _ (hM i hi)
  have hm : Measurable P := Measurable.of_discrete
  have hc (T : OriginalTree k) : Measurable
      (fun w : RawSample ((D.N-1)+2) T.tree => fun i =>
        spinAt (E := VectorBrownianSample ((D.N-1)+2)) (T.labels i) w.2) :=
    Measurable.of_eval fun i => (measurable_observationLeafSpin _ _).comp measurable_snd
  have hP : rowTestValue D R J P = rowTestValue D R G P := by
    unfold rowTestValue
    rw [← integral_map (hc J).aemeasurable hm.aestronglyMeasurable,
      ← integral_map (hc G).aemeasurable hm.aestronglyMeasurable, rawSpinLaw_eq_of_sameMeetsV3 R hr G J hMeet]
  change rootNormalizer R * rowTestValue D R J P = _
  rw [hP]
  exact rowTestValue_mul_root_eq_finiteGaussianSpinNumeratorV4 D R hr G P hMass

theorem finiteProfileRegularityV4_of_gaussianAtoms
    (interior : FiniteProfileGaussianAtomInteriorV4) (boundary : FiniteProfileGaussianAtomBoundaryV4) :
    FiniteProfileRegularityV3 := by
  intro D K tag domain k H hk ζ color P j
  let M := sourceMesh H.original
  obtain ⟨G,hMeet,hM⟩ := retainedProfile_supportingTreeV3 M H.original j
  have rows (x : ℝ) : AdmissibleRow (twoProbeRow D (sourceAxis ζ color x)) :=
    (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 (sourceAxis ζ color x)
  let f := finiteProfileGaussianAtomV4 D H G ζ color j
  have hInterior := interior D K tag domain k H hk G ζ color j hM
  have hBoundary := boundary D K tag domain k H hk G ζ color j hM
  choose slope hs hEq using fun σ => (hBoundary σ).2
  have hD (σ : Fin k → SourceSpin D) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (f σ) (slope σ x) (Icc 0 1) x :=
    hasDerivWithinAt_Icc_of_continuous_derivative (f σ) (slope σ)
      (hBoundary σ).1 (hs σ) (fun y hy => by
        rw [hEq σ hy]
        exact ((hInterior σ y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt) x hx
  let F := profileMoment D H ζ color P j
  let Dsum := fun x => ∑ σ, P σ * slope σ x
  have hSum : EqOn F (fun x => ∑ σ, P σ * f σ x) (Icc (0:ℝ) 1) := by
    intro x _
    change profileMoment D H ζ color P j x = ∑ σ, P σ * f σ x
    rw [profileMoment_eq_sum_atomsV4 D H ζ color P j x (rows x)]
    exact Finset.sum_congr rfl fun σ _ => congrArg (P σ * ·)
      (profileMoment_atom_eq_finiteGaussianV4 D H G ζ color j σ hMeet hM x (rows x))
  have hDer (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivWithinAt F (Dsum x) (Icc 0 1) x := by
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun σ _ => (hD σ x hx).const_mul (P σ))
    exact h.congr (fun y hy => hSum hy) (hSum hx)
  refine ⟨fun x hx => (hDer x hx).differentiableWithinAt,?_⟩
  have hC : ContinuousOn Dsum (Icc 0 1) :=
    continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul (hs σ)
  apply hC.congr
  intro x hx
  exact (hDer x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

end SKUpper.Marked
