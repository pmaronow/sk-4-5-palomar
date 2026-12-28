module
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
public import SKUpper.Marked.RankedSchedule
import SKUpper.Joint.ContractedMeets
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon Set
open scoped Topology
namespace SKUpper.Marked

def independentPairTreeV4 (q : Level) : OriginalTree 2 :=
  ⟨2,IndependentGenealogy.tree,IndependentGenealogy.schedule q,
    ⟨(IndependentGenealogy.pair q 0).native.choose,rfl,rfl⟩,IndependentGenealogy.labels⟩

private theorem common_comm {d : ℕ} (T : FiniteTerminalGenealogy d) (a b : ObservationLeaf T) :
    observationCommonLevel T a b = observationCommonLevel T b a := by
  induction T with
  | leaf => rfl
  | advance T ih => exact ih a b
  | fork T U ihT ihU =>
    cases a <;> cases b <;> first | rfl | apply ihT | apply ihU

private theorem meets_two {J : OriginalTree 2} {q : Level}
    (h : meetLevel J.level (J.labels 0) (J.labels 1) = q) (i j : Fin 2) :
    meetLevel J.level (J.labels i) (J.labels j) =
      meetLevel (independentPairTreeV4 q).level ((independentPairTreeV4 q).labels i)
        ((independentPairTreeV4 q).labels j) := by
  fin_cases i <;> fin_cases j
  · simp only [meetLevel,observationCommonLevel_self,J.schedule.2.1]; rfl
  · exact h
  · exact (congrArg J.level (common_comm _ (J.labels 1) (J.labels 0))).trans h
  · simp only [meetLevel,observationCommonLevel_self,J.schedule.2.1]; rfl

theorem rowTestValue_eq_of_labelled_meetsV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (hr : AdmissibleRow R) (G J : OriginalTree k) (P : SourceTest D k)
    (meets : ∀ i j, meetLevel G.level (G.labels i) (G.labels j) = meetLevel J.level (J.labels i) (J.labels j)) :
    rowTestValue D R G P = rowTestValue D R J P := by
  let read (T : OriginalTree k) := fun z : RawSample ((D.N-1)+2) T.tree =>
    fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (T.labels i) z.2
  have hread (T : OriginalTree k) : Measurable (read T) := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin T.tree (T.labels i)).comp measurable_snd
  have hp : Measurable P := Measurable.of_discrete
  have law := rawSpinLaw_eq_of_sameMeetsV3 R hr G J meets
  change (rawLaw R G.level G.tree).map (read G) = (rawLaw R J.level J.tree).map (read J) at law
  exact (integral_map (hread G).aemeasurable hp.aestronglyMeasurable).symm.trans
    ((congrArg (fun μ => ∫ σ, P σ ∂μ) law).trans (integral_map (hread J).aemeasurable hp.aestronglyMeasurable))

def independentPairTestV4 (D : Trial) (color : Fin 2) (q : Level) : SourceTest D 2 :=
  fun σ => sourcePairTest D color (sourceDefect D) q (σ 0) (σ 1)

theorem independentGraft_eq_canonicalV4 (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geometry : CanonicalAppendGeometry A) (ζ : SourceParameters)
    (hr : AdmissibleRow (twoProbeRow D ζ)) (color : Fin 2) {w : ℝ} (hw : w ∈ Ioo 0 (1-D.s)) :
    graftValue D ζ color (pairGraft (A.independent w).original) (fun _ => 1) =
      rowTestValue D (twoProbeRow D ζ) (independentPairTreeV4 (freeQuantile D w))
        (independentPairTestV4 D color (freeQuantile D w)) := by
  let J := A.independent w
  obtain ⟨z,_,hcut,_⟩ := geometry.2.2.2.2.2 w hw
  have hmeet : meetLevel J.original.level (J.original.labels 0) (J.original.labels 1) = freeQuantile D w :=
    (sameOriginalTerminal_of_contraction _ _ _ _ ⟨J.contraction⟩ 0 1).trans hcut
  rw [RootCovariance.pairGraft_eq_terminalTest]
  change rowTestValue D _ J.original (independentPairTestV4 D color _) = _
  rw [hmeet]
  exact rowTestValue_eq_of_labelled_meetsV4 D _ hr _ _ _ (meets_two hmeet)

private theorem pairScore_measurable (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R)
    (color : Fin 2) (round : Level → Level) (hm : Measurable round) :
    Measurable (fun w : ℝ => rowTestValue D R (independentPairTreeV4 (round (freeQuantile D w)))
      (independentPairTestV4 D color (freeQuantile D w))) := by
  let T := IndependentGenealogy.tree
  let q (w : ℝ) := IndependentGenealogy.schedule (round (freeQuantile D w))
  have hq (d : ℕ) : Measurable (fun w => q w d) := by
    match d with
    | 0 => exact measurable_const
    | 1 => exact hm.comp (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    | d+2 => exact measurable_const
  let N := (D.N-1)+2
  let K : Kernel ℝ (RawSample N T) := ⟨_,scheduledRawLaw R hr q hq T⟩
  let _ : IsMarkovKernel K := ⟨fun w => (normalizedRowLawsV3.1 N R hr).2.2.2.2.2.2.2
    2 (q w) T rfl (independentPairTreeV4 (round (freeQuantile D w))).schedule.1 rfl⟩
  let read (i : Fin 2) (z : ℝ × RawSample N T) := spinAt (E := VectorBrownianSample N) (IndependentGenealogy.labels i) z.2.2
  have hs (i : Fin 2) : Measurable (read i) :=
    (measurable_observationLeafSpin T (IndependentGenealogy.labels i)).comp (measurable_snd.comp measurable_snd)
  let Z := fun z : ℝ × RawSample N T => sourcePairTest D color (sourceDefect D) (freeQuantile D z.1) (read 0 z) (read 1 z)
  have hsg (i : Fin 2) := (Measurable.of_discrete (f := sourceProbeFeature D color)).comp (hs i)
  have hov := (Measurable.of_discrete (f := Function.uncurry (sourceRestOverlap D))).comp ((hs 0).prodMk (hs 1))
  have he := (measurable_extendedMean D).comp ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp
    (measurable_fst : Measurable (Prod.fst : ℝ × RawSample N T → ℝ)))
  have hZ : Measurable Z := ((hsg 0).mul (hsg 1)).mul (hov.sub he)
  exact (hZ.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

theorem independentPairTree_roundV4 {fixed : Set Level} (M : RetainedMesh fixed)
    (q : Level) (j : ℕ) :
    M.tree (independentPairTreeV4 q) j = independentPairTreeV4 (M.round j q) := by
  have schedule : M.round j ∘ IndependentGenealogy.schedule q = IndependentGenealogy.schedule (M.round j q) := by
    funext d
    match d with
    | 0 => exact M.one j
    | 1 => rfl
    | d+2 => exact M.zero j
  unfold RetainedMesh.tree independentPairTreeV4
  congr 1

def retainedIndependentPairV4 (D : Trial) (R : CascadeRow ((D.N-1)+2)) {fixed : Set Level}
    (M : RetainedMesh fixed) (color : Fin 2) (j : ℕ) : ℝ :=
  ∫ w, rowTestValue D (M.row R j) (independentPairTreeV4 (M.round j (freeQuantile D w)))
    (independentPairTestV4 D color (freeQuantile D w)) ∂freeRanks D.s

private theorem rowTestValue_pair_bound (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R)
    (G : OriginalTree 2) (color : Fin 2) (q : Level) :
    |rowTestValue D R G (independentPairTestV4 D color q)| ≤ 2 := by
  let _ : IsProbabilityMeasure (rawLaw R G.level G.tree) := (normalizedRowLawsV3.1 _ R hr).2.2.2.2.2.2.2
    _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  unfold rowTestValue
  have hb (y : RawSample ((D.N-1)+2) G.tree) :
      ‖independentPairTestV4 D color q (fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2))
        (G.labels i) y.2)‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    exact abs_sourcePairTest_le D color q _ _
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := rawLaw R G.level G.tree)
    (C := (2:ℝ)) (ae_of_all _ hb)

theorem tendsto_retainedIndependentPairV4 (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geometry : CanonicalAppendGeometry A) (ζ : SourceParameters)
    (hr : AdmissibleRow (twoProbeRow D ζ)) {fixed : Set Level} (M : RetainedMesh fixed) (color : Fin 2) :
    Tendsto (retainedIndependentPairV4 D (twoProbeRow D ζ) M color) atTop
      (𝓝 (∫ w, graftValue D ζ color (pairGraft (A.independent w).original) (fun _ => 1) ∂freeRanks D.s)) := by
  let R := twoProbeRow D ζ
  let _ := freeRanks_finite D
  have hlim (w : ℝ) := rounded_spin_test_value D (independentPairTreeV4 (freeQuantile D w))
    (independentPairTestV4 D color (freeQuantile D w)) R hr M
  have legal : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
  unfold retainedIndependentPairV4
  apply tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
  · exact fun j => (pairScore_measurable D (M.row R j) (SKUpper.admissible_rounded R hr M j)
      color (M.round j) (M.measurable j)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun j => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]
      exact rowTestValue_pair_bound D (M.row R j) (SKUpper.admissible_rounded R hr M j) _ color _
  · filter_upwards [legal] with w hw
    rw [independentGraft_eq_canonicalV4 D A geometry ζ hr color hw]
    simpa only [independentPairTree_roundV4] using hlim w

end SKUpper.Marked
