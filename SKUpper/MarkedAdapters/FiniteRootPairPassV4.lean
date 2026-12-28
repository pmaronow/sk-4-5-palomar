module
public import SKUpper.MarkedAdapters.RetainedIndependentPairV4
public import SKUpper.MarkedAdapters.FiniteProfileAtomContinuityV4
import all SKUpper.MarkedAdapters.RetainedIndependentPairV4
import SKUpper.MarkedAdapters.FiniteRootCreationRankV4
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import SKUpper.MarkedAdapters.FiniteProfileRootControlV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import FourPapersCommon.ClosedSecondOrderUniformLimit
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Filter MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Topology

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

open private rowTestValue_pair_bound from SKUpper.MarkedAdapters.RetainedIndependentPairV4
open private extendedMean_regularity twoProbeClock_uniformLipschitz continuous_sourceAxis
  continuous_twoProbeRoot rowTest_sub_mul_right from SKUpper.MarkedAdapters.RetainedFiveGaussianV4
open private tendsto_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

def retimedIndependentPairV4 (D : Trial) (R : CascadeRow ((D.N-1)+2)) {fixed : Set Level}
    (M : RetainedMesh fixed) (color : Fin 2) (j : ℕ) : ℝ :=
  ∫ w, rowTestValue D (M.row R j) (independentPairTreeV4 (M.round j (freeQuantile D w)))
    (independentPairTestV4 D color (M.round j (freeQuantile D w))) ∂freeRanks D.s

private theorem finiteSpinNumerator_continuous (D : Trial) {fixed : Set Level} (M : RetainedMesh fixed)
    (j : ℕ) (ζ : SourceParameters) (color : Fin 2) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (rows : ∀ u, AdmissibleRow (twoProbeRow D (sourceAxis ζ color u)))
    (hMass : ∀ i < G.depth, Disjoint (range (M.round j)) (Ioo (G.level (i+1)) (G.level i)))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ σ, |P σ| ≤ C) :
    Continuous (fun u => let R := M.row (twoProbeRow D (sourceAxis ζ color u)) j
      rootNormalizer R * rowTestValue D R G P) := by
  let R := fun u => M.row (twoProbeRow D (sourceAxis ζ color u)) j
  let V := rowEnergy (R 0) 0 0
  let a := fun i => Paper.parisiCDF (R 0).μ (G.level (i+1))
  let L := fun u i => rowGaussianInput (twoProbeRow D (sourceAxis ζ color u)) (G.level (i+1)) (G.level i)
  let B := fun u => rowBondGaussianInput (twoProbeRow D (sourceAxis ζ color u))
  let Q := finiteProfileLabeledTestV4 D G P
  have hm : Measurable Q := (show Measurable P from Measurable.of_discrete).comp
    (Measurable.of_eval fun i => FiniteCascadeGenealogy.measurable_eval G.tree.asGenealogy
      (genealogySpinAddress G.tree (G.labels i)))
  refine (continuous_finiteGaussianSpinNumeratorFamilyV4 V a (fun _ => Paper.parisiCDF_nonneg _ _)
    L (fun _ => continuous_sourceAxisFieldGaussianMapV4 D ζ color _ _) D.s G.tree B
    (continuous_sourceAxisBondGaussianMapV4 D ζ color) Q hm C hC (fun σ => hb _)).congr ?_
  intro u
  have hr : AdmissibleRow (R u) := SKUpper.admissible_rounded _ (rows u) M j
  have he : rowEnergy (R u) 0 0 = V := by
    funext σ
    simp [R,V,rowEnergy,RetainedMesh.row,twoProbeRow]
  have hval := rowTestValue_mul_root_eq_finiteGaussianSpinNumeratorV4 D (R u) hr G P
    (fun i hi => roundedProfile_zero_openCellV3 M _ j _ _ (hMass i hi))
  rw [he] at hval
  exact hval.symm

private theorem finiteRootPairValue_continuous (D : Trial) {fixed : Set Level} (M : RetainedMesh fixed)
    (j : ℕ) (ζ : SourceParameters) (color : Fin 2) (q : Level)
    (rows : ∀ u, AdmissibleRow (twoProbeRow D (sourceAxis ζ color u))) :
    Continuous (fun u =>
      let R := M.row (twoProbeRow D (sourceAxis ζ color u)) j
      rootNormalizer R * rowTestValue D R (independentPairTreeV4 (M.round j q))
        (independentPairTestV4 D color (M.round j q))) := by
  let R := fun u => M.row (twoProbeRow D (sourceAxis ζ color u)) j
  let P := independentPairTestV4 D color (M.round j q)
  obtain ⟨G,hG,hMass⟩ := retainedProfile_supportingTreeV3 M (independentPairTreeV4 q) j
  refine (finiteSpinNumerator_continuous D M j ζ color G P rows hMass 2 (by norm_num)
    (fun σ => abs_sourcePairTest_le D color _ _ _)).congr ?_
  intro u
  have hr : AdmissibleRow (R u) := SKUpper.admissible_rounded _ (rows u) M j
  change _ = rootNormalizer (R u) * rowTestValue D (R u) (independentPairTreeV4 (M.round j q)) P
  rw [← independentPairTree_roundV4]
  rw [← rowTestValue_eq_of_labelled_meetsV4 D _ hr G _ _ hG]

private theorem profileRoot_eq_profileMoment (D : Trial) {k : ℕ} (H : HistoryTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ)
    (rows : ∀ u, AdmissibleRow (twoProbeRow D (sourceAxis ζ color u))) :
    profileMoment D H ζ color (fun _ => 1) j =
      fun u => rootNormalizer ((sourceMesh H.original).row (twoProbeRow D (sourceAxis ζ color u)) j) := by
  funext u
  simp only [profileMoment, rounded_spin_one D H.original _ (rows u), mul_one]

private theorem finiteRootValue_continuous (D : Trial) {k : ℕ} (H : HistoryTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ)
    (rows : ∀ u, AdmissibleRow (twoProbeRow D (sourceAxis ζ color u))) :
    Continuous (fun u => rootNormalizer ((sourceMesh H.original).row (twoProbeRow D (sourceAxis ζ color u)) j)) := by
  let M := sourceMesh H.original
  obtain ⟨G,_,hMass⟩ := retainedProfile_supportingTreeV3 M H.original j
  let R := fun u => M.row (twoProbeRow D (sourceAxis ζ color u)) j
  refine (finiteSpinNumerator_continuous D M j ζ color G (fun _ => 1) rows hMass 1 zero_le_one (by simp)).congr ?_
  intro u
  have hr : AdmissibleRow (R u) := SKUpper.admissible_rounded _ (rows u) M j
  have : IsProbabilityMeasure (rawLaw (R u) G.level G.tree) := (normalizedRowLawsV3.1 _ _ hr).2.2.2.2.2.2.2
    _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  change rootNormalizer (R u) * rowTestValue D (R u) G (fun _ => 1) = rootNormalizer (R u)
  simp [rowTestValue]

private theorem finiteRootPair_continuous (D : Trial) {k : ℕ} (H : HistoryTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ)
    (rows : ∀ u, AdmissibleRow (twoProbeRow D (sourceAxis ζ color u))) :
    Continuous (fun u => retimedIndependentPairV4 D (twoProbeRow D (sourceAxis ζ color u))
      (sourceMesh H.original) color j) := by
  let M := sourceMesh H.original
  let R := fun u => M.row (twoProbeRow D (sourceAxis ζ color u)) j
  let Q := fun u w => rowTestValue D (R u) (independentPairTreeV4 (M.round j (freeQuantile D w)))
    (independentPairTestV4 D color (M.round j (freeQuantile D w)))
  have hr (u : ℝ) : AdmissibleRow (R u) := SKUpper.admissible_rounded _ (rows u) M j
  have hZ (u : ℝ) : rootNormalizer (R u) ≠ 0 := (rootNormalizer_pos _ (rootTilt _ _ (hr u))).ne'
  have hc (w : ℝ) : Continuous (fun u => Q u w) :=
    ((finiteRootPairValue_continuous D M j ζ color (freeQuantile D w) rows).div
      (finiteRootValue_continuous D H ζ color j rows) hZ).congr
      (fun u => mul_div_cancel_left₀ _ (hZ u))
  let _ := freeRanks_finite D
  rw [continuous_iff_continuousAt]
  intro x
  change Tendsto (fun u => ∫ w, Q u w ∂freeRanks D.s) (𝓝 x) (𝓝 (∫ w, Q x w ∂freeRanks D.s))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ))
  · exact .of_forall fun u => ((measurable_independentPairPhysicalCutV4 D (R u) (hr u) color).comp
      ((M.measurable j).comp (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s))).aestronglyMeasurable
  · exact .of_forall fun u => .of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact rowTestValue_pair_bound D _ (hr u) _ color _
  · exact integrable_const _
  · exact .of_forall fun w => (hc w).tendsto x

def finiteRootPairSlopeV4 (D : Trial) {fixed : Set Level} (M : RetainedMesh fixed)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ) (u : ℝ) : ℝ :=
  let R := twoProbeRow D (sourceAxis ζ color u)
  (-rootNormalizer (M.row R j)) * (incidentVariance D / 2 *
    (D.s * retimedIndependentPairV4 D R M color j))

private theorem finiteRootPairSlope_continuous (D : Trial) {k : ℕ} (H : HistoryTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ)
    (rows : ∀ u, AdmissibleRow (twoProbeRow D (sourceAxis ζ color u))) :
    Continuous (finiteRootPairSlopeV4 D (sourceMesh H.original) ζ color j) := by
  have h := (finiteRootValue_continuous D H ζ color j rows).neg.mul
    ((continuous_const (y := incidentVariance D / 2)).mul
      ((continuous_const (y := D.s)).mul (finiteRootPair_continuous D H ζ color j rows)))
  exact h.congr (fun _ => rfl)

theorem profileRootPair_hasDerivWithinAtV4
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters) (color : Fin 2)
    (j : ℕ) (u : ℝ) (hu : u ∈ Icc 0 1) :
    HasDerivWithinAt (profileMoment D H ζ color (fun _ => 1) j)
      (finiteRootPairSlopeV4 D (sourceMesh H.original) ζ color j u) (Icc 0 1) u := by
  have rows (x : ℝ) : AdmissibleRow (twoProbeRow D (sourceAxis ζ color x)) :=
    (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 (sourceAxis ζ color x)
  rw [profileRoot_eq_profileMoment D H ζ color j rows]
  exact hasDerivWithinAt_Icc_of_continuous_derivative _ _
    (finiteRootValue_continuous D H ζ color j rows).continuousOn
    (finiteRootPairSlope_continuous D H ζ color j rows).continuousOn
    (fun x hx => rounded_root_creationRank_interiorV4 (sourceMesh H.original) j D K tag domain ζ color hx) u hu

private theorem tendsto_retimedPair (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geometry : CanonicalAppendGeometry A) (ζ : SourceParameters)
    (hr : AdmissibleRow (twoProbeRow D ζ)) {fixed : Set Level} (M : RetainedMesh fixed) (color : Fin 2)
    (hc : Continuous (extendedMean D)) :
    Tendsto (retimedIndependentPairV4 D (twoProbeRow D ζ) M color) atTop
      (𝓝 (∫ w, graftValue D ζ color (pairGraft (A.independent w).original) (fun _ => 1) ∂freeRanks D.s)) := by
  let R := twoProbeRow D ζ
  let _ := freeRanks_finite D
  have legal : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
  unfold retimedIndependentPairV4
  apply tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
  · exact fun j => ((measurable_independentPairPhysicalCutV4 D (M.row R j)
      (SKUpper.admissible_rounded R hr M j) color).comp
      ((M.measurable j).comp (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun j => .of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact rowTestValue_pair_bound D (M.row R j) (SKUpper.admissible_rounded R hr M j) _ color _
  · filter_upwards [legal] with w hw
    rw [independentGraft_eq_canonicalV4 D A geometry ζ hr color hw]
    let q := freeQuantile D w
    let G := independentPairTreeV4 q
    let B : SourceTest D 2 := fun σ => sourceProbeFeature D color (σ 0) * sourceProbeFeature D color (σ 1)
    let F : SourceTest D 2 := fun σ => B σ * sourceRestOverlap D (σ 0) (σ 1)
    have ht (r : Level) : independentPairTestV4 D color r = fun σ => F σ - B σ * extendedMean D r := by
      funext σ
      simp only [independentPairTestV4,sourcePairTest,sourceDefect,F]
      dsimp only [B]
      ring
    have hF := rounded_spin_test_value D G F R hr M
    have hB := rounded_spin_test_value D G B R hr M
    have hg := hF.sub (hB.mul ((hc.tendsto q).comp (tendsto_rounded M q)))
    rw [ht, rowTest_sub_mul_right D G R hr]
    refine hg.congr (fun j => ?_)
    rw [← independentPairTree_roundV4 M q j, ht, rowTest_sub_mul_right D (M.tree G j) (M.row R j)
      (SKUpper.admissible_rounded _ hr M j)]
    rfl

private theorem rootPhysicalSlope_continuous (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (ζ : SourceParameters) (color : Fin 2) :
    Continuous (fun x => rootPhysicalSlope D (choices k H) color (sourceAxis ζ color x)) := by
  obtain ⟨_,L,hL⟩ := extendedMean_regularity domain
  obtain ⟨C,hC⟩ := twoProbeClock_uniformLipschitz D hL
  have rows η := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 η
  let A := choices k H
  let V := fun x w => graftValue D (sourceAxis ζ color x) color (pairGraft (A.independent w).original) (fun _ => 1)
  have hz : Continuous (fun η => rootNormalizer (twoProbeRow D η)) :=
    continuous_twoProbeRoot D rows C hC H.original
  have hp (η : SourceParameters) : rootNormalizer (twoProbeRow D η) ≠ 0 :=
    (rawNormalizationV4 D K tag domain.2.1 domain.2.2 η).1.ne'
  have hc (w : ℝ) : Continuous (fun x => V x w) := by
    let G := (A.independent w).original
    have h := ((FiveScore.continuous_twoProbeNumerator D rows C hC G
      (independentPairTestV4 D color (meetLevel G.level (G.labels 0) (G.labels 1)))).div hz hp).congr
      (fun η => mul_div_cancel_left₀ _ (hp η))
    simp only [V,RootCovariance.pairGraft_eq_terminalTest]
    exact h.comp (continuous_sourceAxis ζ color)
  let _ := freeRanks_finite D
  have integ : Continuous (fun x => ∫ w, V x w ∂freeRanks D.s) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ))
    · exact .of_forall fun t => (RootCovariance.independent_pair_integrable rawNormalizationV4
        domain realized (H := H) hk (sourceAxis ζ color t) color).aestronglyMeasurable
    · exact .of_forall fun t => .of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact RootCovariance.abs_independent_pair_le rawNormalizationV4 domain (sourceAxis ζ color t)
          color (A.independent w).original
    · exact integrable_const _
    · exact .of_forall fun w => (hc w).tendsto x
  exact (hz.comp (continuous_sourceAxis ζ color)).neg.mul
    (continuous_const.mul (continuous_const.mul integ))

theorem rootRetainedPairScoreV4 : RootRetainedPairScoreV3 := by
  intro D K tag domain choices realized k H hk ζ color
  refine ⟨fun x hx => ?_, (rootPhysicalSlope_continuous D K tag domain choices realized H hk ζ color).continuousOn⟩
  obtain ⟨_,L,hL⟩ := extendedMean_regularity domain
  let ξ := sourceAxis ζ color x
  let R := twoProbeRow D ξ
  let M := sourceMesh H.original
  have hr : AdmissibleRow R := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 ξ
  have hroot := rounded_root_value R hr M
  have hpair := tendsto_retimedPair D (choices k H) (realized k H hk).1 ξ hr M color hL.continuous
  have hlim := hroot.neg.mul ((tendsto_const_nhds (x := incidentVariance D / 2)).mul
    ((tendsto_const_nhds (x := D.s)).mul hpair))
  apply hlim.congr
  intro j
  change finiteRootPairSlopeV4 D M ζ color j x = _
  exact ((profileRootPair_hasDerivWithinAtV4 D K tag domain H ζ color j x hx).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)).symm

theorem sourceRootNormalizerHeatV4 : SourceRootNormalizerHeatV2 := by
  intro D K tag domain choices realized k H hk ζ color
  let R := fun x => twoProbeRow D (sourceAxis ζ color x)
  let M := sourceMesh H.original
  let F := profileMoment D H ζ color (fun _ => 1)
  have rows (x : ℝ) : AdmissibleRow (R x) :=
    (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 (sourceAxis ζ color x)
  obtain ⟨hM,L,hL⟩ := extendedMean_regularity domain
  obtain ⟨B,hB⟩ := constantProfileScoreBoundV4 D hM hL H ζ color
  have scores := rootRetainedPairScoreV4 D K tag domain choices realized k H hk ζ color
  have he (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 1) :
      profileSlope F j x = finiteRootPairSlopeV4 D M ζ color j x :=
    (profileRootPair_hasDerivWithinAtV4 D K tag domain H ζ color j x hx).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  have h := NumeratorCovariance.hasDerivWithinAt_of_bounded_slope_limits F (profileSlope F)
    (fun x => rootNormalizer (R x)) _ B
    (fun j x hx => by rw [he j x hx]; exact profileRootPair_hasDerivWithinAtV4 D K tag domain H ζ color j x hx)
    (fun j => (finiteRootPairSlope_continuous D H ζ color j rows).continuousOn.congr (fun x hx => he j x hx)) hB
    (fun x _ => by simpa only [F,profileRoot_eq_profileMoment D H ζ color _ rows] using rounded_root_value (R x) (rows x) M)
    scores.1 scores.2 (ζ color).property
  have axis_here : sourceAxis ζ color (ζ color : ℝ) = ζ := by
    unfold sourceAxis sourceParameter
    rw [projIcc_of_mem _ (ζ color).property,Function.update_eq_self]
  simpa only [R,rootPhysicalSlope,axis_here] using h

end SKUpper.Marked
