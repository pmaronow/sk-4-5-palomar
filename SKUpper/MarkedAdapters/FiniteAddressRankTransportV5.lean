module
public import SKUpper.MarkedAdapters.RoundedRankLawV4
public import SKUpper.MarkedAdapters.WithinScoreContinuityV4
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import all SKUpper.Marked.GenealogyRanks
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Filter MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped BigOperators Topology
namespace SKUpper.Marked.FiveScore
open private rounded_floor from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private sourceMesh_fixes_vertex extendedMean_regularity from SKUpper.MarkedAdapters.RetainedFiveGaussianV4

theorem roundedFloorV5 {s : ℝ} {μ : Paper.ParisiMeasure} (hμ : μ ∈ scalarFloor s)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) : μ.map (M.round j) ∈ scalarFloor s := by
  exact rounded_floor hμ M j

def roundedTrialV5 (D : Trial) {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) : Trial :=
  { D with profile := ⟨D.profile.val.map (M.round j), roundedFloorV5 D.profile.property M j⟩ }

private theorem roundedTrial_cdf_vertex (D : Trial) {k : ℕ} (H : HistoryTree k)
    (j : ℕ) (i : Fin (H.vertices + 1)) :
    cdf (roundedTrialV5 D (sourceMesh H.original) j) (H.skeleton.level i) = cdf D (H.skeleton.level i) :=
  sourceMesh_cdf_eq_at_vertex D H i j

private theorem sourceMesh_retains_vertex {k : ℕ} (H : HistoryTree k) (j : ℕ) (i : Fin (H.vertices+1)) :
    (sourceMesh H.original).round j (H.skeleton.level i) = H.skeleton.level i := sourceMesh_fixes_vertex H i j

private theorem freeMeasure_round (D : Trial) {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) :
    (freeMeasure D).map (M.round j) = freeMeasure (roundedTrialV5 D M j) := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  exact (freeMeasure_rounded hs D.profile.property M j).symm

theorem roundedAddressMeasure_mapV5 (D : Trial) {k : ℕ} (H : HistoryTree k) (j : ℕ) :
    let M := sourceMesh H.original
    (addressRankMeasure D H.skeleton).map (fun b =>
      ((choiceAddress D H.skeleton b).1, M.round j (choiceAddress D H.skeleton b).2)) =
      addressMeasure (roundedTrialV5 D M j) H.skeleton := by
  intro M
  let T := H.skeleton
  let D' := roundedTrialV5 D M j
  let F (b : AddressChoice H.vertices) := ((choiceAddress D T b).1, M.round j (choiceAddress D T b).2)
  have hF : Measurable F := (measurable_choiceAddress D T).fst.prodMk
    ((M.measurable j).comp (measurable_choiceAddress D T).snd)
  let φ (D₀ : Trial) (w : ℝ) := freeQuantile D₀ w
  have hφ (D₀ : Trial) : Measurable (φ D₀) := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  have hφmap (D₀ : Trial) : (freeRanks D₀.s).map (φ D₀) = freeMeasure D₀ :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D₀.profile.val D₀.s
  have hcomp : (freeRanks D.s).map ((M.round j) ∘ φ D) = freeMeasure D' := by
    rw [← Measure.map_map (M.measurable j) (hφ D), hφmap, freeMeasure_round]
  have hF' := measurable_choiceAddress D' T
  rw [← addressRankMeasure_map D' T]
  change (addressRankMeasure D T).map F = _
  unfold addressRankMeasure
  rw [Measure.map_finset_sum' hF.aemeasurable, Measure.map_finset_sum' hF'.aemeasurable]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_add _ _ hF, Measure.map_add _ _ hF',
    Measure.map_smul _ hF.aemeasurable, Measure.map_smul _ hF'.aemeasurable,
    Measure.map_dirac' hF, Measure.map_dirac' hF']
  congr 1
  · simp only [F, choiceAddress, sourceMesh_retains_vertex, roundedTrial_cdf_vertex D H j i, T, M, D']
  · let L := {q : Level | legalAddress T (i,q)}
    have hL : MeasurableSet L := by
      change MeasurableSet {q : Level | q = T.level i ∨ q ∈ Ioo (T.level (T.parent i)) (T.level i)}
      exact (measurableSet_singleton _).union measurableSet_Ioo
    have hleg : ((M.round j) ∘ φ D) ⁻¹' L = (φ D) ⁻¹' L := by
      ext w
      exact sourceMesh_legalAddress_iff H i (φ D w) j
    have hPut : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice H.vertices)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    have hPair : Measurable (fun q : Level => (i,q)) := measurable_const.prodMk measurable_id
    rw [Measure.map_map hF hPut, Measure.map_map hF' hPut]
    change (((freeRanks D.s).restrict ((φ D) ⁻¹' L)).map
        ((fun q => (i,q)) ∘ ((M.round j) ∘ φ D))) =
      ((freeRanks D'.s).restrict ((φ D') ⁻¹' L)).map ((fun q => (i,q)) ∘ φ D')
    rw [← hleg, ← Measure.map_map hPair ((M.measurable j).comp (hφ D)),
      ← Measure.map_map hPair (hφ D'), ← Measure.restrict_map ((M.measurable j).comp (hφ D)) hL,
      ← Measure.restrict_map (hφ D') hL, hcomp, hφmap]

theorem finiteFiveRemainder_iff_pointwiseV5 :
    FiniteFiveRemainderV4 ↔ NumeratorRetainedFivePointwiseV4 := by
  constructor
  · intro h D K tag domain choices realized k H hk ζ color P
    exact (numeratorRetainedFiveScores_of_finiteRemainderV4 roundedRankSectionsV4 h
      D K tag domain choices realized k H hk ζ color P).1
  · intro h D K tag domain choices realized k H hk ζ color P x hx
    let η := sourceAxis ζ color x
    let M := sourceMesh H.original
    obtain ⟨_,_,hL⟩ := extendedMean_regularity domain
    have hr := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 η
    have ht := tendsto_roundedWithinEvaluation D (choices k H) η color P M hr hL.continuous
      ((realized k H hk).2 η color P) (roundedRankSectionsV4 D K tag domain choices realized k H hk η color P)
    have hd := (h D K tag domain choices realized k H hk ζ color P x hx).sub
      ((rounded_root_value _ hr M).mul (ht.const_mul (incidentVariance D / 2)))
    simpa only [withinPhysicalSlope,η,M,sub_self] using hd

end SKUpper.Marked.FiveScore
