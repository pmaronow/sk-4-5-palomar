module
public import SKUpper.Route.Marked.NativeConditionalContacts
public import SKUpper.Route.Marked.NativeClockWeights

@[expose] public section
noncomputable section
open Set MeasureTheory QuantitativePaper FourPapersCommon
open scoped Classical
open SKUpper.Marked SKUpper.Marked.IncidentSpatial SKUpper.Marked.FiveScore
set_option backward.isDefEq.respectTransparency false
namespace SKUpper.Route.MarkedHeat

theorem clockNativeContactIntegral_eq_nativeFive (D : Trial) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (j : ℕ) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (P : SourceTest D k) (color : Fin 2)
    (A : AddressedSource (roundedTrialV5 D (sourceMesh H.original) j) H) (geo : CanonicalAppendGeometry A) :
    let E := roundedTrialV5 D (sourceMesh H.original) j
    let μ := rawLaw R H.original.level H.original.tree
    Integrable (fun z : RowRecord ((D.N-1)+2) k H => readTreeTest D H.original P z.2 *
      fivePhysicalContacts E H.skeleton (clockRecordContacts D R H color z)) μ ∧
    clockNativeContactIntegral D E R H P color = nativeFiveSum E A (clockGraftValue D R P color) := by
  intro E μ
  let prob : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 _ _ hR).2.2.2.2.2.2.2 _ H.original.level H.original.tree
    H.original.schedule.2.1 H.original.schedule.1 H.original.schedule.2.2
  let fin : IsFiniteMeasure μ := inferInstance
  let V := sourceProbeFeature D color
  let T := H.skeleton
  let W := fun z : RowRecord ((D.N-1)+2) k H => readTreeTest D H.original P z.2
  let C := clockRecordContacts D R H color
  let G := clockRankWeights D E H
  let F := fun z : RowRecord ((D.N-1)+2) k H => scaleRankedV5 (W z) (recordFeatureSlots E R V H z)
  have hu (s) : ‖V s‖ ≤ 1 := by simp [V,sourceProbeFeature,Real.norm_eq_abs]
  have base := @recordFeatureSlots_jointIntegrable E R hR V hu k H P μ fin
  have hj := jointRankIntegrable_mul μ E T F G base (clockRankWeights_bounded D E H)
  have he : (fun z => scaleRankedV5 (W z) (rankedContactTable E T (C z))) = fun z => rankMul (F z) G := by
    funext z
    have eq : rankedContactTable E T (C z) = rankMul (recordFeatureSlots E R V H z) G := by
      simp only [C,T,V,G,clockRecordContacts,rankedContactTable,clockRankWeights,recordFeatureSlots,rankedRecordSlotsV5,
        rankMul,mul_zero]
    rw [eq,scale_rankMul]
  apply physicalContacts_expectation_eq_native μ D H hk j W C A (clockGraftValue D R P color)
  · rw [he]
    exact hj
  · rw [he,expect_rankMul]
    exact clockRankWeights_legal D H hk j R hR P color A geo

end SKUpper.Route.MarkedHeat
