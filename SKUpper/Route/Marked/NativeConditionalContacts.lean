module
public import SKUpper.Route.Marked.PhysicalRankedContacts
public import SKUpper.Route.Marked.WeightedRankRecords

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical
open SKUpper.Marked SKUpper.Marked.IncidentSpatial SKUpper.Marked.FiveScore
namespace SKUpper.Route.MarkedHeat

theorem physicalContacts_expectation_eq_native {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Trial) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (j : ℕ) (W : Ω → ℝ)
    (C : Ω → FiveContactValues H.vertices k) (A : AddressedSource (roundedTrialV5 D (sourceMesh H.original) j) H)
    (pay : AddressedAppend H → ℝ) :
    let E := roundedTrialV5 D (sourceMesh H.original) j
    let F := fun z => scaleRankedV5 (W z) (rankedContactTable E H.skeleton (C z))
    JointRankIntegrableV5 μ E H.skeleton F →
      LegalRankAgreementV5 E H.skeleton (expectRankedV5 μ F) (graftSlotsV5 A pay (fun _ => 0)) →
        Integrable (fun z => W z * fivePhysicalContacts E H.skeleton (C z)) μ ∧
          (∫ z, W z * fivePhysicalContacts E H.skeleton (C z) ∂μ) = nativeFiveSum E A pay := by
  intro E F hj legal
  have hi := integral_rankedSourceEvaluationV5 μ E H.skeleton F hj
  have hp := expectRanked_eq_nativeFive μ hk A F pay hj legal
  have hw (z : Ω) : W z * fivePhysicalContacts E H.skeleton (C z) = rankedSourceEvaluation E H.skeleton (F z) := by
    rw [fivePhysicalContacts_eq_ranked D H hk j (C z),rankedSourceEvaluation_scaleV5]
  exact ⟨hi.1.congr (.of_forall fun z => (hw z).symm),
    (integral_congr_ae (.of_forall hw)).trans (hi.2.trans hp.2)⟩

end SKUpper.Route.MarkedHeat
