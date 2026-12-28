module
public import SKUpper.Route.Marked.IncidentPhysicalNumerator
public import SKUpper.Route.Marked.IncidentPhysicalRootTrace
public import SKUpper.MarkedAdapters.IncidentPhysicalAddressedTraceV5
import all SKUpper.MarkedAdapters.RetainedIndependentPairV4
import all SKUpper.MarkedAdapters.RankedRecordFubiniV5
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import SKUpper.Joint.ContractedMeets
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory FourPapersCommon QuantitativePaper
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace SKUpper.Marked.IncidentSpatial
open SKUpper.Route.MarkedHeat SKUpper.Marked.FiveScore
open private meets_two from SKUpper.MarkedAdapters.RetainedIndependentPairV4
open private branch_iterated from SKUpper.MarkedAdapters.RankedRecordFubiniV5
open private rootNormalizer_eq_selected_heat from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

private def independentPay (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (color : Fin 2) {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) (w : ℝ) : ℝ :=
  let Y := rawIndependentTest D (A.independent w) (sourcePairTest D color (fun _ => sourceRestOverlap D))
  rowTestValue D R Y.history.original Y.test

private theorem canonicalPair_eq_independentPay (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) (color : Fin 2) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hA : CanonicalAppendGeometry A) :
    (∫ w, rowTestValue D R (independentPairTreeV4 (freeQuantile D w))
      (fun σ => sourcePairTest D color (fun _ => sourceRestOverlap D)
        (freeQuantile D w) (σ 0) (σ 1)) ∂freeRanks D.s) =
    ∫ w, independentPay D R color A w ∂freeRanks D.s := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1-D.s))] with w hw
  let G := (A.independent w).original
  obtain ⟨z, _, hcut, _⟩ := hA.2.2.2.2.2 w hw
  have hmeet : meetLevel G.level (G.labels 0) (G.labels 1) = freeQuantile D w :=
    (sameOriginalTerminal_of_contraction _ _ _ _ ⟨(A.independent w).contraction⟩ 0 1).trans hcut
  symm
  change rowTestValue D R G _ = _
  apply rowTestValue_eq_of_labelled_meetsV4 D _ hR
  exact meets_two hmeet

private theorem incidentScore_eq_nativePrice (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (X : RawTreeTest D) (A : AddressedSource D X.history) (x : ℝ)
    (hp : NativePayIntegrable A (incidentGraftValue D (incidentOnlyRow D ζ color x) X.test color)) :
    let R := incidentOnlyRow D ζ color x
    PartialVarianceDirection.incident.score D ζ color X A x =
      incidentVariance D / 2 * (nativeFiveSum D A (incidentGraftValue D R X.test color) +
        D.s * (rowTestValue D R X.history.original X.test *
          ∫ w, independentPay D R color A w ∂freeRanks D.s)) := by
  intro R
  let T := X.history.skeleton
  let pay := incidentGraftValue D R X.test color (H := X.history)
  let V := rowTestValue D R X.history.original X.test
  let S := graftSlotsV5 A pay (fun w => V * independentPay D R color A w)
  change incidentVariance D / 2 * _ = _
  apply congrArg (incidentVariance D / 2 * ·)
  unfold sourceEvaluationFor
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  change rankedSourceEvaluation D T S = _
  let : IsFiniteMeasure (addressRankMeasure D T) := finite_addressRankMeasure D T
  have old (i l : Fin X.arity) : (if i = l then 0 else S.oldPair i l) =
      (if ne : i ≠ l then pay (A.oldPair i l ne) else 0) := by
    by_cases ne : i = l <;> simp [S, graftSlotsV5, ne]
  have hf := branch_iterated D T S hp.future
  have hs : (∫ a, ∫ b, pay (A.separate a b) ∂addressRankMeasure D T ∂addressRankMeasure D T) =
      ∫ p, pay (A.separate p.1 p.2) ∂(addressRankMeasure D T).prod (addressRankMeasure D T) :=
    (integral_prod (fun p => pay (A.separate p.1 p.2)) hp.separate).symm
  simp only [rankedSourceEvaluation, old, hf, nativeFiveSum]
  simp only [rankMask, S, graftSlotsV5, hs, integral_const_mul]
  rfl

theorem physicalAddressedIncidentTrace : SKUpper.Marked.IncidentSpatial.PhysicalAddressedTraceV5 := by
  intro D K tag dom ζ color X hk A hA x hx
  let R := incidentOnlyRow D ζ color x
  let S := incidentOnlyRow D ζ color 1
  let p := incidentMask D color
  let V := rowTestValue D R X.history.original X.test
  let Q := nativeFiveSum D A (incidentGraftValue D R X.test color)
  let U := ∫ w, independentPay D R color A w ∂freeRanks D.s
  have hR : AdmissibleRow R := PartialVarianceDirection.incident.admissible D K tag dom ζ color x
  obtain ⟨hp, hn⟩ := physicalIncidentTrace_nativePrice D K tag dom X.history hk ζ color X.test A hA x hx
  have hn' : gaussianHeatTrace p (weightedTreeTest D S X.history.original X.test) x =
      rootNormalizer R * (incidentVariance D / 2 * (D.s * V + Q)) := hn
  have hz : gaussianSelectedSpatialHeat p (rootWeight S) x = rootNormalizer R :=
    rootNormalizer_eq_selected_heat D ζ color hx (fun i => (hR.2.2.2 i).2.1.measurable)
  have hs : PartialVarianceDirection.incident.score D ζ color X A x =
      incidentVariance D / 2 * (Q + D.s * (V * U)) :=
    incidentScore_eq_nativePrice D ζ color X A x hp
  have hr := physicalIncidentRootTrace D K tag dom ζ color x hx
  dsimp only at hr
  rw [canonicalPair_eq_independentPay D R hR color A hA] at hr
  change gaussianHeatTrace p (rootWeight S) x =
    rootNormalizer R * (incidentVariance D / 2 * (D.s * (1 - U))) at hr
  change gaussianHeatTrace p (weightedTreeTest D S X.history.original X.test) x =
    PartialVarianceDirection.incident.score D ζ color X A x *
      gaussianSelectedSpatialHeat p (rootWeight S) x + V * gaussianHeatTrace p (rootWeight S) x
  rw [hn', hs, hz, hr]
  ring

theorem incidentNormalizedRetainedScores : SKUpper.Marked.IncidentNormalizedRetainedScoresV4 :=
  incidentRetained_fromAddressedTraceV5 physicalAddressedIncidentTrace

end SKUpper.Marked.IncidentSpatial
