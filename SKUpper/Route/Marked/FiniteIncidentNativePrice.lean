module
public import SKUpper.Route.Marked.NativeDefectPrice
public import SKUpper.Route.Marked.FiniteIncidentNumerator
public import SKUpper.Route.Marked.NativeFiveSiteSum
public import SKUpper.Route.Marked.NativeHeatReceiver
public import SKUpper.MarkedAdapters.NativeIncidentRankPayoffsV5
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped BigOperators Classical
open SKUpper.Marked SKUpper.Marked.IncidentSpatial SKUpper.Marked.FiveScore
namespace SKUpper.Route.MarkedHeat
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

theorem finiteIncidentAtomTrace_nativePrice (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    let M := sourceMesh H.original
    let E := roundedTrialV5 D M j
    let A := gridSource D H j
    let P := sourceSpinAtomV4 D σ
    let R := M.row (incidentOnlyRow D ζ color x) j
    NativePayIntegrable A (incidentGraftValue D R P color) ∧
      finiteIncidentAtomTraceV5 D H ζ color σ j x =
      rootNormalizer R * (incidentVariance D / 2 * (D.s * rowTestValue D R H.original P +
        nativeFiveSum E A (incidentGraftValue D R P color))) := by
  intro M E A P R
  let μ : Measure (RowRecord ((D.N-1)+2) k H) := rawLaw R H.original.level H.original.tree
  let n := D.N - 1
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := dom.2.1; dsimp [n]; omega)
  have hR : AdmissibleRow R := admissible_rounded _ (PartialVarianceDirection.incident.admissible D K tag dom ζ color x) M j
  let prob : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 _ _ hR).2.2.2.2.2.2.2 _ H.original.level H.original.tree
    H.original.schedule.2.1 H.original.schedule.1 H.original.schedule.2.2
  let fin : IsFiniteMeasure μ := inferInstance
  let f : Fin n → AddressedAppend H → ℝ := fun i : Fin n => siteFeatureReceiptV5 E R P color i (H := H)
  let W := fun z : RowRecord ((D.N-1)+2) k H => readTreeTest D H.original P z.2
  let F := fun (i : Fin n) (z : RowRecord ((D.N-1)+2) k H) => scaleRankedV5 (W z) (recordIncidentSlotsV5 E R color i H z)
  have hsite (i : Fin n) := expectRanked_eq_nativeFive μ hk A (F i) (f i)
    (@recordIncidentSlots_jointIntegrableV5 E R hR color i k H P μ fin)
    (expectedIncidentSite_legalV5 E R hR H hk P color i A (gridSource_geometry D H j))
  have havg : incidentGraftValue D R P color (H := H) = fun C => (n:ℝ)⁻¹ * ∑ i, f i C := by
    funext C
    rw [incidentGraftValue,insertedIncident_siteAverageV5 D R hR P C color,div_eq_inv_mul]
    rfl
  have hpaid : nativeFiveSum E A (incidentGraftValue D R P color) =
      (n:ℝ)⁻¹ * ∑ i, nativeFiveSum E A (f i) := by
    rw [havg,nativeFiveSum_mul,nativeFiveSum_siteSum A f (fun i => (hsite i).1)]
  constructor
  · rw [havg]
    exact (NativePayIntegrable.siteSum A f (fun i => (hsite i).1)).const_mul _
  have ht := finiteIncidentTrace_eq_rankedNumerator D K tag dom ζ color H hk σ j x hx
  change _ = (1/2:ℝ) * (rootNormalizer R * ((incidentVariance D/(n:ℝ)) *
    ∑ i : Fin n, (D.s * rowTestValue D R H.original P + rankedSourceEvaluation E H.skeleton (expectRankedV5 μ (F i))))) at ht
  rw [ht,hpaid,Finset.sum_add_distrib]
  simp only [(show ∀ i, rankedSourceEvaluation E H.skeleton (expectRankedV5 μ (F i)) = nativeFiveSum E A (f i)
    from fun i => (hsite i).2),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end SKUpper.Route.MarkedHeat
