module
public import SKUpper.Route.Marked.IncidentPhysicalRecordScore
public import SKUpper.MarkedAdapters.NativeIncidentRankIntegrabilityV5
public import SKUpper.MarkedAdapters.IncidentTraceOnRawLawV4
public import SKUpper.Route.Marked.NativeDefectPrice
public import SKUpper.Route.Marked.NativeFiveSiteSum
public import SKUpper.MarkedAdapters.NativeIncidentRankPayoffsV5
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory FourPapersCommon QuantitativePaper
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace SKUpper.Marked.IncidentSpatial
open SKUpper.Marked.FiveScore
open private measurable_readTreeTest from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

theorem physicalIncidentTrace_eq_rankedNumerator (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (P : SourceTest D k) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let S := incidentOnlyRow D ζ color 1
    let R := incidentOnlyRow D ζ color t
    let G := H.original
    let μ := rawLaw R G.level G.tree
    let W := fun z : RowRecord ((D.N-1)+2) k H => readTreeTest D G P z.2
    let F := fun i z => scaleRankedV5 (W z) (recordIncidentSlotsV5 D R color i H z)
    gaussianHeatTrace (incidentMask D color) (weightedTreeTest D S G P) t =
      (1/2 : ℝ) * (rootNormalizer R * ((incidentVariance D/(D.N-1 : ℕ)) *
        ∑ i, (D.s * rowTestValue D R G P + rankedSourceEvaluation D H.skeleton (expectRankedV5 μ (F i))))) := by
  intro S R G μ W F
  let T := H.skeleton
  let p := incidentMask D color
  let c := incidentVariance D/(D.N-1 : ℕ)
  have hR : AdmissibleRow R := PartialVarianceDirection.incident.admissible D K tag domain ζ color t
  let : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 _ _ hR).2.2.2.2.2.2.2 _ G.level G.tree
    G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hraw := gaussianHeatTrace_weightedTreeTest_eq_rawLawV4 D K tag domain ζ color G P ht
  dsimp only at hraw
  rw [hraw]
  apply congrArg ((1/2 : ℝ)*·)
  apply congrArg (rootNormalizer R * ·)
  let φ := fun i z => D.s * W z + rankedSourceEvaluation D T (F i z)
  have hf (i : Fin (D.N-1)) := integral_rankedSourceEvaluationV5 μ D T (F i)
    (recordIncidentSlots_jointIntegrableV5 D R hR color i H P μ)
  obtain ⟨C,hC⟩ := (Set.finite_range fun s => ‖P s‖).bddAbove
  have hW : Integrable W μ := Integrable.of_bound ((measurable_readTreeTest D G P).comp measurable_snd).aestronglyMeasurable
    C (.of_forall fun z => hC ⟨_,rfl⟩)
  have hi (i : Fin (D.N-1)) : Integrable (φ i) μ := (hW.const_mul D.s).add (hf i).1
  have hrow (z : RowRecord ((D.N-1)+2) k H) : selectedRawTracePayoffV4 D S G P p t z = c*∑ i, φ i z := by
    change W z * selectedLogTraceV4 p (completeContinuationLogV4 S G.level G.tree 0)
      (gaussianSelectedScale p t (WithLp.toLp 2 z.1)) z.2 = _
    have h := physicalIncidentRecordScore D K tag domain ζ color H hk t ht z
    change selectedLogTraceV4 p (completeContinuationLogV4 S G.level G.tree 0)
      (gaussianSelectedScale p t (WithLp.toLp 2 z.1)) z.2 =
      c*∑ i, (D.s+rankedSourceEvaluation D T (recordIncidentSlotsV5 D R color i H z)) at h
    rw [h]
    rw [mul_left_comm,Finset.mul_sum]
    apply congrArg (c*·)
    apply Finset.sum_congr rfl
    intro i _
    change W z*(D.s+rankedSourceEvaluation D T (recordIncidentSlotsV5 D R color i H z)) =
      D.s*W z+rankedSourceEvaluation D T (scaleRankedV5 (W z) (recordIncidentSlotsV5 D R color i H z))
    rw [rankedSourceEvaluation_scaleV5,mul_add,mul_comm (W z) D.s]
  rw [integral_congr_ae (.of_forall hrow),integral_const_mul]
  apply congrArg (c*·)
  change (∫ z, ∑ i : Fin (D.N-1), φ i z ∂μ) = _
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ z, D.s*W z+rankedSourceEvaluation D T (F i z) ∂μ) = _
  rw [integral_add (hW.const_mul D.s) (hf i).1, integral_const_mul,(hf i).2]
  rfl

open SKUpper.Route.MarkedHeat

theorem physicalIncidentTrace_nativePrice (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) (A : AddressedSource D H) (hA : CanonicalAppendGeometry A) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    let S := incidentOnlyRow D ζ color 1
    let R := incidentOnlyRow D ζ color x
    NativePayIntegrable A (incidentGraftValue D R P color) ∧
      gaussianHeatTrace (incidentMask D color) (weightedTreeTest D S H.original P) x =
      rootNormalizer R * (incidentVariance D / 2 * (D.s * rowTestValue D R H.original P +
        nativeFiveSum D A (incidentGraftValue D R P color))) := by
  intro S R
  let μ : Measure (RowRecord ((D.N-1)+2) k H) := rawLaw R H.original.level H.original.tree
  let n := D.N - 1
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := dom.2.1; dsimp [n]; omega)
  have hR : AdmissibleRow R := PartialVarianceDirection.incident.admissible D K tag dom ζ color x
  let prob : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 _ _ hR).2.2.2.2.2.2.2 _ H.original.level H.original.tree
    H.original.schedule.2.1 H.original.schedule.1 H.original.schedule.2.2
  let fin : IsFiniteMeasure μ := inferInstance
  let f : Fin n → AddressedAppend H → ℝ := fun i : Fin n => siteFeatureReceiptV5 D R P color i (H := H)
  let W := fun z : RowRecord ((D.N-1)+2) k H => readTreeTest D H.original P z.2
  let F := fun (i : Fin n) (z : RowRecord ((D.N-1)+2) k H) => scaleRankedV5 (W z) (recordIncidentSlotsV5 D R color i H z)
  have hsite (i : Fin n) := expectRanked_eq_nativeFive μ hk A (F i) (f i)
    (@recordIncidentSlots_jointIntegrableV5 D R hR color i k H P μ fin)
    (expectedIncidentSite_legalV5 D R hR H hk P color i A hA)
  have havg : incidentGraftValue D R P color (H := H) = fun C => (n:ℝ)⁻¹ * ∑ i, f i C := by
    funext C
    rw [incidentGraftValue,insertedIncident_siteAverageV5 D R hR P C color,div_eq_inv_mul]
    rfl
  have hpaid : nativeFiveSum D A (incidentGraftValue D R P color) =
      (n:ℝ)⁻¹ * ∑ i, nativeFiveSum D A (f i) := by
    rw [havg,nativeFiveSum_mul,nativeFiveSum_siteSum A f (fun i => (hsite i).1)]
  constructor
  · rw [havg]
    exact (NativePayIntegrable.siteSum A f (fun i => (hsite i).1)).const_mul _
  have ht := physicalIncidentTrace_eq_rankedNumerator D K tag dom ζ color H hk P x hx
  change _ = (1/2:ℝ) * (rootNormalizer R * ((incidentVariance D/(n:ℝ)) *
    ∑ i : Fin n, (D.s * rowTestValue D R H.original P + rankedSourceEvaluation D H.skeleton (expectRankedV5 μ (F i))))) at ht
  rw [ht,hpaid,Finset.sum_add_distrib]
  simp only [(show ∀ i, rankedSourceEvaluation D H.skeleton (expectRankedV5 μ (F i)) = nativeFiveSum D A (f i)
    from fun i => (hsite i).2),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end SKUpper.Marked.IncidentSpatial
