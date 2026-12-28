module
public import SKUpper.Route.Marked.IncidentRecordScore
public import SKUpper.MarkedAdapters.FiniteIncidentAtomHeatV5
public import SKUpper.MarkedAdapters.NativeIncidentRankIntegrabilityV5
public import SKUpper.MarkedAdapters.IncidentTraceOnRawLawV4
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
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
open private sourceMesh_tree_eq from SKUpper.MarkedAdapters.RetainedFiveGaussianV4
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private measurable_readTreeTest from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

theorem finiteIncidentTrace_eq_rankedNumerator (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (σ : Fin k → SourceSpin D) (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let M := sourceMesh H.original
    let E := roundedTrialV5 D M j
    let P := sourceSpinAtomV4 D σ
    let R := M.row (incidentOnlyRow D ζ color t) j
    let G := H.original
    let μ := rawLaw R G.level G.tree
    let W := fun z : RowRecord ((D.N-1)+2) k H => readTreeTest D G P z.2
    let F := fun i z => scaleRankedV5 (W z) (recordIncidentSlotsV5 E R color i H z)
    finiteIncidentAtomTraceV5 D H ζ color σ j t =
      (1/2 : ℝ) * (rootNormalizer R * ((incidentVariance D/(D.N-1 : ℕ)) *
        ∑ i, (D.s * rowTestValue D R G P + rankedSourceEvaluation E H.skeleton (expectRankedV5 μ (F i))))) := by
  intro M E P R G μ W F
  let S := M.row (incidentOnlyRow D ζ color 1) j
  let T := H.skeleton
  let p := incidentMask D color
  let c := incidentVariance D/(D.N-1 : ℕ)
  have hR : AdmissibleRow R := admissible_rounded _ (PartialVarianceDirection.incident.admissible D K tag domain ζ color t) M j
  let : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 _ _ hR).2.2.2.2.2.2.2 _ G.level G.tree
    G.schedule.2.1 G.schedule.1 G.schedule.2.2
  dsimp only [finiteIncidentAtomTraceV5]
  rw [sourceMesh_tree_eq]
  apply congrArg ((1/2 : ℝ)*·)
  apply congrArg (rootNormalizer R * ·)
  let φ := fun i z => D.s * W z + rankedSourceEvaluation E T (F i z)
  have hf (i : Fin (D.N-1)) := integral_rankedSourceEvaluationV5 μ E T (F i)
    (recordIncidentSlots_jointIntegrableV5 E R hR color i H P μ)
  obtain ⟨C,hC⟩ := (Set.finite_range fun s => ‖P s‖).bddAbove
  have hW : Integrable W μ := Integrable.of_bound ((measurable_readTreeTest D G P).comp measurable_snd).aestronglyMeasurable
    C (.of_forall fun z => hC ⟨_,rfl⟩)
  have hi (i : Fin (D.N-1)) : Integrable (φ i) μ := (hW.const_mul D.s).add (hf i).1
  have hrow (z : RowRecord ((D.N-1)+2) k H) : selectedRawTracePayoffV4 D S G P p t z = c*∑ i, φ i z := by
    change W z * selectedLogTraceV4 p (completeContinuationLogV4 S G.level G.tree 0)
      (gaussianSelectedScale p t (WithLp.toLp 2 z.1)) z.2 = _
    have h := finiteIncidentRecordScore D K tag domain ζ color H hk j t ht z
    change selectedLogTraceV4 p (completeContinuationLogV4 S G.level G.tree 0)
      (gaussianSelectedScale p t (WithLp.toLp 2 z.1)) z.2 =
      c*∑ i, (D.s+rankedSourceEvaluation E T (recordIncidentSlotsV5 E R color i H z)) at h
    rw [h]
    rw [mul_left_comm,Finset.mul_sum]
    apply congrArg (c*·)
    apply Finset.sum_congr rfl
    intro i _
    change W z*(D.s+rankedSourceEvaluation E T (recordIncidentSlotsV5 E R color i H z)) =
      D.s*W z+rankedSourceEvaluation E T (scaleRankedV5 (W z) (recordIncidentSlotsV5 E R color i H z))
    rw [rankedSourceEvaluation_scaleV5,mul_add,mul_comm (W z) D.s]
  rw [integral_congr_ae (.of_forall hrow),integral_const_mul]
  apply congrArg (c*·)
  change (∫ z, ∑ i : Fin (D.N-1), φ i z ∂μ) = _
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ z, D.s*W z+rankedSourceEvaluation E T (F i z) ∂μ) = _
  rw [integral_add (hW.const_mul D.s) (hf i).1, integral_const_mul,(hf i).2]
  rfl

end SKUpper.Marked.IncidentSpatial
