module
public import SKUpper.MarkedAdapters.FiniteProfileRegularityV4
public import SKUpper.MarkedAdapters.IncidentTraceOnRawLawV4
public import SKUpper.MarkedAdapters.IncidentRawRecordTransferV4
import SKUpper.MarkedAdapters.IncidentRecordSpatialJetsV4
import SKUpper.MarkedAdapters.RetainedIndependentPairV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.MarkedAdapters.IncidentContinuationIntegralV4
import all SKUpper.MarkedAdapters.IncidentTraceOnRawLawV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory FourPapersCommon QuantitativePaper
open scoped ContDiff

set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

open private incident_energy_scale rowPotential_eq_of_terminalEnergy continuation_eq_of_terminalEnergy
  axis_apply_self row_at_entered_parameter measurable_readTreeTest rootWeight_heatBounds hasDerivWithinAt_selected_heat
  from SKUpper.MarkedAdapters.IncidentSpatialHeatV4
open private gaussianHeatBounds_mul_bounded_jets from SKUpper.MarkedAdapters.IncidentContinuationIntegralV4
open private selectedRawTracePayoff_controlV4 from SKUpper.MarkedAdapters.IncidentTraceOnRawLawV4
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

def finiteIncidentAtomNumeratorV5 (D : Trial) {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters)
    (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) (t : ℝ) : ℝ :=
  let M := sourceMesh H.original
  let R := M.row (incidentOnlyRow D ζ color t) j
  rootNormalizer R * rowTestValue D R (M.tree H.original j) (sourceSpinAtomV4 D σ)

def finiteIncidentAtomTraceV5 (D : Trial) {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters)
    (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) (t : ℝ) : ℝ :=
  let M := sourceMesh H.original
  let G := M.tree H.original j
  let R := M.row (incidentOnlyRow D ζ color t) j
  let S := M.row (incidentOnlyRow D ζ color 1) j
  (1 / 2 : ℝ) * (rootNormalizer R * ∫ z,
    selectedRawTracePayoffV4 D S G (sourceSpinAtomV4 D σ) (incidentMask D color) t z ∂rawLaw R G.level G.tree)

private theorem rounded_incident_record_and_weight (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1)
    (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) {d : ℕ} (q : ℕ → Level) (T : FiniteTerminalGenealogy d) :
    let R := M.row (incidentOnlyRow D ζ color t) j
    let S := M.row (incidentOnlyRow D ζ color 1) j
    let w := gaussianSelectedScale (incidentMask D color) t g
    rootWeight S w = rootWeight R g ∧
      treeContinuation S (WithLp.ofLp w) q T 0 = treeContinuation R (WithLp.ofLp g) q T 0 := by
  intro R S w
  have hμ : R.μ = S.μ := rfl
  have hs : R.s = S.s := rfl
  have hc : R.clock = S.clock := rfl
  have hE : rowEnergy R (WithLp.ofLp g) = rowEnergy S (WithLp.ofLp w) :=
    funext fun y => funext fun σ => incident_energy_scale D ζ color ht g y σ
  refine ⟨?_, (congrFun (continuation_eq_of_terminalEnergy hμ hs hc hE q T) 0).symm⟩
  have hP := rowPotential_eq_of_terminalEnergy hμ hc hE
  change Real.exp (S.s * rowPotential S (WithLp.ofLp w) 0 0) =
    Real.exp (R.s * rowPotential R (WithLp.ofLp g) 0 0)
  rw [← hs,← hP]

private theorem finiteAtom_weightedHeatBounds (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) {k : ℕ} (G : OriginalTree k) (σ : Fin k → SourceSpin D) :
    GaussianHeatBounds (weightedTreeTest D R G (sourceSpinAtomV4 D σ)) := by
  let P := sourceSpinAtomV4 D σ
  let Q := readTreeTest D G P
  have hQ (y : RowRecords ((D.N-1)+2) G.tree) : ‖Q y‖ ≤ 1 := by
    unfold Q readTreeTest P sourceSpinAtomV4
    split <;> simp
  obtain ⟨hs,C,hC,hb⟩ := continuation_integral_jetsV4 R hR G.level G.schedule.1 G.tree 0 Q
    (measurable_readTreeTest D G P) 1 zero_le_one hQ continuationSpatialLogControlV4
  exact gaussianHeatBounds_mul_bounded_jets (rootWeight R) _
    (rootWeight_heatBounds R (fun i => (hR.2.2.2 i).2.1)) hs C hC hb

private theorem finiteIncidentAtom_value_eq_heat (D : Trial) {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters)
    (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hR : AdmissibleRow ((sourceMesh H.original).row (incidentOnlyRow D ζ color t) j)) :
    let M := sourceMesh H.original
    let S := M.row (incidentOnlyRow D ζ color 1) j
    gaussianSelectedSpatialHeat (incidentMask D color)
      (weightedTreeTest D S (M.tree H.original j) (sourceSpinAtomV4 D σ)) t =
        finiteIncidentAtomNumeratorV5 D H ζ color σ j t := by
  intro M S
  let m := (D.N-1)+2
  let G := M.tree H.original j
  let P := sourceSpinAtomV4 D σ
  let R := M.row (incidentOnlyRow D ζ color t) j
  let W := gaussianSelectedScale (incidentMask D color) t
  let F : RawSample m G.tree → ℝ := fun z => readTreeTest D G P z.2
  have hm : Measurable F := (measurable_readTreeTest D G P).comp measurable_snd
  have hF (z : RawSample m G.tree) : ‖F z‖ ≤ 1 := by
    unfold F readTreeTest P sourceSpinAtomV4
    split <;> simp
  calc
    _ = ∫ g : EuclideanSpace ℝ (Edge m), rootWeight R g *
        (∫ y, F (WithLp.ofLp g,y) ∂treeContinuation R (WithLp.ofLp g) G.level G.tree 0) ∂stdGaussian _ := by
      unfold gaussianSelectedSpatialHeat
      apply integral_congr_ae
      exact .of_forall fun g => by
        obtain ⟨hz,hl⟩ := rounded_incident_record_and_weight D ζ color M j ht g G.level G.tree
        change rootWeight S (W g) * (∫ y, F (WithLp.ofLp g,y) ∂treeContinuation S (WithLp.ofLp (W g)) G.level G.tree 0) = _
        rw [show rootWeight S (W g) = rootWeight R g from hz,
          show treeContinuation S (WithLp.ofLp (W g)) G.level G.tree 0 = _ from hl]
    _ = _ := weightedRawRecord_integralV4 R hR G.level G.schedule.1 G.tree F hm 1 hF

private theorem finiteIncidentAtom_trace_eq_heat (D : Trial) {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters)
    (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hR : AdmissibleRow ((sourceMesh H.original).row (incidentOnlyRow D ζ color t) j))
    (hS : AdmissibleRow ((sourceMesh H.original).row (incidentOnlyRow D ζ color 1) j)) :
    let M := sourceMesh H.original
    let S := M.row (incidentOnlyRow D ζ color 1) j
    gaussianHeatTrace (incidentMask D color) (weightedTreeTest D S (M.tree H.original j) (sourceSpinAtomV4 D σ)) t =
      finiteIncidentAtomTraceV5 D H ζ color σ j t := by
  intro M S
  let m := (D.N-1)+2
  let G := M.tree H.original j
  let P := sourceSpinAtomV4 D σ
  let R := M.row (incidentOnlyRow D ζ color t) j
  let p := incidentMask D color
  let W := gaussianSelectedScale p t
  let F := selectedRawTracePayoffV4 D S G P p t
  obtain ⟨hm,C,hC⟩ := selectedRawTracePayoff_controlV4 D S hS G P p t
  rw [gaussianHeatTrace_weightedTreeTest_eqV4 D S hS G P p t]
  apply congrArg (fun a : ℝ => (1/2 : ℝ) * a)
  calc
    _ = ∫ g : EuclideanSpace ℝ (Edge m), rootWeight R g *
        (∫ y, F (WithLp.ofLp g,y) ∂treeContinuation R (WithLp.ofLp g) G.level G.tree 0) ∂stdGaussian _ := by
      apply integral_congr_ae
      exact .of_forall fun g => by
        obtain ⟨hz,hl⟩ := rounded_incident_record_and_weight D ζ color M j ht g G.level G.tree
        change rootWeight S (W g) * (∫ y, readTreeTest D G P y *
          selectedLogTraceV4 p (completeContinuationLogV4 S G.level G.tree 0) (W g) y
            ∂treeContinuation S (WithLp.ofLp (W g)) G.level G.tree 0) = _
        rw [show rootWeight S (W g) = rootWeight R g from hz,
          show treeContinuation S (WithLp.ofLp (W g)) G.level G.tree 0 = _ from hl]
        simp only [F,selectedRawTracePayoffV4,WithLp.toLp_ofLp,W,R]
    _ = _ := weightedRawRecord_integralV4 R hR G.level G.schedule.1 G.tree F hm C hC

theorem finiteIncidentAtomHeatV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters)
    (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (finiteIncidentAtomNumeratorV5 D H ζ color σ j)
      (finiteIncidentAtomTraceV5 D H ζ color σ j t) (Icc 0 1) t := by
  let M := sourceMesh H.original
  let R := fun u => M.row (incidentOnlyRow D ζ color u) j
  let G := M.tree H.original j
  let P := sourceSpinAtomV4 D σ
  have hr (u : ℝ) : AdmissibleRow (R u) := admissible_rounded _
    (PartialVarianceDirection.incident.admissible D K tag domain ζ color u) M j
  have hD := hasDerivWithinAt_selected_heat (incidentMask D color) (weightedTreeTest D (R 1) G P)
    (finiteAtom_weightedHeatBounds D (R 1) (hr 1) G σ) ht
  rw [finiteIncidentAtom_trace_eq_heat D H ζ color σ j ht (hr t) (hr 1)] at hD
  exact hD.congr_of_mem (fun u hu => (finiteIncidentAtom_value_eq_heat D H ζ color σ j hu (hr u)).symm) ht

theorem finiteIncidentAtomNumerator_at_sourceAxisV5 (D : Trial) {k : ℕ} (H : HistoryTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    finiteIncidentAtomNumeratorV5 D H (sourceAxis ζ color t) color σ j t =
      profileMoment D H ζ color (sourceSpinAtomV4 D σ) j t := by
  have hAxis : (sourceAxis ζ color t color : ℝ) = t := axis_apply_self ζ color ht
  have hRow : incidentOnlyRow D (sourceAxis ζ color t) color t = twoProbeRow D (sourceAxis ζ color t) :=
    (congrArg (incidentOnlyRow D (sourceAxis ζ color t) color) hAxis.symm).trans
      (row_at_entered_parameter D (sourceAxis ζ color t) color)
  unfold finiteIncidentAtomNumeratorV5 profileMoment
  rw [hRow]

end SKUpper.Marked.IncidentSpatial
