module
public import SKUpper.Route.OriginalThermalNativeProvider
public import SKUpper.Route.MeasuredProtectedComponents
public import SKUpper.Route.ProtectedRecordBudget
public import SKUpper.Statements.III.PairedRecoveryThermalExteriorChartsV7
import SKUpper.Joint.HardSelectedSiteAgreementV6
import all SKUpper.Route.ThermalPhaseSchedule
import all SKUpper.Assemblies.III.PairedSignedPartition
import all SKUpper.Assemblies.III.PairedReservedFreshV6
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators

namespace SKUpper.Route

namespace QuadraticPhaseSchedule

open ThermalPhaseSchedule (Exterior phaseFamily phaseAppends connected selection selection_appends)
open Marked.NativeSchedule (AllGeometry scheduledRows)

open private ThermalPhaseSchedule.moved ThermalPhaseSchedule.earlier
  ThermalPhaseSchedule.physical_on_template ThermalPhaseSchedule.scalar_on_template
  ThermalPhaseSchedule.section_five_pos from SKUpper.Route.ThermalPhaseSchedule
open private ProtectedReuseChoiceV2.wholeParts ProtectedReuseChoiceV2.physicalComponentMoment_split
  from SKUpper.Assemblies.III.PairedSignedPartition
open private ReservedClassSeven.scalarSourceCumulant_abs_six from SKUpper.Assemblies.III.PairedReservedFreshV6
open private physicalComponentMoment_abs_leV4 from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
open private reservedSourceWeightBound from SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4

set_option backward.isDefEq.respectTransparency false

private theorem wholeParts_eq_raw (D : Trial) (q : Level) {H : HistoryTree 4}
    (X : ConnectedSummand H) :
    ProtectedReuseChoiceV2.wholeParts (physicalComponentMoment (D := D) q X) =
      physicalSourceMoment D X 2 3 (protectedValue q X) :=
  (ProtectedReuseChoiceV2.physicalComponentMoment_split D q X
    (fun a b p => integrable_protectedRecordPart q X a b p)).2

private theorem raw_abs_le (D : Trial) (q : Level) {H : HistoryTree 4}
    (X : ConnectedSummand H) :
    |physicalSourceMoment D X 2 3 (protectedValue q X)| ≤ 64 := by
  have h (a b : OverlapPart) :=
    physicalComponentMoment_abs_leV4 D Marked.normalizedRowLawsV3.1 q X a b .whole
  rw [← wholeParts_eq_raw, ProtectedReuseChoiceV2.wholeParts]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ (16 + 16) + (16 + 16) :=
      add_le_add ((abs_add_le _ _).trans (add_le_add (h .prefix .prefix) (h .prefix .thermal)))
        ((abs_add_le _ _).trans (add_le_add (h .thermal .prefix) (h .thermal .thermal)))
    _ = 64 := by norm_num

private def term (D : Trial) (q : Level) {H : HistoryTree 4}
    (X : ConnectedSummand H) : ℝ :=
  scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 2 3 (protectedValue q X)

private def readout {D : Trial} (F : ScheduledAppends D Exterior 4) : ScheduledMoveRows.Readout F :=
  fun z u v => sourcePrefactor D true * term D z.val.2 ((connected F z).summand u v)

private theorem readout_of_append {D : Trial} {H : HistoryTree 4} (q : Level)
    {A A' : AddressedAppend H} {B : AddressedAppend A.after} {B' : AddressedAppend A'.after}
    (h₁ : A = A') (h₂ : HEq B B') :
    term D q (joinSummand A B) = term D q (joinSummand A' B') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

private theorem measurable_term {D : Trial} {choices : SourceChoices D}
    {F : Marked.NativeSchedule.HistoryFamily Exterior 4} (J : Marked.NativeSchedule.RowIndex choices F)
    (hρ : 0 < D.ρ) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) :
    Measurable (fun p : J.secondFiber => term D (ThermalPhaseSchedule.earlier J p) (ThermalPhaseSchedule.moved J p)) := by
  simp_rw [term, ← wholeParts_eq_raw, ProtectedReuseChoiceV2.wholeParts]
  have h (a b : OverlapPart) := ThermalPhaseSchedule.physical_on_template J hρ a b .whole
  exact (ThermalPhaseSchedule.scalar_on_template J scalar variance).mul
    (((h .prefix .prefix).add (h .prefix .thermal)).add
      ((h .thermal .prefix).add (h .thermal .thermal)))

private theorem maskedReadout_measurable {D : Trial} {choices : SourceChoices D}
    {F : Marked.NativeSchedule.HistoryFamily Exterior 4} (J : Marked.NativeSchedule.RowIndex choices F)
    (g : AllGeometry choices) (hρ : 0 < D.ρ) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) :
    Measurable ((J.row g).occupied.indicator (fun z =>
      readout (Marked.NativeSchedule.pipeline choices g F) z.1.1 ((J.row g).firstMove z.1.1 z.1.2)
        ((J.row g).secondMove z.1.1 z.1.2 z.2))) := by
  let f (z : (Exterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    readout (Marked.NativeSchedule.pipeline choices g F) z.1.1 ((J.row g).firstMove z.1.1 z.1.2)
      ((J.row g).secondMove z.1.1 z.1.2 z.2)
  have h (z : J.occupied) : f z.val = sourcePrefactor D true *
      term D (ThermalPhaseSchedule.earlier J (J.lift z)) (ThermalPhaseSchedule.moved J (J.lift z)) := by
    let p := J.lift z
    have hs : p ∈ J.support := J.lift_support z
    have hz : J.flatten p = z.val := J.flatten_lift z
    change f z.val = sourcePrefactor D true * term D (ThermalPhaseSchedule.earlier J p) (ThermalPhaseSchedule.moved J p)
    rw [← hz]
    exact congrArg (sourcePrefactor D true * ·) (readout_of_append (ThermalPhaseSchedule.earlier J p)
      (J.row_firstAppend_flatten g p hs.1) (J.row_secondAppend_flatten g p hs.1 hs.2.1))
  have hm : Measurable (fun z : J.occupied => f z.val) := by
    simp_rw [h]
    exact ((measurable_term J hρ scalar variance).comp J.measurable_lift).const_mul _
  have hd := hm.dite (measurable_const (a := (0 : ℝ))) J.measurableSet_occupied
  convert hd using 1
  funext z
  by_cases hz : z ∈ J.occupied <;> simp [Marked.NativeSchedule.RowIndex.row, f, hz]

private theorem density_bound {D : Trial} {F : ScheduledAppends D Exterior 4}
    (rows : ScheduledMoveRows D F) (scalar : PrivateForkGeometry.PrivateForkScalarRowOnV6 D)
    (i : Fin rows.rowCount) (y : (Exterior × (ℝ × ℝ)) × (ℝ × ℝ)) :
    |rows.density (readout F) i y| ≤ 576 * (|sourcePrefactor D true| * (6 * 64)) := by
  let row := rows.cell i
  by_cases hy : y ∈ row.occupied
  · let u := row.firstMove y.1.1 y.1.2
    let v := row.secondMove y.1.1 y.1.2 y.2
    let M : Marked.SourceMoves D 4 := ⟨F.base y.1.1,F.first y.1.1,u,F.second y.1.1 u,v⟩
    unfold ScheduledMoveRows.density
    rw [indicator_of_mem hy, abs_mul]
    refine mul_le_mul (reservedSourceWeightBound M) ?_ (abs_nonneg _) (by norm_num)
    simp only [readout, term, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (ReservedClassSeven.scalarSourceCumulant_abs_six scalar _) (raw_abs_le D _ _)
      (abs_nonneg _) (by norm_num)) (abs_nonneg _)
  · unfold ScheduledMoveRows.density
    rw [indicator_of_notMem hy, abs_zero]
    positivity

private theorem selected_eq_native {D : Trial} (choices : SourceChoices D)
    (g : AllGeometry choices) (tied : Bool) (z : Exterior) :
    pairedQuadraticPhaseV5 (selection choices g) tied z.val =
      ScheduledMoveRows.nativeValue (phaseAppends choices g (!tied))
        (readout (phaseAppends choices g (!tied))) z := by
  let F := phaseAppends choices g (!tied)
  let A := selection choices g z.val.1 z.val.2 z.property.1 z.property.2.1 z.property.2.2
  have hxy : 0 < z.val.2 ∧ z.val.2 < z.val.1 ∧ z.val.1 < 1 := z.property
  have phase : pairedQuadraticPhaseV5 (selection choices g) tied z.val =
      protectedQuadraticWith D z.val.2 (A.originalAppendV6 (!tied)).val := by
    cases tied
    · change pairedQuadraticPhaseV5 (selection choices g) false z.val =
        protectedQuadraticWith D z.val.2 (A.originalAppendV6 true).val
      simp [pairedQuadraticPhaseV5, protectedReuseOnV2, hxy, A,
        ProtectedReuseChoiceV2.originalAppendV6]
    · change pairedQuadraticPhaseV5 (selection choices g) true z.val =
        protectedQuadraticWith D z.val.2 (A.originalAppendV6 false).val
      simp [pairedQuadraticPhaseV5, protectedReuseOnV2, hxy, A,
        ProtectedReuseChoiceV2.originalAppendV6]
  rw [phase, selection_appends choices g (!tied) z]
  change sourcePrefactor D true * (connected F z).integral
    (fun u v => term D z.val.2 ((connected F z).summand u v)) =
    (connected F z).integral (readout F z)
  exact (connectedAppendsIntegral_const_mulV4 (connected F z)
    (fun u v => term D z.val.2 ((connected F z).summand u v)) (sourcePrefactor D true)).symm

theorem phase_eq_of_selection {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (A B : ProtectedReuseSelectionV2 D) (tied : Bool) :
    pairedQuadraticPhaseV5 A tied = pairedQuadraticPhaseV5 B tied := by
  funext z
  by_cases hz : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1
  · let a := A z.1 z.2 hz.1 hz.2.1 hz.2.2
    let b := B z.1 z.2 hz.1 hz.2.1 hz.2.2
    have equal (p q : Level) (hq : 0 < q) (hpq : q ≤ p) (hp : p < 1)
        (X Y : protectedAppendsChoice D p q) :
        protectedQuadraticWith D q X.val = protectedQuadraticWith D q Y.val := by
      have known (T : protectedAppendsChoice D p q) := orderedQuadratic_eq_protectedPacketV14
        reservedStrictClassTransportSpanV14_of_nativePaddingV15 Marked.trialVarianceTransportV4
        Marked.matchLabelledAncestorLevelsV3 domain hq hpq hp T
      exact (known X).symm.trans (known Y)
    cases tied
    · simpa [pairedQuadraticPhaseV5, protectedReuseOnV2, hz, a, b] using
        equal z.1 z.2 hz.1 hz.2.1.le hz.2.2 a.strict b.strict
    · simpa [pairedQuadraticPhaseV5, protectedReuseOnV2, hz, a, b] using
        equal z.2 z.2 hz.1 le_rfl (hz.2.1.trans hz.2.2) a.tied b.tied
  · simp [pairedQuadraticPhaseV5, protectedReuseOnV2, hz]

private theorem evaluate_phase {D : Trial} (choices : SourceChoices D)
    (g : AllGeometry choices) (target : ProtectedReuseSelectionV2 D)
    {K : Constants D.β} {tag : TrialClass} (domain : SectionFive D K tag) (tied : Bool) :
    let F := phaseFamily (!tied)
    let R := scheduledRows choices g F
    let f := readout (Marked.NativeSchedule.pipeline choices g F)
    (∀ i, Measurable (R.density f i)) ∧
      (∀ z : Exterior, pairedQuadraticPhaseV5 target tied z.val = R.evaluate f z) := by
  let F := phaseFamily (!tied)
  let R := scheduledRows choices g F
  let f := readout (Marked.NativeSchedule.pipeline choices g F)
  let _ := Fintype.ofFinite (Marked.NativeSchedule.RowIndex choices F)
  let e := Fintype.equivFin (Marked.NativeSchedule.RowIndex choices F)
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance
    Marked.trialVarianceTransportV4 domain
  have hm : ∀ i : Fin R.rowCount, Measurable ((R.cell i).occupied.indicator (fun z =>
      f z.1.1 ((R.cell i).firstMove z.1.1 z.1.2) ((R.cell i).secondMove z.1.1 z.1.2 z.2))) :=
    fun i => maskedReadout_measurable (e.symm i) g (ThermalPhaseSchedule.section_five_pos domain)
      scalar.admissible scalar.monotone.measurable
  have hs := Marked.NativeSchedule.scheduledRows_supports_of_masked choices g F f hm
    (fun i => ⟨_, density_bound R scalar i⟩)
  refine ⟨hs.measurableDensity, fun z => ?_⟩
  rw [phase_eq_of_selection domain target (selection choices g) tied]
  exact (selected_eq_native choices g tied z).trans (hs.expands z)

theorem charts {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (target : ProtectedReuseSelectionV2 D) (tied : Bool) :
    Nonempty (PairedAppendExteriorChartV5 D (pairedQuadraticPhaseV5 target tied)) := by
  let native (k : ℕ) (H : HistoryTree k) :=
    SourceConstruction.sourceGeometryNative D H
      (Nat.zero_lt_of_lt (H.original.labels.symm (SKUpper.firstLeaf H.original.tree)).isLt)
  let choices : SourceChoices D := fun k H => (native k H).choose
  let g : AllGeometry choices := fun k H => (native k H).choose_spec
  let F := phaseFamily (!tied)
  let R := scheduledRows choices g F
  let f := readout (Marked.NativeSchedule.pipeline choices g F)
  obtain ⟨hm, hin⟩ := evaluate_phase choices g target domain tied
  refine ⟨scheduledMoveRowsExteriorChart R f (pairedQuadraticPhaseV5 target tied) hm hin ?_⟩
  intro x hx
  have h : ¬ (0 < x.2 ∧ x.2 < x.1 ∧ x.1 < 1) := hx
  simp [pairedQuadraticPhaseV5, protectedReuseOnV2, h]

end QuadraticPhaseSchedule

theorem pairedRecoveryExteriorCharts_of_native {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (domain : SectionFive D K tag) (target : ProtectedReuseSelectionV2 D) :
    PairedRecoveryExteriorChartsOnV5 D target :=
  ⟨QuadraticPhaseSchedule.charts domain target,
    reservedExteriorCharts_of_nativeExpansion
      (fun _ choices g F f => Marked.NativeSchedule.nativeValue_eq_scheduledEvaluate choices g F f)
      domain target⟩

theorem pairedRecoveryThermalExteriorChartsV7_of_exterior
    (core : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
      ∃ (source : SourceChoices D) (realized : RealizedSourceChoices D source),
        PairedExteriorChartsOnV5 D (protectedReuseSelectionOfRealizedV6 D source realized)) :
    PairedRecoveryThermalExteriorChartsV7Statement := by
  intro D K tag domain
  obtain ⟨source, realized, exterior⟩ := core D K tag domain
  exact ⟨source, realized, exterior, pairedRecoveryExteriorCharts_of_native domain.2.2 _,
    pairedOriginalThermalChartsV6_of_nativeSchedule D K tag domain source realized⟩

end SKUpper.Route
