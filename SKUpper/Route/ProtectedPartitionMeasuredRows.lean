module
public import SKUpper.Route.SignedReusePhaseSchedule
public import SKUpper.Route.ScheduledSignedSections
import all SKUpper.Route.ThermalPhaseSchedule
import all SKUpper.Route.QuadraticPhaseSchedule
import all SKUpper.Route.SignedReusePhaseSchedule
import all SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import all SKUpper.Assemblies.III.PairedReservedFreshV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped BigOperators Classical

namespace SKUpper.Route

open ThermalPhaseSchedule (Exterior phaseFamily connected)
open Marked.NativeSchedule (AllGeometry scheduledRows)

open private ThermalPhaseSchedule.term_eq_parts ThermalPhaseSchedule.term_measurable
  ThermalPhaseSchedule.scalar_on_template ThermalPhaseSchedule.moved ThermalPhaseSchedule.earlier
  ThermalPhaseSchedule.firstPair ThermalPhaseSchedule.secondPair ThermalPhaseSchedule.section_five_pos
  from SKUpper.Route.ThermalPhaseSchedule
open private QuadraticPhaseSchedule.raw_abs_le from SKUpper.Route.QuadraticPhaseSchedule
open private SignedReusePhaseSchedule.raw_on_template from SKUpper.Route.SignedReusePhaseSchedule
open private transportHistory_originCode originCode joinSummand
  from SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
open private physicalComponentMoment_abs_leV4 from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
open private reservedSourceWeightBound from SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
open private ReservedClassSeven.scalarSourceCumulant_abs_six from SKUpper.Assemblies.III.PairedReservedFreshV6

set_option backward.isDefEq.respectTransparency false

def protectedPartitionPayoff (D : Trial) (q : Level) (strict : Bool)
    (label : Option (Fin 13 ⊕ Bool)) {H : HistoryTree 4} (X : ConnectedSummand H) : ℝ :=
  let O := X.history.testedOrigin X.first
  let Q := X.history.testedOrigin X.second
  let raw := scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 2 3 (protectedValue q X)
  match label with
  | none => raw
  | some (.inl c) => reservedClassTermValueV6 D q strict c X
  | some (.inr true) => if repeatedCreation O Q then raw else 0
  | some (.inr false) => if O = .unmarked ∨ Q = .unmarked then raw else 0

def protectedPartitionReadout {D : Trial} (F : ScheduledAppends D Exterior 4) (strict : Bool)
    (label : Fin 13 ⊕ Bool) : ScheduledMoveRows.Readout F :=
  fun z u v => protectedPartitionPayoff D z.val.2 strict (some label) ((connected F z).summand u v)

def protectedPartitionRawReadout {D : Trial} (F : ScheduledAppends D Exterior 4) :
    ScheduledMoveRows.Readout F :=
  fun z u v => protectedPartitionPayoff D z.val.2 false none ((connected F z).summand u v)

theorem protectedPartitionReadout_component {D : Trial} {F : ScheduledAppends D Exterior 4}
    (strict : Bool) (c : Fin 13) (z : Exterior)
    (u : (connected F z).FirstChoice) (v : (connected F z).SecondChoice u) :
    protectedPartitionReadout F strict (.inl c) z u v =
      ProtectedReuseChoiceV2.componentPayoff D z.val.2 (connected F z) strict c u v := rfl

theorem protectedPartitionReadout_repeated {D : Trial} {F : ScheduledAppends D Exterior 4}
    (strict : Bool) (z : Exterior) (u : (connected F z).FirstChoice)
    (v : (connected F z).SecondChoice u) :
    protectedPartitionReadout F strict (.inr true) z u v =
      ProtectedReuseChoiceV2.repeatedPayoff D (connected F z) (fun _ _ => True)
        (rawReuseMoment D z.val.2 (connected F z)) u v := by
  simp [protectedPartitionReadout, protectedPartitionPayoff, ProtectedReuseChoiceV2.repeatedPayoff, rawReuseMoment]

theorem protectedPartitionReadout_unmarked {D : Trial} {F : ScheduledAppends D Exterior 4}
    (strict : Bool) (z : Exterior) (u : (connected F z).FirstChoice)
    (v : (connected F z).SecondChoice u) :
    protectedPartitionReadout F strict (.inr false) z u v =
      ProtectedReuseChoiceV2.unmarkedPayoff D z.val.2 (connected F z) u v := rfl

theorem protectedPartitionRawReadout_eq {D : Trial} {F : ScheduledAppends D Exterior 4}
    (z : Exterior) (u : (connected F z).FirstChoice) (v : (connected F z).SecondChoice u) :
    protectedPartitionRawReadout F z u v =
      scalarSourceCumulant D ((connected F z).summand u v) 0 1 *
        rawReuseMoment D z.val.2 (connected F z) u v := rfl

private theorem unmarked_originCode (a : TestedOrigin) : originCode a = .unmarked ↔ a = .unmarked := by
  cases a <;> simp [originCode]

private theorem unmarked_transport {k : ℕ} (H : HistoryTree k) (e : Level ≃o Level)
    (rank : ℕ → ℝ) (a : Fin k × Fin k) :
    (transportHistory H e rank).testedOrigin a = .unmarked ↔ H.testedOrigin a = .unmarked := by
  rw [← unmarked_originCode, transportHistory_originCode, unmarked_originCode]

section Rows

variable {D : Trial} {choices : SourceChoices D}
  {F : Marked.NativeSchedule.HistoryFamily Exterior 4} (J : Marked.NativeSchedule.RowIndex choices F)

private theorem measuredTerm (hρ : 0 < D.ρ) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (strict : Bool) (label : Option (Fin 13 ⊕ Bool)) :
    Measurable (fun p : J.secondFiber => protectedPartitionPayoff D (ThermalPhaseSchedule.earlier J p)
      strict label (ThermalPhaseSchedule.moved J p)) := by
  have raw := (ThermalPhaseSchedule.scalar_on_template J scalar variance).mul
    (SignedReusePhaseSchedule.raw_on_template J hρ)
  cases label with
  | none => exact raw
  | some label =>
    rcases label with c | flag
    · exact ThermalPhaseSchedule.term_measurable J hρ scalar variance strict c
    cases flag
    · let H := J.secondCell.template.after
      let a := ThermalPhaseSchedule.firstPair J
      let b := ThermalPhaseSchedule.secondPair J
      have stable (p : J.secondFiber) (ab : Fin J.secondCell.template.arity × Fin J.secondCell.template.arity) :
          (ThermalPhaseSchedule.moved J p).history.testedOrigin ab = .unmarked ↔
            H.testedOrigin ab = .unmarked :=
        unmarked_transport H (J.secondCell.relevel p) (J.secondCell.output.ranks p) ab
      change Measurable (fun p : J.secondFiber => if
        (ThermalPhaseSchedule.moved J p).history.testedOrigin a = .unmarked ∨
          (ThermalPhaseSchedule.moved J p).history.testedOrigin b = .unmarked then
        scalarSourceCumulant D (ThermalPhaseSchedule.moved J p) 0 1 *
          physicalSourceMoment D (ThermalPhaseSchedule.moved J p) 2 3
            (protectedValue (ThermalPhaseSchedule.earlier J p) (ThermalPhaseSchedule.moved J p))
        else 0)
      simp_rw [stable]
      split_ifs
      · exact raw
      · exact measurable_const
    · have stable (p : J.secondFiber) :
          repeatedCreation ((ThermalPhaseSchedule.moved J p).history.testedOrigin
              (ThermalPhaseSchedule.moved J p).first)
            ((ThermalPhaseSchedule.moved J p).history.testedOrigin (ThermalPhaseSchedule.moved J p).second) =
            repeatedCreation (J.secondCell.template.after.testedOrigin (ThermalPhaseSchedule.firstPair J))
              (J.secondCell.template.after.testedOrigin (ThermalPhaseSchedule.secondPair J)) :=
        SignedReusePhaseSchedule.repeat_on_template J p
      simp_rw [protectedPartitionPayoff, stable]
      split_ifs
      · exact raw
      · exact measurable_const

theorem protectedPartitionPayoff_measurable_on_template (hρ : 0 < D.ρ)
    (scalar : AdmissibleRow (responseScalarRow D)) (variance : Measurable (varianceMap D))
    (strict : Bool) (label : Option (Fin 13 ⊕ Bool)) :
    Measurable (fun p : J.secondFiber => protectedPartitionPayoff D p.val.1.val.1.val.2 strict label
      (SignedReusePhaseSchedule.templateSummand J p)) :=
  measuredTerm J hρ scalar variance strict label

private def readout {D : Trial} (F : ScheduledAppends D Exterior 4) (strict : Bool)
    (label : Option (Fin 13 ⊕ Bool)) : ScheduledMoveRows.Readout F :=
  fun z u v => protectedPartitionPayoff D z.val.2 strict label ((connected F z).summand u v)

private theorem payoff_of_append {D : Trial} {H : HistoryTree 4}
    (q : Level) (strict : Bool) (label : Option (Fin 13 ⊕ Bool))
    {A A' : AddressedAppend H} {B : AddressedAppend A.after} {B' : AddressedAppend A'.after}
    (h₁ : A = A') (h₂ : HEq B B') :
    protectedPartitionPayoff D q strict label (joinSummand A B) =
      protectedPartitionPayoff D q strict label (joinSummand A' B') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

private theorem readout_flatten (g : AllGeometry choices) (strict : Bool)
    (label : Option (Fin 13 ⊕ Bool)) (p : J.secondFiber)
    (h₁ : J.left.canonical p.val.1.val.2 = p.val.1.val.2)
    (h₂ : J.right.canonical p.val.2 = p.val.2) :
    readout (Marked.NativeSchedule.pipeline choices g F) strict label p.val.1.val.1
      ((J.row g).firstMove p.val.1.val.1 p.val.1.val.2)
      ((J.row g).secondMove p.val.1.val.1 p.val.1.val.2 p.val.2) =
    protectedPartitionPayoff D (ThermalPhaseSchedule.earlier J p) strict label
      (ThermalPhaseSchedule.moved J p) :=
  payoff_of_append (ThermalPhaseSchedule.earlier J p) strict label
    (J.row_firstAppend_flatten g p h₁) (J.row_secondAppend_flatten g p h₁ h₂)

private theorem maskedReadout_measurable (g : AllGeometry choices) (hρ : 0 < D.ρ)
    (scalar : AdmissibleRow (responseScalarRow D)) (variance : Measurable (varianceMap D))
    (strict : Bool) (label : Option (Fin 13 ⊕ Bool)) :
    Measurable ((J.row g).occupied.indicator (fun z =>
      readout (Marked.NativeSchedule.pipeline choices g F) strict label z.1.1
        ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2))) := by
  let f (z : (Exterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    readout (Marked.NativeSchedule.pipeline choices g F) strict label z.1.1
      ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2)
  have h (z : J.occupied) : f z.val = protectedPartitionPayoff D
      (ThermalPhaseSchedule.earlier J (J.lift z)) strict label (ThermalPhaseSchedule.moved J (J.lift z)) := by
    let p := J.lift z
    have hs : p ∈ J.support := J.lift_support z
    have hz : J.flatten p = z.val := J.flatten_lift z
    change f z.val = protectedPartitionPayoff D (ThermalPhaseSchedule.earlier J p)
      strict label (ThermalPhaseSchedule.moved J p)
    rw [← hz]
    exact readout_flatten J g strict label p hs.1 hs.2.1
  have hm : Measurable (fun z : J.occupied => f z.val) := by
    simp_rw [h]
    exact (measuredTerm J hρ scalar variance strict label).comp J.measurable_lift
  have hd := hm.dite (measurable_const (a := (0 : ℝ))) J.measurableSet_occupied
  convert hd using 1
  funext z
  by_cases hz : z ∈ J.occupied <;> simp [Marked.NativeSchedule.RowIndex.row, f, hz]

private theorem unweightedPayoff_measurable (g : AllGeometry choices) (hρ : 0 < D.ρ)
    (scalar : AdmissibleRow (responseScalarRow D)) (variance : Measurable (varianceMap D))
    (strict : Bool) (label : Option (Fin 13 ⊕ Bool)) :
    Measurable (J.unweightedPayoff g
      (readout (Marked.NativeSchedule.pipeline choices g F) strict label)) := by
  let f (p : J.secondFiber) := protectedPartitionPayoff D (ThermalPhaseSchedule.earlier J p)
    strict label (ThermalPhaseSchedule.moved J p)
  have hm : Measurable f := measuredTerm J hρ scalar variance strict label
  convert J.measurable_canonicalRead f hm using 1
  funext z
  by_cases hz : z ∈ J.canonicalDomain
  · let p := J.canonicalLift ⟨z,hz⟩
    have hp := J.canonicalLift_mem ⟨z,hz⟩
    have he : J.flatten p = z := J.flatten_canonicalLift ⟨z,hz⟩
    rw [Marked.NativeSchedule.RowIndex.unweightedPayoff, Set.indicator_of_mem hz, dite_eq_left hz]
    change _ = f p
    rw [← he]
    exact readout_flatten J g strict label p hp.1 hp.2
  · simp [Marked.NativeSchedule.RowIndex.unweightedPayoff, hz]

end Rows

private theorem component_abs_le {D : Trial} (scalar : PrivateForkGeometry.PrivateForkScalarRowOnV6 D)
    {H : HistoryTree 4} (X : ConnectedSummand H) (q : Level) (strict : Bool) (c : Fin 13) :
    |reservedClassTermValueV6 D q strict c X| ≤ 6 * (12 * 16) := by
  rw [ThermalPhaseSchedule.term_eq_parts, abs_mul]
  apply mul_le_mul (ReservedClassSeven.scalarSourceCumulant_abs_six scalar X) _
    (abs_nonneg _) (by norm_num)
  let test (p : ReservedClassComponentV6) :=
    if componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
      p.1 p.2.1 p.2.2 = some c then physicalComponentMoment (D := D) q X p.1 p.2.1 p.2.2 else 0
  have h (p : ReservedClassComponentV6) : |test p| ≤ 16 := by
    unfold test
    split
    · exact physicalComponentMoment_abs_leV4 D Marked.normalizedRowLawsV3.1 q X _ _ _
    · norm_num
  have card : reservedClassComponentsV6.card = 12 := by decide
  change |∑ p ∈ reservedClassComponentsV6, test p| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ reservedClassComponentsV6, (16 : ℝ) := Finset.sum_le_sum fun p _ => h p
    _ = 12 * 16 := by simp [card, nsmul_eq_mul]

theorem protectedPartitionPayoff_abs_le {D : Trial} (scalar : PrivateForkGeometry.PrivateForkScalarRowOnV6 D)
    {H : HistoryTree 4} (X : ConnectedSummand H) (q : Level)
    (strict : Bool) (label : Option (Fin 13 ⊕ Bool)) :
    |protectedPartitionPayoff D q strict label X| ≤ 6 * (12 * 16) := by
  have raw : |scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 2 3 (protectedValue q X)| ≤ 6 * 64 := by
    rw [abs_mul]
    exact mul_le_mul (ReservedClassSeven.scalarSourceCumulant_abs_six scalar X)
      (QuadraticPhaseSchedule.raw_abs_le D q X) (abs_nonneg _) (by norm_num)
  cases label with
  | none => exact raw.trans (by norm_num)
  | some label =>
    rcases label with c | flag
    · exact component_abs_le scalar X q strict c
    cases flag <;> simp only [protectedPartitionPayoff] <;> split
    all_goals first | exact raw.trans (by norm_num) | norm_num

private theorem density_abs_le {D : Trial} {F : ScheduledAppends D Exterior 4}
    (R : ScheduledMoveRows D F) (scalar : PrivateForkGeometry.PrivateForkScalarRowOnV6 D)
    (strict : Bool) (label : Option (Fin 13 ⊕ Bool))
    (i : Fin R.rowCount) (z : (Exterior × (ℝ × ℝ)) × (ℝ × ℝ)) :
    |R.density (readout F strict label) i z| ≤ 576 * (6 * (12 * 16)) := by
  let C := R.cell i
  by_cases hz : z ∈ C.occupied
  · let u := C.firstMove z.1.1 z.1.2
    let v := C.secondMove z.1.1 z.1.2 z.2
    let M : Marked.SourceMoves D 4 := ⟨F.base z.1.1,F.first z.1.1,u,F.second z.1.1 u,v⟩
    unfold ScheduledMoveRows.density
    rw [Set.indicator_of_mem hz, abs_mul]
    exact mul_le_mul (reservedSourceWeightBound M)
      (protectedPartitionPayoff_abs_le scalar ((connected F z.1.1).summand u v) z.1.1.val.2 strict label)
      (abs_nonneg _) (by norm_num)
  · unfold ScheduledMoveRows.density
    rw [Set.indicator_of_notMem hz, abs_zero]
    norm_num

private theorem rows {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (choices : SourceChoices D) (g : AllGeometry choices)
    (F : Marked.NativeSchedule.HistoryFamily Exterior 4) (strict : Bool)
    (label : Option (Fin 13 ⊕ Bool)) :
    (scheduledRows choices g F).Supports (readout (Marked.NativeSchedule.pipeline choices g F) strict label) := by
  let R := scheduledRows choices g F
  let f := readout (Marked.NativeSchedule.pipeline choices g F) strict label
  let _ := Fintype.ofFinite (Marked.NativeSchedule.RowIndex choices F)
  let e := Fintype.equivFin (Marked.NativeSchedule.RowIndex choices F)
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 domain
  have hm : ∀ i : Fin R.rowCount, Measurable ((R.cell i).occupied.indicator (fun z =>
      f z.1.1 ((R.cell i).firstMove z.1.1 z.1.2) ((R.cell i).secondMove z.1.1 z.1.2 z.2))) :=
    fun i => maskedReadout_measurable (e.symm i) g (ThermalPhaseSchedule.section_five_pos domain)
      scalar.admissible scalar.monotone.measurable strict label
  exact Marked.NativeSchedule.scheduledRows_supports_of_masked choices g F f hm
    (fun i => ⟨_, density_abs_le R scalar strict label i⟩)

theorem protectedPartitionNativeRows {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (choices : SourceChoices D) (g : AllGeometry choices)
    (strict : Bool) (label : Fin 13 ⊕ Bool) :
    (scheduledRows choices g (phaseFamily strict)).Supports
      (protectedPartitionReadout (ThermalPhaseSchedule.phaseAppends choices g strict) strict label) :=
  rows domain choices g (phaseFamily strict) strict (some label)

theorem protectedPartitionRawRows {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (choices : SourceChoices D) (g : AllGeometry choices) (strict : Bool) :
    (scheduledRows choices g (phaseFamily strict)).Supports
      (protectedPartitionRawReadout (ThermalPhaseSchedule.phaseAppends choices g strict)) :=
  rows domain choices g (phaseFamily strict) false none

theorem protectedPartitionNativeInnerIntegrable {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (choices : SourceChoices D) (g : AllGeometry choices)
    (strict : Bool) (label : Fin 13 ⊕ Bool) :
    let F := ThermalPhaseSchedule.phaseAppends choices g strict
    ∀ z u, ProtectedReuseChoiceV2.WithinMoveIntegrable (D := D) (u.apply (F.first z)).after
      (protectedPartitionReadout F strict label z u) := by
  let H := phaseFamily strict
  let F := Marked.NativeSchedule.pipeline choices g H
  let f := readout F strict (some label)
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 domain
  exact scheduledSignedInnerIntegrable_of_rawRows g H f
    (fun J => unweightedPayoff_measurable J g (ThermalPhaseSchedule.section_five_pos domain)
      scalar.admissible scalar.monotone.measurable strict (some label))
    (M := 6 * (12 * 16)) (by norm_num) (fun z u v =>
      protectedPartitionPayoff_abs_le scalar ((connected F z).summand u v) z.val.2 strict (some label))

end SKUpper.Route
