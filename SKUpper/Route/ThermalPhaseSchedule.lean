module
public import SKUpper.Route.SelectedThermalMarginals
public import SKUpper.Marked.NativeScheduleSeeds
public import SKUpper.Marked.NativeScheduledRowKernels
public import SKUpper.Marked.NativeSourceGeometry
public import SKUpper.MarkedAdapters.RowLawsV3
public import SKUpper.Assemblies.III.ReservedPrivateForkPriceV6
import SKUpper.Proofs.III.RetainedStemRestartContinuityV2
import all SKUpper.Assemblies.III.PairedReservedFreshV6
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import all SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
import all SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
import all SKUpper.Assemblies.VI.ReservedScheduleClassPayoffsV6

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators

namespace SKUpper.Route

namespace ThermalPhaseSchedule

open Marked.NativeSchedule (AllGeometry)

set_option backward.isDefEq.respectTransparency false

abbrev Exterior := Marked.NativeSchedule.ProtectedExterior
abbrev phaseFamily (strict : Bool) : Marked.NativeSchedule.HistoryFamily Exterior 4 :=
  if strict then Marked.NativeSchedule.strictFamily else Marked.NativeSchedule.tiedFamily

def connected {D : Trial} {I : Type} {k : ℕ} (F : ScheduledAppends D I k) (x : I) :
    ConnectedAppends D k :=
  ⟨F.base x,F.first x,F.firstGeometry x,F.second x,F.secondGeometry x⟩

def phaseAppends {D : Trial} (choices : SourceChoices D) (geometry : AllGeometry choices)
    (strict : Bool) : ScheduledAppends D Exterior 4 :=
  Marked.NativeSchedule.pipeline choices geometry (phaseFamily strict)

theorem selection_exists {D : Trial} (choices : SourceChoices D)
    (geometry : AllGeometry choices) :
    ∃ select : ProtectedReuseSelectionV2 D, ∀ (strict : Bool) (z : Exterior),
      let pair := select z.val.1 z.val.2 z.property.1 z.property.2.1 z.property.2.2
      (pair.originalAppendV6 strict).val = connected (phaseAppends choices geometry strict) z := by
  let select : ProtectedReuseSelectionV2 D := fun p q hq hlt hp => by
    let z : Exterior := ⟨(p,q), hq, hlt, hp⟩
    let P := SKUpper.paired choices geometry
    let strict : protectedAppendsChoice D p q :=
      ⟨connected (phaseAppends choices geometry true) z,(P.strict z).property⟩
    let tied : protectedAppendsChoice D q q :=
      ⟨connected (phaseAppends choices geometry false) z,(P.tied z).property⟩
    exact ⟨strict,tied,P.collapse z,P.spin_eq z⟩
  refine ⟨select,?_⟩
  intro strict z
  cases strict <;> rfl

def selection {D : Trial} (choices : SourceChoices D) (geometry : AllGeometry choices) :
    ProtectedReuseSelectionV2 D :=
  (selection_exists choices geometry).choose

theorem selection_appends {D : Trial} (choices : SourceChoices D)
    (geometry : AllGeometry choices) (strict : Bool) (z : Exterior) :
    let pair := selection choices geometry z.val.1 z.val.2 z.property.1 z.property.2.1 z.property.2.2
    (pair.originalAppendV6 strict).val = connected (phaseAppends choices geometry strict) z :=
  (selection_exists choices geometry).choose_spec strict z

private theorem term_eq_parts (D : Trial) (q : Level) (strict : Bool) (c : Fin 13)
    {H : HistoryTree 4} (X : ConnectedSummand H) :
    reservedClassTermValueV6 D q strict c X = scalarSourceCumulant D X 0 1 *
      ∑ part ∈ reservedClassComponentsV6,
        if componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
            part.1 part.2.1 part.2.2 = some c then
          physicalComponentMoment (D := D) q X part.1 part.2.1 part.2.2 else 0 := by
  simp only [reservedClassTermValueV6, overlap_map_sumV6, protected_map_sumV6,
    reservedClassComponentsV6, Finset.sum_product]

def readout {D : Trial} (F : ScheduledAppends D Exterior 4) (strict : Bool) (c : Fin 13) :
    ScheduledMoveRows.Readout F :=
  fun z u v => sourcePrefactor D true *
    reservedClassTermValueV6 D z.val.2 strict c ((connected F z).summand u v)

private theorem readout_of_append {D : Trial} {H : HistoryTree 4}
    (q : Level) (strict : Bool) (c : Fin 13)
    {A A' : AddressedAppend H} {B : AddressedAppend A.after} {B' : AddressedAppend A'.after}
    (h₁ : A = A') (h₂ : HEq B B') :
    reservedClassTermValueV6 D q strict c (joinSummand A B) =
    reservedClassTermValueV6 D q strict c (joinSummand A' B') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

section Rows

variable {D : Trial} {choices : SourceChoices D} {F : Marked.NativeSchedule.HistoryFamily Exterior 4}
  (J : Marked.NativeSchedule.RowIndex choices F)

private abbrev originalTree := J.secondCell.template.after.original

private abbrev oldLabels := J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin

private abbrev firstPair :=
  (J.secondCell.template.keep.spin J.firstCell.template.first,
    J.secondCell.template.keep.spin J.firstCell.template.second)

private abbrev secondPair := (J.secondCell.template.first,J.secondCell.template.second)

private abbrev moved (p : J.secondFiber) :=
  joinSummand (J.firstCell.append p.val.1) (J.secondCell.append p)

private abbrev times (p : J.secondFiber) (i : ℕ) :=
  J.secondCell.relevel p ((originalTree J).level i)

private abbrev earlier (p : J.secondFiber) : Level := p.val.1.val.1.val.2

private theorem measurable_earlier : Measurable (earlier J) :=
  measurable_subtype_coe.snd.comp measurable_subtype_coe.fst.subtype_coe.fst

private theorem measurable_time (i : ℕ) : Measurable (fun p => times J p i) :=
  J.secondCell.measured _

private theorem class_on_template (p : J.secondFiber) (strict : Bool)
    (a b : OverlapPart) (part : ProtectedPart) :
    componentClass strict ((moved J p).history.testedOrigin (moved J p).first)
      ((moved J p).history.testedOrigin (moved J p).second) a b part =
    componentClass strict (J.secondCell.template.after.testedOrigin (firstPair J))
      (J.secondCell.template.after.testedOrigin (secondPair J)) a b part := by
  exact transportHistory_class J.secondCell.template.after (J.secondCell.relevel p)
    (J.secondCell.output.ranks p) (firstPair J) (secondPair J) strict a b part

private theorem scalar_on_template (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) :
    Measurable (fun p : J.secondFiber => scalarSourceCumulant D (moved J p) 0 1) := by
  let G := originalTree J
  have h := measurable_reservedScalarCumulantOnScheduleV5 D scalar variance G.tree
    (times J) (measurable_time J)
    (fun i => let ab := classScheduleScalarPairsV6 (oldLabels J) (firstPair J) (secondPair J) i
      (G.labels ab.1,G.labels ab.2))
  convert h using 1
  funext p
  let X := moved J p
  exact classScheduleScalar_eq_actualV6 X
    ⟨G.depth,G.tree,times J p,(J.secondCell.append p).after.original.schedule,G.labels⟩
    (oldLabels J) (firstPair J) (secondPair J) rfl rfl (fun _ => rfl) rfl rfl

private theorem physical_on_template (hρ : 0 < D.ρ) (a b : OverlapPart) (part : ProtectedPart) :
    Measurable (fun p : J.secondFiber => physicalComponentMoment (D := D) (earlier J p)
      (moved J p) a b part) := by
  let G := originalTree J
  let valid (p : J.secondFiber) : Antitone (times J p) ∧ times J p 0 = 1 ∧
      times J p G.depth = 0 :=
    (J.secondCell.append p).after.original.schedule
  have h := measurable_reservedClassPhysicalOnScheduleV6 D hρ Marked.normalizedRowLawsV3.1
    retainedStemRestartContinuityV2 G.tree G.labels (times J)
    (measurable_time J) valid (oldLabels J) (firstPair J) (secondPair J)
    (earlier J) (measurable_earlier J) a b part
  convert h using 1
  funext p
  exact classSchedulePhysical_eq_actualV6 (moved J p)
    ⟨G.depth,G.tree,times J p,valid p,G.labels⟩
    (oldLabels J) (firstPair J) (secondPair J) rfl rfl (fun _ => rfl) rfl rfl (earlier J p) a b part

private theorem term_measurable (hρ : 0 < D.ρ) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (strict : Bool) (c : Fin 13) :
    Measurable (fun p : J.secondFiber =>
      reservedClassTermValueV6 D (earlier J p) strict c (moved J p)) := by
  simp_rw [term_eq_parts, class_on_template J]
  apply (scalar_on_template J scalar variance).mul
  apply Finset.measurable_fun_sum
  intro rd _
  split
  · exact physical_on_template J hρ _ _ _
  · exact measurable_const

theorem measurable_maskedReadout (g : AllGeometry choices)
    (hρ : 0 < D.ρ) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (strict : Bool) (c : Fin 13) :
    Measurable ((J.row g).occupied.indicator (fun z =>
      readout (Marked.NativeSchedule.pipeline choices g F) strict c z.1.1
        ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2))) := by
  let f (z : (Exterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    readout (Marked.NativeSchedule.pipeline choices g F) strict c z.1.1
      ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2)
  have h (z : J.occupied) : f z.val = sourcePrefactor D true *
      reservedClassTermValueV6 D (earlier J (J.lift z)) strict c (moved J (J.lift z)) := by
    let p := J.lift z
    have hs : p ∈ J.support := J.lift_support z
    have hz : J.flatten p = z.val := J.flatten_lift z
    change f z.val = sourcePrefactor D true * reservedClassTermValueV6 D (earlier J p) strict c (moved J p)
    rw [← hz]
    exact congrArg (sourcePrefactor D true * ·) (readout_of_append (earlier J p) strict c
      (J.row_firstAppend_flatten g p hs.1) (J.row_secondAppend_flatten g p hs.1 hs.2.1))
  have hm : Measurable (fun z : J.occupied => f z.val) := by
    simp_rw [h]
    exact ((term_measurable J hρ scalar variance strict c).comp J.measurable_lift).const_mul _
  have hd := hm.dite (measurable_const (a := (0 : ℝ))) J.measurableSet_occupied
  convert hd using 1
  funext z
  by_cases hz : z ∈ J.occupied <;> simp [Marked.NativeSchedule.RowIndex.row, f, hz]

end Rows

def readoutBound (D : Trial) : ℝ :=
  |sourcePrefactor D true| * (6 * (12 * 16))

private theorem readoutBound_nonneg (D : Trial) : 0 ≤ readoutBound D := by unfold readoutBound; positivity

theorem readout_abs_le {D : Trial} {F : ScheduledAppends D Exterior 4}
    (scalar : PrivateForkGeometry.PrivateForkScalarRowOnV6 D)
    (strict : Bool) (c : Fin 13) (z : Exterior)
    (u : WithinMove (F.base z).vertices 4)
    (v : WithinMove (u.apply (F.first z)).after.vertices (u.apply (F.first z)).arity) :
    |readout F strict c z u v| ≤ readoutBound D := by
  let X := (connected F z).summand u v
  let Pay (p : ReservedClassComponentV6) :=
    if componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
      p.1 p.2.1 p.2.2 = some c then
        physicalComponentMoment (D := D) z.val.2 X p.1 p.2.1 p.2.2 else 0
  have hP (p : ReservedClassComponentV6) : |Pay p| ≤ 16 := by
    unfold Pay
    split
    · exact physicalComponentMoment_abs_leV4 D Marked.normalizedRowLawsV3.1 z.val.2 X _ _ _
    · norm_num
  have hSum : |∑ p ∈ reservedClassComponentsV6, Pay p| ≤
      (reservedClassComponentsV6.card : ℝ) * 16 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun p _ => hP p))
  unfold readout
  rw [term_eq_parts]
  change |sourcePrefactor D true * (scalarSourceCumulant D X 0 1 *
    ∑ p ∈ reservedClassComponentsV6, Pay p)| ≤ readoutBound D
  have hCard : reservedClassComponentsV6.card = 12 := by decide
  rw [hCard] at hSum
  rw [abs_mul, abs_mul, readoutBound]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (ReservedClassSeven.scalarSourceCumulant_abs_six scalar X)
    hSum (abs_nonneg _) (by norm_num)) (abs_nonneg _)

theorem density_abs_le {D : Trial} {F : ScheduledAppends D Exterior 4}
    (rows : ScheduledMoveRows D F)
    (scalar : PrivateForkGeometry.PrivateForkScalarRowOnV6 D)
    (strict : Bool) (c : Fin 13) (i : Fin rows.rowCount)
    (y : (Exterior × (ℝ × ℝ)) × (ℝ × ℝ)) :
    |rows.density (readout F strict c) i y| ≤ 576 * readoutBound D := by
  let row := rows.cell i
  by_cases hy : y ∈ row.occupied
  · let u := row.firstMove y.1.1 y.1.2
    let v := row.secondMove y.1.1 y.1.2 y.2
    let M : Marked.SourceMoves D 4 := ⟨F.base y.1.1,F.first y.1.1,u,F.second y.1.1 u,v⟩
    unfold ScheduledMoveRows.density
    rw [indicator_of_mem hy, abs_mul]
    exact mul_le_mul (reservedSourceWeightBound M) (readout_abs_le scalar strict c _ u v)
      (abs_nonneg _) (by norm_num)
  · unfold ScheduledMoveRows.density
    rw [indicator_of_notMem hy, abs_zero]
    exact mul_nonneg (by norm_num) (readoutBound_nonneg D)

theorem scheduledDensity_measurable {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (F : Marked.NativeSchedule.HistoryFamily Exterior 4)
    (hρ : 0 < D.ρ) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (strict : Bool) (c : Fin 13) :
    let R := Marked.NativeSchedule.scheduledRows choices g F
    ∀ i, Measurable (R.density (readout (Marked.NativeSchedule.pipeline choices g F) strict c) i) := by
  intro R i
  have hm := R.measurableCoefficient i
  have ht : Measurable ((R.cell i).occupied.indicator (fun z =>
      readout (Marked.NativeSchedule.pipeline choices g F) strict c z.1.1
        ((R.cell i).firstMove z.1.1 z.1.2) ((R.cell i).secondMove z.1.1 z.1.2 z.2))) :=
    measurable_maskedReadout _ g hρ scalar variance strict c
  convert hm.mul ht using 1
  funext z
  by_cases hz : z ∈ (R.cell i).occupied <;> simp [ScheduledMoveRows.density, hz]

theorem scheduledReadout_measurable {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (F : Marked.NativeSchedule.HistoryFamily Exterior 4)
    (hρ : 0 < D.ρ) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (strict : Bool) (c : Fin 13) :
    let R := Marked.NativeSchedule.scheduledRows choices g F
    Measurable (R.evaluate (readout (Marked.NativeSchedule.pipeline choices g F) strict c)) := by
  intro R
  exact R.measurable_evaluate _ (scheduledDensity_measurable g F hρ scalar variance strict c)

theorem selected_eq_native {D : Trial} (choices : SourceChoices D)
    (g : AllGeometry choices) (strict : Bool) (c : Fin 13) (z : Exterior) :
    pairedComponentClassValueV2 (selection choices g) strict c z.val =
      ScheduledMoveRows.nativeValue (phaseAppends choices g strict)
        (readout (phaseAppends choices g strict) strict c) z := by
  let F := phaseAppends choices g strict
  let A := selection choices g z.val.1 z.val.2 z.property.1 z.property.2.1 z.property.2.2
  have hxy : 0 < z.val.2 ∧ z.val.2 < z.val.1 ∧ z.val.1 < 1 := z.property
  have phase : pairedComponentClassValueV2 (selection choices g) strict c z.val =
      componentClassValueWith D z.val.2 (A.originalAppendV6 strict).val strict c := by
    cases strict <;> simp [pairedComponentClassValueV2, protectedReuseOnV2, hxy, A,
      ProtectedReuseChoiceV2.originalAppendV6]
  rw [phase, selection_appends choices g strict z, componentClassValueWith_eq_classTermsV6]
  change sourcePrefactor D true * (connected F z).integral
    (fun u v => reservedClassTermValueV6 D z.val.2 strict c ((connected F z).summand u v)) =
    (connected F z).integral (readout F strict c z)
  exact (connectedAppendsIntegral_const_mulV4 (connected F z)
    (fun u v => reservedClassTermValueV6 D z.val.2 strict c ((connected F z).summand u v))
    (sourcePrefactor D true)).symm

theorem selected_measurable_of_expansion {D : Trial} (choices : SourceChoices D)
    (g : AllGeometry choices) (hρ : 0 < D.ρ)
    (scalar : AdmissibleRow (responseScalarRow D)) (variance : Measurable (varianceMap D))
    (strict : Bool) (c : Fin 13)
    (expand : ∀ z : Exterior,
      ScheduledMoveRows.nativeValue (phaseAppends choices g strict)
          (readout (phaseAppends choices g strict) strict c) z =
        (Marked.NativeSchedule.scheduledRows choices g (phaseFamily strict)).evaluate
          (readout (phaseAppends choices g strict) strict c) z) :
    Measurable (pairedComponentClassValueV2 (selection choices g) strict c) := by
  let f := (Marked.NativeSchedule.scheduledRows choices g (phaseFamily strict)).evaluate
    (readout (phaseAppends choices g strict) strict c)
  have hm : Measurable f := scheduledReadout_measurable g (phaseFamily strict) hρ scalar variance strict c
  have he : MeasurableSet reservedClassExteriorV5 := measurableSet_reservedClassExteriorV5
  have hg := hm.dite (measurable_const (a := (0 : ℝ))) he
  convert hg using 1
  funext z
  change pairedComponentClassValueV2 (selection choices g) strict c z =
    (if hx : z ∈ reservedClassExteriorV5 then f ⟨z,hx⟩ else 0)
  by_cases hz : z ∈ reservedClassExteriorV5
  · rw [dite_eq_left hz]
    exact (selected_eq_native choices g strict c ⟨z,hz⟩).trans (expand ⟨z,hz⟩)
  · rw [dite_eq_right hz]
    have h : ¬ (0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1) := hz
    simp [pairedComponentClassValueV2, protectedReuseOnV2, h]

def NativeExpansion : Prop :=
  ∀ (D : Trial) (choices : SourceChoices D) (g : AllGeometry choices)
    (F : Marked.NativeSchedule.HistoryFamily Exterior 4)
    (f : ScheduledMoveRows.Readout (Marked.NativeSchedule.pipeline choices g F)),
    let R := Marked.NativeSchedule.scheduledRows choices g F
    (∀ i, Measurable (R.density f i)) →
    (∀ i, ∃ M : ℝ, ∀ y, |R.density f i y| ≤ M) →
    ∀ z : Exterior, ScheduledMoveRows.nativeValue _ f z = R.evaluate f z

private theorem section_five_pos {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) : 0 < D.ρ := by
  cases tag with
  | ordinary => exact domain.2.2.2.1
  | hard => exact (Marked.trialVarianceTransportV4 D K .hard domain).1.1.1
  | middle => exact (Marked.trialVarianceTransportV4 D K .middle domain).1.1.1

theorem measuredProtectedThermalPhases_of_nativeExpansion (expand : NativeExpansion) :
    MeasuredProtectedThermalPhasesV1Statement := by
  intro D K tag dom
  let native (k : ℕ) (H : HistoryTree k) :=
    SourceConstruction.sourceGeometryNative D H
      (Nat.zero_lt_of_lt (H.original.labels.symm (SKUpper.firstLeaf H.original.tree)).isLt)
  let choices : SourceChoices D := fun k H => (native k H).choose
  let g : AllGeometry choices := fun k H => (native k H).choose_spec
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance
    Marked.trialVarianceTransportV4 dom.2.2
  have hρ := section_five_pos dom.2.2
  have variance := scalar.monotone.measurable
  refine ⟨selection choices g, fun strict c _ => ?_⟩
  apply selected_measurable_of_expansion choices g hρ scalar.admissible variance strict c
  exact expand D choices g (phaseFamily strict) (readout (phaseAppends choices g strict) strict c)
    (scheduledDensity_measurable g (phaseFamily strict) hρ scalar.admissible variance strict c)
    (fun i => ⟨576 * readoutBound D, density_abs_le _ scalar strict c i⟩)

end ThermalPhaseSchedule

end SKUpper.Route
