module
public import SKUpper.Route.MixedExteriorTransport
public import SKUpper.Marked.NativeScheduledRowKernels
public import SKUpper.Route.Marked.NativeScheduleExpansion
import all SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
import all SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace SKUpper.Route
open Marked.NativeSchedule (AllGeometry SingleForkExterior singleForkFamily)

open private joinedAppend chartTree chartTime chartOld chartFirst chartSecond chartTime_measurable
  onRow measurable_rowScalar drawn_on_template from SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
open private originCode transportHistory_originCode from SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
open private reservedMoveWeightBound from SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
open private responseScalarRow_admissibleV4 from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4

variable {D : Trial} {choices : SourceChoices D}
  (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

private abbrev exterior (p : J.secondFiber) : SingleForkExterior := p.val.1.val.1

private def originalOrigin (o : TestedOrigin) : Prop :=
  o = .earlier ∨ o = .later

private theorem originalOrigin_code (o : TestedOrigin) :
    originalOrigin (originCode o) ↔ originalOrigin o := by
  cases o <;> simp [originCode, originalOrigin]

private theorem original_at_template (p : J.secondFiber)
    (ab : Fin J.secondCell.template.arity × Fin J.secondCell.template.arity) :
    originalOrigin ((onRow J p).history.testedOrigin ab) ↔
      originalOrigin (J.secondCell.template.after.testedOrigin ab) := by
  let H := J.secondCell.template.after
  let e := J.secondCell.relevel p
  let ranks := J.secondCell.output.ranks p
  let o := (Marked.NativeSchedule.transportHistory H e ranks).testedOrigin ab
  have h : originCode o = originCode (H.testedOrigin ab) :=
    transportHistory_originCode H e ranks ab
  change originalOrigin o ↔ originalOrigin (H.testedOrigin ab)
  rw [← originalOrigin_code o, h, originalOrigin_code]

private theorem measurable_pairMeet_onRow
    (ab : Fin J.secondCell.template.arity × Fin J.secondCell.template.arity) :
    Measurable (fun p : J.secondFiber => pairMeet (onRow J p).history.original ab) :=
  chartTime_measurable J (observationCommonLevel (chartTree J).tree
    ((chartTree J).labels ab.1) ((chartTree J).labels ab.2))

private theorem measurableSet_atOriginal_onRow
    (ab : Fin J.secondCell.template.arity × Fin J.secondCell.template.arity) :
    MeasurableSet {p : J.secondFiber | atOriginalTag (onRow J p).history ab (exterior J p).val} := by
  have hFirst : Measurable (fun p : J.secondFiber => p.val.1) := measurable_subtype_coe.fst
  have hExterior : Measurable (fun p : J.firstFiber => p.val.1) := measurable_subtype_coe.fst
  have hq : Measurable (fun p : J.secondFiber => (exterior J p).val) :=
    measurable_subtype_coe.comp (hExterior.comp hFirst)
  have h := measurableSet_eq_fun (measurable_pairMeet_onRow J ab) hq
  by_cases hg : originalOrigin (J.secondCell.template.after.testedOrigin ab)
  · apply h.congr
    ext p
    exact ⟨fun he => ⟨he,(original_at_template J p ab).2 hg⟩, And.left⟩
  · apply (MeasurableSet.empty : MeasurableSet (∅ : Set J.secondFiber)).congr
    ext p
    exact ⟨False.elim, fun hp => hg ((original_at_template J p ab).1 hp.2)⟩

private theorem measurable_rowPart (part : SingleForkMixedPartV4) :
    Measurable (fun p : J.secondFiber => singleForkPartMomentV4 D (onRow J p) part) := by
  let G := chartTree J
  let pairs : Fin 3 → Fin J.secondCell.template.arity × Fin J.secondCell.template.arity
    | 0 => (chartOld J 0, chartOld J 1)
    | 1 => chartFirst J
    | _ => chartSecond J
  let valid (p : J.secondFiber) := (onRow J p).history.original.schedule
  have h := measurable_mixedMomentOnTree D G (chartTime J) (chartTime_measurable J) valid pairs part
  convert h using 1
  funext p
  exact (mixedMomentOnTree_eq_summand D (onRow J p) part).symm

private theorem measurable_rowMixed (part : SingleForkMixedPartV4)
    (scalar : AdmissibleRow (responseScalarRow D)) (variance : Measurable (varianceMap D)) :
    Measurable (fun p : J.secondFiber => singleForkMixedSummandValue D (exterior J p).val part (onRow J p)) := by
  have hTagged := (measurableSet_atOriginal_onRow J (chartFirst J)).inter
    (measurableSet_atOriginal_onRow J (chartSecond J))
  have hDrawn : MeasurableSet {p : J.secondFiber | singleForkDrawnV4 (onRow J p) = true} := by
    simp_rw [drawn_on_template J]
    exact measurableSet_eq_fun measurable_const measurable_const
  have hMask : MeasurableSet {p : J.secondFiber |
      singleForkDrawnV4 (onRow J p) = true ∨ singleForkTaggedV4 (exterior J p).val (onRow J p)} :=
    hDrawn.union hTagged
  exact Measurable.ite hMask measurable_const
    ((measurable_rowScalar J scalar variance).mul (measurable_rowPart J part))

private theorem mixedSummandValue_of_heq {D : Trial} {H : HistoryTree 2}
    (q : Level) (part : SingleForkMixedPartV4)
    {U U' : AddressedAppend H} {V : AddressedAppend U.after} {V' : AddressedAppend U'.after}
    (h₁ : U = U') (h₂ : HEq V V') :
    singleForkMixedSummandValue D q part (joinedAppend U V) =
      singleForkMixedSummandValue D q part (joinedAppend U' V') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

theorem measurable_singleForkScheduledMixedReadout (g : AllGeometry choices)
    (part : SingleForkMixedPartV4) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) :
    Measurable ((J.row g).occupied.indicator (fun z =>
      singleForkScheduledMixedReadout choices g part z.1.1
        ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2))) := by
  let f (z : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    singleForkScheduledMixedReadout choices g part z.1.1
      ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2)
  let r (p : J.secondFiber) := singleForkMixedSummandValue D (exterior J p).val part (onRow J p)
  have he (z : J.occupied) : f z.val = r (J.lift z) := by
    let p := J.lift z
    have hs : p ∈ J.support := J.lift_support z
    change f z.val = r p
    rw [← J.flatten_lift z]
    exact mixedSummandValue_of_heq (exterior J p).val part (J.row_firstAppend_flatten g p hs.1)
      (J.row_secondAppend_flatten g p hs.1 hs.2.1)
  have hm : Measurable (fun z : J.occupied => f z.val) := by
    simp_rw [he]
    exact (measurable_rowMixed J part (responseScalarRow_admissibleV4 D clock mass)
      clock.2.2.2.2.1.monotone.measurable).comp J.measurable_lift
  have hd := hm.dite (measurable_const (a := (0 : ℝ))) J.measurableSet_occupied
  convert hd using 1
  funext z
  by_cases hz : z ∈ J.occupied <;> simp [Marked.NativeSchedule.RowIndex.row, f, hz]

private theorem mixedPayoff_abs_le (g : AllGeometry choices) (part : SingleForkMixedPartV4)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (z : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :
    |J.payoff g (singleForkScheduledMixedReadout choices g part) z| ≤ 3072 := by
  let row := J.row g
  let q := z.1.1
  let u := row.firstMove q z.1.2
  let v := row.secondMove q z.1.2 z.2
  let A := singleForkScheduledChoice choices g q
  have hu : |u.coefficient D (A.val.base.skeleton)| ≤ 4 := by
    have h := reservedMoveWeightBound D A.val.base.skeleton u (L := 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hArity : ((u.apply A.val.first).arity : ℝ) ≤ 4 := by
    exact_mod_cast (Marked.addressedAppend_arity_bounds (u.apply A.val.first)).2
  have hv : |v.coefficient D (u.apply A.val.first).after.skeleton| ≤ 16 := by
    have h := reservedMoveWeightBound D (u.apply A.val.first).after.skeleton v (L := 4) (by norm_num) hArity
    norm_num at h
    exact h
  have hRead : |singleForkScheduledMixedReadout choices g part q u v| ≤ 48 :=
    abs_singleForkMixedPartTest_le clock mass A.val q.val part u v
  unfold Marked.NativeSchedule.RowIndex.payoff
  change |row.occupied.indicator (fun _ => row.coefficient z *
    singleForkScheduledMixedReadout choices g part q u v) z| ≤ 3072
  by_cases hz : z ∈ row.occupied
  · rw [indicator_of_mem hz, abs_mul]
    have hc : |row.coefficient z| ≤ 64 := by
      change |u.coefficient D A.val.base.skeleton * v.coefficient D (u.apply A.val.first).after.skeleton| ≤ 64
      rw [abs_mul]
      exact (mul_le_mul hu hv (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact (mul_le_mul hc hRead (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · rw [indicator_of_notMem hz]
    norm_num

theorem singleForkScheduledMixed_support (g : AllGeometry choices) (part : SingleForkMixedPartV4)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) :
    (Marked.NativeSchedule.scheduledRows choices g singleForkFamily).Supports
      (singleForkScheduledMixedReadout choices g part) :=
  Marked.NativeSchedule.supports_scheduledRows g singleForkFamily
    (singleForkScheduledMixedReadout choices g part)
    (fun J => measurable_singleForkScheduledMixedReadout J g part clock mass)
    (fun J => ⟨3072, mixedPayoff_abs_le J g part clock mass⟩)

end SKUpper.Route
