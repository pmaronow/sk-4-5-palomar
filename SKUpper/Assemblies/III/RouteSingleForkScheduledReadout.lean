module
public import SKUpper.Assemblies.III.RouteSingleForkSelectedBinding
public import SKUpper.Assemblies.III.RouteSingleForkPhysicalState
public import SKUpper.Marked.NativeScheduledRowKernels
public import SKUpper.Route.Marked.NativeScheduleExpansion
public import SKUpper.Assemblies.VI.ReservedClassScalarScheduleV5
import all SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace SKUpper.Route
open Marked.NativeSchedule (AllGeometry HistoryFamily RowIndex SingleForkExterior)

open private originCode transportHistory_originCode from SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
open private reservedMoveWeightBound from SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
open private scalarCumulant_abs_leV4 from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
open private scalarRow_admissible from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main

private def joinedAppend {k : ℕ} {H : HistoryTree k}
    (U : AddressedAppend H) (V : AddressedAppend U.after) : ConnectedSummand H :=
  ⟨V.arity, V.after, V.keep.spin ∘ U.keep.spin,
    (V.keep.spin U.first,V.keep.spin U.second), (V.first,V.second)⟩

private theorem payoff_of_heq {D : Trial} {H : HistoryTree 2}
    {A A' : AddressedAppend H} {B : AddressedAppend A.after} {B' : AddressedAppend A'.after}
    (h₁ : A = A') (h₂ : HEq B B') :
    (if singleForkDrawnV4 (joinedAppend A B) then singleForkRawTestV4 (D := D) (joinedAppend A B) else 0) =
      (if singleForkDrawnV4 (joinedAppend A' B') then singleForkRawTestV4 (D := D) (joinedAppend A' B') else 0) := by
  cases h₁
  cases eq_of_heq h₂
  rfl

private def rawPairedPayoff {I : Type} {d : ℕ} (D : Trial)
    {T : FiniteTerminalGenealogy d} (time : I → ℕ → Level)
    (ab cd : SpinAddress T × SpinAddress T) (y : I × Marked.RawSample D.N T) : ℝ :=
  let f (a b : SpinAddress T) := overlap D.N (spinAt a y.2.2) (spinAt b y.2.2) -
    expectedSelfOverlap D (meetLevel (time y.1) a b)
  f ab.1 ab.2 * f cd.1 cd.2

private theorem measurable_rawPairedPayoff {I : Type} [MeasurableSpace I] {d : ℕ}
    (D : Trial) {T : FiniteTerminalGenealogy d} (time : I → ℕ → Level)
    (hTime : ∀ i, Measurable (fun p => time p i)) (ab cd : SpinAddress T × SpinAddress T) :
    Measurable (rawPairedPayoff D time ab cd) := by
  have hMean : Measurable (expectedSelfOverlap D) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable
  have hspin (a : SpinAddress T) : Measurable (fun r : Marked.RawSample D.N T => spinAt a r.2) :=
    (measurable_observationLeafSpin T a).comp measurable_snd
  have h (a b : SpinAddress T) : Measurable (fun y : I × Marked.RawSample D.N T =>
      overlap D.N (spinAt a y.2.2) (spinAt b y.2.2) - expectedSelfOverlap D (meetLevel (time y.1) a b)) := by
    have ho := (measurable_of_finite (fun z : Configuration D.N × Configuration D.N => overlap D.N z.1 z.2)).comp
      ((hspin a).prodMk (hspin b))
    exact (ho.comp measurable_snd).sub (hMean.comp ((hTime _).comp measurable_fst))
  exact (h ab.1 ab.2).mul (h cd.1 cd.2)

section Rows
variable {D : Trial} {choices : SourceChoices D} {I : Type} [MeasurableSpace I]
  {F : Marked.NativeSchedule.HistoryFamily I 2} (J : Marked.NativeSchedule.RowIndex choices F)

private abbrev chartTree := J.secondCell.template.after.original
private abbrev chartTime (p : J.secondFiber) (i : ℕ) := J.secondCell.relevel p ((chartTree J).level i)
private abbrev chartFirst := (J.secondCell.template.keep.spin J.firstCell.template.first,
  J.secondCell.template.keep.spin J.firstCell.template.second)
private abbrev chartSecond := (J.secondCell.template.first,J.secondCell.template.second)
private abbrev chartOld := J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin
private abbrev onRow (p : J.secondFiber) := joinedAppend (J.firstCell.append p.val.1) (J.secondCell.append p)

private theorem chartTime_measurable (i : ℕ) : Measurable (fun p => chartTime J p i) :=
  J.secondCell.measured _

private theorem measurable_rowScalar (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) :
    Measurable (fun p : J.secondFiber => scalarSourceCumulant D (onRow J p) 0 1) := by
  let G := chartTree J
  let pos : Fin 3 → Fin J.secondCell.template.arity × Fin J.secondCell.template.arity
    | 0 => (chartOld J 0, chartOld J 1)
    | 1 => chartFirst J
    | _ => chartSecond J
  let pairs : Fin 3 → SpinAddress G.tree × SpinAddress G.tree := fun i =>
    (G.labels (pos i).1,G.labels (pos i).2)
  have h := measurable_reservedScalarCumulantOnScheduleV5 D scalar variance
    G.tree (chartTime J) (chartTime_measurable J) pairs
  convert h using 1
  funext p
  exact scalarSourceCumulant_eq_scheduleV5 (onRow J p) 0 1

private theorem measurable_rowPhysical :
    Measurable (fun p : J.secondFiber => physicalSourceMoment D (onRow J p) 0 1 (fun _ => 1)) := by
  let G := chartTree J
  let R := physicalRow D
  let τ : Kernel J.secondFiber (Marked.RawSample D.N G.tree) :=
    J.secondCell.output.recordKernel R (physicalSourceRow_admissible D)
  let _ : IsMarkovKernel τ := ⟨fun p => by
    let h := (J.secondCell.append p).after.original.schedule
    change IsProbabilityMeasure (rawLaw R (chartTime J p) G.tree)
    exact (Marked.normalizedRowLawsV3.1 _ R (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      _ _ _ h.2.1 h.1 h.2.2⟩
  let ab := (G.labels (chartFirst J).1,G.labels (chartFirst J).2)
  let cd := (G.labels (chartSecond J).1,G.labels (chartSecond J).2)
  let test := rawPairedPayoff D (chartTime J) ab cd
  have htest : Measurable test := measurable_rawPairedPayoff D (chartTime J)
    (chartTime_measurable J) ab cd
  have hint : Measurable (fun p : J.secondFiber => ∫ y, test (p,y) ∂τ p) :=
    (htest.stronglyMeasurable.integral_kernel_prod_right' (κ := τ)).measurable
  convert hint using 1
  funext p
  let X := onRow J p
  change physicalSourceMoment D X 0 1 (fun _ => 1) = _
  rw [physicalSourceMoment_eq_spinIntegral X 0 1 (fun _ => 1)]
  let Gx := X.history.original
  let read (r : Marked.RawSample D.N Gx.tree) (i : Fin X.arity) := spinAt (Gx.labels i) r.2
  have hRead : Measurable read := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin (E := VectorBrownianSample D.N)
      (S := Configuration D.N) Gx.tree (Gx.labels i)).comp measurable_snd
  let subtest (σ : Fin X.arity → Configuration D.N) :=
    1 * physicalRawPair D Gx X.first σ * physicalRawPair D Gx X.second σ
  change (∫ σ, subtest σ ∂(rawLaw R Gx.level Gx.tree).map read) = _
  rw [integral_map hRead.aemeasurable (measurable_of_finite subtest).aestronglyMeasurable]
  change (∫ r : Marked.RawSample D.N G.tree,
    subtest (read r) ∂τ p) = ∫ r, test (p,r) ∂τ p
  apply integral_congr_ae
  exact .of_forall fun r => by
    simp only [subtest, read, test, rawPairedPayoff, physicalRawPair, pairMeet, one_mul]
    rfl

private theorem drawn_on_template (p : J.secondFiber) :
    singleForkDrawnV4 (onRow J p) =
      (isDrawn (J.secondCell.template.after.testedOrigin (chartFirst J)) &&
        isDrawn (J.secondCell.template.after.testedOrigin (chartSecond J))) := by
  let H := J.secondCell.template.after
  let e := J.secondCell.relevel p
  let ranks := J.secondCell.output.ranks p
  let origin (ab : Fin J.secondCell.template.arity × Fin J.secondCell.template.arity) :=
    (Marked.NativeSchedule.transportHistory H e ranks).testedOrigin ab
  have code (ab : Fin J.secondCell.template.arity × Fin J.secondCell.template.arity) :
      originCode (origin ab) = originCode (H.testedOrigin ab) := transportHistory_originCode H e ranks ab
  have h (o : TestedOrigin) : isDrawn (originCode o) = isDrawn o := by cases o <;> rfl
  have keep (ab : Fin J.secondCell.template.arity × Fin J.secondCell.template.arity) :
      isDrawn (origin ab) = isDrawn (H.testedOrigin ab) := by
    simpa only [h] using congrArg isDrawn (code ab)
  change (isDrawn (origin (chartFirst J)) && isDrawn (origin (chartSecond J))) = _
  rw [keep, keep]

private theorem measurable_rowBothFresh (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) :
    Measurable (fun p : J.secondFiber =>
      if singleForkDrawnV4 (onRow J p) then singleForkRawTestV4 (D := D) (onRow J p) else 0) := by
  simp_rw [drawn_on_template J]
  split
  · exact (measurable_rowScalar J scalar variance).mul (measurable_rowPhysical J)
  · exact measurable_const

end Rows

theorem measurable_singleForkScheduledBothFreshReadout {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices)
    (J : Marked.NativeSchedule.RowIndex choices Marked.NativeSchedule.singleForkFamily)
    (scalar : AdmissibleRow (responseScalarRow D)) (variance : Measurable (varianceMap D)) :
    Measurable ((J.row g).occupied.indicator (fun z =>
      singleForkScheduledBothFreshReadout choices g z.1.1
        ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2))) := by
  let f (z : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    singleForkScheduledBothFreshReadout choices g z.1.1
      ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2)
  let v (p : J.secondFiber) := if singleForkDrawnV4 (onRow J p) then
    singleForkRawTestV4 (D := D) (onRow J p) else 0
  have he (z : J.occupied) : f z.val = v (J.lift z) := by
    let p := J.lift z
    have hs : p ∈ J.support := J.lift_support z
    change f z.val = v p
    rw [← J.flatten_lift z]
    exact payoff_of_heq (J.row_firstAppend_flatten g p hs.1)
      (J.row_secondAppend_flatten g p hs.1 hs.2.1)
  have hm : Measurable (fun z : J.occupied => f z.val) := by
    simp_rw [he]
    exact (measurable_rowBothFresh J scalar variance).comp J.measurable_lift
  have hd := hm.dite (measurable_const (a := (0 : ℝ))) J.measurableSet_occupied
  convert hd using 1
  funext z
  by_cases hz : z ∈ J.occupied <;> simp [Marked.NativeSchedule.RowIndex.row, f, hz]

private theorem singleForkScheduledPayoff_abs {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (J : Marked.NativeSchedule.RowIndex choices Marked.NativeSchedule.singleForkFamily)
    (z : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :
    |J.payoff g (singleForkScheduledBothFreshReadout choices g) z| ≤ 1536 := by
  let row := J.row g
  let q := z.1.1
  let u := row.firstMove q z.1.2
  let v := row.secondMove q z.1.2 z.2
  let A := singleForkScheduledChoice choices g q
  let X := A.val.summand u v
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
  have hRead : |singleForkScheduledBothFreshReadout choices g q u v| ≤ 24 := by
    change |if singleForkDrawnV4 X then singleForkRawTestV4 (D := D) X else 0| ≤ 24
    split
    · rw [singleForkRawTestV4,abs_mul]
      exact (mul_le_mul (scalarCumulant_abs_leV4 D Marked.normalizedRowLawsV3.1 clock mass X 0 1)
        (Marked.physicalSourceMoment_one_abs_le_four D X 0 1) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    · norm_num
  unfold Marked.NativeSchedule.RowIndex.payoff
  change |row.occupied.indicator (fun _ => row.coefficient z *
    singleForkScheduledBothFreshReadout choices g q u v) z| ≤ 1536
  by_cases hz : z ∈ row.occupied
  · rw [indicator_of_mem hz, abs_mul]
    have hc : |row.coefficient z| ≤ 64 := by
      change |u.coefficient D A.val.base.skeleton * v.coefficient D (u.apply A.val.first).after.skeleton| ≤ 64
      rw [abs_mul]
      exact (mul_le_mul hu hv (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact (mul_le_mul hc hRead (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · rw [indicator_of_notMem hz]
    norm_num

theorem singleForkSelectedBothFresh_support {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) :
    let choices := Marked.NativeSchedule.selectedChoices K tag domain
    let geometry := Marked.NativeSchedule.selectedGeometry K tag domain
    let rows := Marked.NativeSchedule.scheduledRows choices geometry Marked.NativeSchedule.singleForkFamily
    rows.Supports (singleForkScheduledBothFreshReadout choices geometry) := by
  let choices := Marked.NativeSchedule.selectedChoices K tag domain
  let geometry := Marked.NativeSchedule.selectedGeometry K tag domain
  exact Marked.NativeSchedule.supports_scheduledRows geometry Marked.NativeSchedule.singleForkFamily
    (singleForkScheduledBothFreshReadout choices geometry)
    (fun J => measurable_singleForkScheduledBothFreshReadout geometry J
      (scalarRow_admissible D clock mass) clock.2.2.2.2.1.monotone.measurable)
    (fun J => ⟨1536, singleForkScheduledPayoff_abs geometry clock mass J⟩)

theorem singleForkSelectedBothFresh_eq_nativeRows {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (pruning : CompensatedSourcePrunedRecordLawStatement)
    (B : SingleForkRestoredBindingV4 D) (q : SingleForkExterior) :
    let choices := Marked.NativeSchedule.selectedChoices K tag domain
    let geometry := Marked.NativeSchedule.selectedGeometry K tag domain
    let rows := Marked.NativeSchedule.scheduledRows choices geometry Marked.NativeSchedule.singleForkFamily
    oneOriginalBothFreshQuadratic D q.val = sourcePrefactor D false * rows.evaluate
      (singleForkScheduledBothFreshReadout choices geometry) q := by
  exact singleForkSelectedBothFresh_eq_scheduledRows K tag domain clock mass pruning B _
    (singleForkSelectedBothFresh_support K tag domain clock mass) q

end SKUpper.Route
