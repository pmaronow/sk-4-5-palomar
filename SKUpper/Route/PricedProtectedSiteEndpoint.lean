module
public import SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
public import SKUpper.Assemblies.III.PairedProtectedEndpointTableV5
public import SKUpper.Joint.HardSelectedSiteAgreementV6
public import SKUpper.Route.QuadraticPhaseSchedule
public import SKUpper.Route.SupportedFiniteAdditivity
public import SKUpper.Route.ProtectedPartitionMeasuredRows
import SKUpper.Route.Marked.RestEndpointSections
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper.Route

open private reservedSourceWeightBound from SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
open private abs_source_prefactor from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6

theorem protectedQuadraticWith_eq_orderedRepresentative {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (dom : sourceTestDomain D K tag) {p q : Level}
    (originals : orderedOriginals D p q) (A B : protectedAppendsChoice D p q) :
    protectedQuadraticWith D q A.val = protectedQuadraticWith D q B.val := by
  have hq : 0 < q := originals.2.1.1.1
  have hp : p < 1 := originals.1.1.2
  have known (X : protectedAppendsChoice D p q) :=
    orderedQuadratic_eq_protectedPacketV14 reservedStrictClassTransportSpanV14_of_nativePaddingV15
      Marked.trialVarianceTransportV4 Marked.matchLabelledAncestorLevelsV3 dom.2.2
      hq originals.2.2 hp X
  exact (known A).symm.trans (known B)

def OneRepresentativeProtectedQuadraticEndpointV5Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ A : ℝ, 0 < A ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β →
      sourceTestDomain D K tag → ∀ (p q : Level), orderedOriginals D p q →
      ∃ packet : protectedAppendsChoice D p q,
        |activeQuadratic D .protectedPair p q 1 - protectedQuadraticWith D q packet.val| ≤
          A / (D.N : ℝ)

theorem pairedProtectedQuadraticEndpointV5_of_pricedRepresentative
    (price : OneRepresentativeProtectedQuadraticEndpointV5Statement) :
    PairedProtectedQuadraticEndpointV5Statement := by
  intro β hβ
  obtain ⟨A, hA, priced⟩ := price β hβ
  refine ⟨A, hA, ?_⟩
  intro D K tag hβD dom p q originals _ _ target _
  obtain ⟨reference, hprice⟩ := priced D K tag hβD dom p q originals
  rw [protectedQuadraticWith_eq_orderedRepresentative dom originals target reference]
  exact hprice

def protectedEndpointTieUpper (q : Level) : Level :=
  ⟨((q : ℝ) + 1) / 2, ⟨by linarith [q.2.1], by linarith [q.2.2]⟩⟩

theorem protectedEndpointTieUpper_between {q : Level} (hq : q < 1) :
    q < protectedEndpointTieUpper q ∧ protectedEndpointTieUpper q < 1 := by
  change (q : ℝ) < ((q : ℝ) + 1) / 2 ∧ ((q : ℝ) + 1) / 2 < 1
  constructor <;> linarith only [show (q : ℝ) < 1 from hq]

def protectedEndpointExterior {D : Trial} (p q : Level) (originals : orderedOriginals D p q) :
    ThermalPhaseSchedule.Exterior := by
  have hq : 0 < q := originals.2.1.1.1
  have hp : p < 1 := originals.1.1.2
  by_cases h : q < p
  · exact ⟨(p,q),hq,h,hp⟩
  · exact ⟨(protectedEndpointTieUpper q,q),hq,(protectedEndpointTieUpper_between (originals.2.2.trans_lt hp)).1,
      (protectedEndpointTieUpper_between (originals.2.2.trans_lt hp)).2⟩

theorem protectedEndpointExterior_earlier {D : Trial} {p q : Level}
    (originals : orderedOriginals D p q) :
    (protectedEndpointExterior p q originals).val.2 = q := by
  unfold protectedEndpointExterior
  split_ifs <;> rfl

def scheduledProtectedEndpointPacket {D : Trial} {p q : Level}
    {choices : SourceChoices D} (g : Marked.NativeSchedule.AllGeometry choices)
    (originals : orderedOriginals D p q) : protectedAppendsChoice D p q := by
  have hq : 0 < q := originals.2.1.1.1
  have hp : p < 1 := originals.1.1.2
  by_cases h : q < p
  · exact (ThermalPhaseSchedule.selection choices g p q hq h hp).strict
  · have he : p = q := le_antisymm (le_of_not_gt h) originals.2.2
    let hi := protectedEndpointTieUpper_between (originals.2.2.trans_lt hp)
    exact he.symm ▸ (ThermalPhaseSchedule.selection choices g (protectedEndpointTieUpper q) q hq hi.1 hi.2).tied

theorem scheduledProtectedEndpointPacket_eq_append {D : Trial} {p q : Level}
    {choices : SourceChoices D} (g : Marked.NativeSchedule.AllGeometry choices)
    (originals : orderedOriginals D p q) :
    let x := protectedEndpointExterior p q originals
    let strict := decide (q < p)
    (scheduledProtectedEndpointPacket g originals).val =
      ThermalPhaseSchedule.connected (ThermalPhaseSchedule.phaseAppends choices g strict) x := by
  dsimp only
  rcases originals.2.2.eq_or_lt with he | h
  · subst p
    let hi := protectedEndpointTieUpper_between (show q < 1 from originals.1.1.2)
    let x : ThermalPhaseSchedule.Exterior :=
      ⟨(protectedEndpointTieUpper q,q), originals.2.1.1.1, hi.1, hi.2⟩
    have hx : protectedEndpointExterior q q originals = x := by
      unfold protectedEndpointExterior
      exact dite_eq_right (lt_irrefl q)
    have ha : scheduledProtectedEndpointPacket g originals =
        (ThermalPhaseSchedule.selection choices g x.val.1 x.val.2
          x.property.1 x.property.2.1 x.property.2.2).tied := by
      unfold scheduledProtectedEndpointPacket
      rw [dite_eq_right (lt_irrefl q)]
    rw [ha, hx, decide_eq_false (lt_irrefl q)]
    exact ThermalPhaseSchedule.selection_appends choices g false x
  · let x : ThermalPhaseSchedule.Exterior :=
      ⟨(p,q), originals.2.1.1.1, h, originals.1.1.2⟩
    have hx : protectedEndpointExterior p q originals = x := by
      unfold protectedEndpointExterior
      exact dite_eq_left h
    have ha : scheduledProtectedEndpointPacket g originals =
        (ThermalPhaseSchedule.selection choices g x.val.1 x.val.2
          x.property.1 x.property.2.1 x.property.2.2).strict := by
      unfold scheduledProtectedEndpointPacket
      exact dite_eq_left h
    rw [ha, hx, decide_eq_true h]
    exact ThermalPhaseSchedule.selection_appends choices g true x

private theorem nativeValue_sub_eq {D : Trial} {I : Type} [MeasurableSpace I]
    {choices : SourceChoices D} (g : Marked.NativeSchedule.AllGeometry choices)
    (F : Marked.NativeSchedule.HistoryFamily I 4)
    (left right : ScheduledMoveRows.Readout (Marked.NativeSchedule.pipeline choices g F))
    (hl : (Marked.NativeSchedule.scheduledRows choices g F).Supports left)
    (hr : (Marked.NativeSchedule.scheduledRows choices g F).Supports right) (x : I) :
    ScheduledMoveRows.nativeValue _ left x - ScheduledMoveRows.nativeValue _ right x =
      ScheduledMoveRows.nativeValue _ (fun y u v => left y u v - right y u v) x := by
  let P := Marked.NativeSchedule.pipeline choices g F
  let R := Marked.NativeSchedule.scheduledRows choices g F
  let Δ : ScheduledMoveRows.Readout P := fun y u v => left y u v - right y u v
  let masked (f : ScheduledMoveRows.Readout P) (i : Fin R.rowCount) :=
    (R.cell i).occupied.indicator (fun z =>
      f z.1.1 ((R.cell i).firstMove z.1.1 z.1.2) ((R.cell i).secondMove z.1.1 z.1.2 z.2))
  have hmeas (i : Fin R.rowCount) : Measurable (masked Δ i) := by
    have eq : masked Δ i = fun z => masked left i z - masked right i z := by
      funext z
      by_cases hz : z ∈ (R.cell i).occupied <;> simp [masked, Δ, hz]
    rw [eq]
    exact (hl.measurableMaskedTest i).sub (hr.measurableMaskedTest i)
  have hb (i : Fin R.rowCount) : ∃ B : ℝ, ∀ z, |R.density Δ i z| ≤ B := by
    obtain ⟨L,hL⟩ := hl.bounded i
    obtain ⟨U,hU⟩ := hr.bounded i
    refine ⟨L+U, fun z => ?_⟩
    have h : R.density Δ i z = R.density left i z - R.density right i z := by
      by_cases hz : z ∈ (R.cell i).occupied <;>
        simp [ScheduledMoveRows.density, Δ, hz, mul_sub]
    rw [h]
    exact (abs_sub _ _).trans (add_le_add (hL z) (hU z))
  have hΔ : R.Supports Δ := Marked.NativeSchedule.scheduledRows_supports_of_masked
    choices g F Δ hmeas hb
  let parts : Fin 2 → ScheduledMoveRows.Readout P := ![right, Δ]
  have hp (j : Fin 2) (_ : j ∈ Finset.univ) : R.Supports (parts j) := by
    fin_cases j
    · exact hr
    · exact hΔ
  have h := R.nativeValue_finset_of_supported left parts Finset.univ hl hp
    (fun _ _ _ _ => by simp [parts, Fin.sum_univ_two, Δ]) x
  have eq : ScheduledMoveRows.nativeValue P left x =
      ScheduledMoveRows.nativeValue P right x + ScheduledMoveRows.nativeValue P Δ x := by
    simpa [parts, Fin.sum_univ_two] using h
  rw [eq, add_sub_cancel_left]

private theorem abs_integral_of_paid_bound {D : Trial} (A : ConnectedAppends D 4)
    (f : ProtectedReuseChoiceV2.AppendPayoff A) {M : ℝ} (hM : 0 ≤ M)
    (h : ReservedWithinMoveAEV6 D A.base (fun u =>
      ReservedWithinMoveAEV6 D (u.apply A.first).after (fun v => |f u v| ≤ M))) :
    |A.integral f| ≤ (73 * 157 : ℝ) * M := by
  let clipPay : ProtectedReuseChoiceV2.AppendPayoff A := fun u v =>
    if |f u v| ≤ M then f u v else 0
  have eq : A.integral f = A.integral clipPay := by
    unfold ConnectedAppends.integral
    apply ReservedWithinMoveAEV6.integral_congr
    apply h.mono
    intro u hu
    apply ReservedWithinMoveAEV6.integral_congr
    exact hu.mono (fun v hv => by simp [clipPay, hv])
  rw [eq]
  exact abs_protectedAppendIntegral_leV5 A clipPay M hM
    (fun u v => by dsimp only [clipPay]; split_ifs <;> simp_all)

def protectedRestEndpointReadoutV5 {D : Trial} (q : Level) (F : ScheduledAppends D ThermalPhaseSchedule.Exterior 4) :
    ScheduledMoveRows.Readout F :=
  fun x => pairedRestPayoffV6 q (ThermalPhaseSchedule.connected F x)

theorem scheduledProtectedEndpointPriceV5_of_paid
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {p q : Level} (originals : orderedOriginals D p q)
    {choices : SourceChoices D} (g : Marked.NativeSchedule.AllGeometry choices)
    {B : ℝ} (hB : 0 ≤ B)
    (rest : let strict := decide (q < p)
      (Marked.NativeSchedule.scheduledRows choices g (ThermalPhaseSchedule.phaseFamily strict)).Supports
        (protectedRestEndpointReadoutV5 q (ThermalPhaseSchedule.phaseAppends choices g strict)))
    (endpoint : protectedPacketRestQuadraticV5 D q (scheduledProtectedEndpointPacket g originals).val 1 =
      activeQuadratic D .protectedPair p q 1)
    (paid : let A := (scheduledProtectedEndpointPacket g originals).val
      ReservedWithinMoveAEV6 D A.base (fun u =>
        ReservedWithinMoveAEV6 D (u.apply A.first).after (fun v =>
          |pairedRestPayoffV6 q A u v - pairedPhysicalPayoffV6 q A u v| ≤ B / (D.N : ℝ)))) :
    |activeQuadratic D .protectedPair p q 1 -
      protectedQuadraticWith D q (scheduledProtectedEndpointPacket g originals).val| ≤
      |sourcePrefactor D true| * ((73 * 157 : ℝ) * B) / (D.N : ℝ) := by
  let x := protectedEndpointExterior p q originals
  let strict := decide (q < p)
  let P := ThermalPhaseSchedule.phaseAppends choices g strict
  let A := ThermalPhaseSchedule.connected P x
  have hx : x.val.2 = q := protectedEndpointExterior_earlier originals
  have hA : (scheduledProtectedEndpointPacket g originals).val = A :=
    scheduledProtectedEndpointPacket_eq_append g originals
  rw [hA] at endpoint paid ⊢
  have hr := protectedPartitionRawRows dom.2.2 choices g strict
  have hAdd := nativeValue_sub_eq g (ThermalPhaseSchedule.phaseFamily strict)
    (protectedRestEndpointReadoutV5 q P) (protectedPartitionRawReadout P) rest hr x
  change A.integral (pairedRestPayoffV6 q A) -
      A.integral (pairedPhysicalPayoffV6 x.val.2 A) =
    A.integral (fun u v => pairedRestPayoffV6 q A u v - pairedPhysicalPayoffV6 x.val.2 A u v)
    at hAdd
  rw [hx] at hAdd
  rw [← endpoint]
  change |sourcePrefactor D true * A.integral (pairedRestPayoffV6 q A) -
    sourcePrefactor D true * A.integral (pairedPhysicalPayoffV6 q A)| ≤ _
  rw [← mul_sub, hAdd, abs_mul]
  have h := abs_integral_of_paid_bound A _ (div_nonneg hB (Nat.cast_nonneg _)) paid
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

structure ScheduledProtectedEndpointDataV5 {D : Trial} {p q : Level}
    {choices : SourceChoices D} (g : Marked.NativeSchedule.AllGeometry choices)
    (originals : orderedOriginals D p q) (B : ℝ) : Prop where
  restRows : let strict := decide (q < p)
    (Marked.NativeSchedule.scheduledRows choices g (ThermalPhaseSchedule.phaseFamily strict)).Supports
      (protectedRestEndpointReadoutV5 q (ThermalPhaseSchedule.phaseAppends choices g strict))
  normalized : protectedPacketRestQuadraticV5 D q (scheduledProtectedEndpointPacket g originals).val 1 =
    activeQuadratic D .protectedPair p q 1
  difference : let A := (scheduledProtectedEndpointPacket g originals).val
    ReservedWithinMoveAEV6 D A.base (fun u =>
      ReservedWithinMoveAEV6 D (u.apply A.first).after (fun v =>
        |pairedRestPayoffV6 q A u v - pairedPhysicalPayoffV6 q A u v| ≤ B / (D.N : ℝ)))

def ScheduledProtectedEndpointDataV5Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ B : ℝ, 0 < B ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β → sourceTestDomain D K tag →
      ∃ choices : SourceChoices D, ∃ g : Marked.NativeSchedule.AllGeometry choices,
        ∀ (p q : Level) (originals : orderedOriginals D p q),
          ScheduledProtectedEndpointDataV5 g originals B

theorem pairedProtectedQuadraticEndpointV5_of_scheduledPaidData
    (rows : ScheduledProtectedEndpointDataV5Statement) :
    PairedProtectedQuadraticEndpointV5Statement := by
  apply pairedProtectedQuadraticEndpointV5_of_pricedRepresentative
  intro β hβ
  obtain ⟨B, hB, data⟩ := rows β hβ
  refine ⟨(73 * 157 : ℝ) * B * β^4, by positivity, ?_⟩
  intro D K tag hβD dom p q originals
  obtain ⟨choices,g,localData⟩ := data D K tag hβD dom
  let d := localData p q originals
  refine ⟨scheduledProtectedEndpointPacket g originals, ?_⟩
  refine (scheduledProtectedEndpointPriceV5_of_paid dom originals g hB.le d.restRows d.normalized d.difference).trans ?_
  have hpref : |sourcePrefactor D true| ≤ β^4 := by
    rw [← hβD]
    exact abs_source_prefactor D
  calc
    _ ≤ β^4 * ((73 * 157 : ℝ) * B) / (D.N : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpref (by positivity)) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem nativeProtectedRestEndpointRowsAtV5 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D}
    (g : Marked.NativeSchedule.AllGeometry choices) (strict : Bool) (q : ThermalPhaseSchedule.Exterior → Level) (meas : Measurable q) :
    (Marked.NativeSchedule.scheduledRows choices g (ThermalPhaseSchedule.phaseFamily strict)).Supports
      (fun x => protectedRestEndpointReadoutV5 (q x) (ThermalPhaseSchedule.phaseAppends choices g strict) x) := by
  let H := ThermalPhaseSchedule.phaseFamily strict
  let F := ThermalPhaseSchedule.phaseAppends choices g strict
  let f : ScheduledMoveRows.Readout F := fun x => protectedRestEndpointReadoutV5 (q x) F x
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance
    Marked.trialVarianceTransportV4 dom.2.2
  apply Marked.NativeSchedule.supports_scheduledRows g H f
  · intro J
    have hm := RestEndpoint.measurable_unweightedRest_atLevel dom g J q meas
    convert hm.indicator J.measurableSet_occupied using 1
    funext z
    by_cases hz : z ∈ J.occupied
    · have hc := J.occupied_subset_canonicalDomain hz
      simp [Marked.NativeSchedule.RowIndex.row, Marked.NativeSchedule.RowIndex.unweightedPayoff, hz, hc]
      rfl
    · simp [Marked.NativeSchedule.RowIndex.row, hz]
  · intro J
    refine ⟨576 * (96 * endpointWidth D.N), fun z => ?_⟩
    let C := J.row g
    by_cases hz : z ∈ C.occupied
    · let u := C.firstMove z.1.1 z.1.2
      let v := C.secondMove z.1.1 z.1.2 z.2
      let moves : Marked.SourceMoves D 4 := ⟨F.base z.1.1,F.first z.1.1,u,F.second z.1.1 u,v⟩
      unfold Marked.NativeSchedule.RowIndex.payoff
      rw [indicator_of_mem hz, abs_mul]
      exact mul_le_mul (reservedSourceWeightBound moves)
        (RestEndpoint.pairedRestPayoff_abs_le dom scalar (q z.1.1) (ThermalPhaseSchedule.connected F z.1.1) u v)
        (abs_nonneg _) (by norm_num)
    · unfold Marked.NativeSchedule.RowIndex.payoff
      rw [indicator_of_notMem hz, abs_zero]
      unfold endpointWidth
      positivity

theorem nativeProtectedRestEndpointRowsV5 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D}
    (g : Marked.NativeSchedule.AllGeometry choices) (strict : Bool) (q : Level) :
    (Marked.NativeSchedule.scheduledRows choices g (ThermalPhaseSchedule.phaseFamily strict)).Supports
      (protectedRestEndpointReadoutV5 q (ThermalPhaseSchedule.phaseAppends choices g strict)) :=
  nativeProtectedRestEndpointRowsAtV5 dom g strict (fun _ => q) measurable_const

theorem ScheduledProtectedEndpointDataV5.of_realizedEndpoint
    (restEndpoint : PairedProtectedRestEndpointV6Statement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {p q : Level} (originals : orderedOriginals D p q)
    {choices : SourceChoices D} (g : Marked.NativeSchedule.AllGeometry choices)
    {source : SourceChoices D} (realized : RealizedSourceChoices D source)
    (packet : protectedAppendsChoice D p q)
    (bound : packet.val = Marked.connectedAppendsOfRealized packet.val.base (by decide) source realized)
    (agreement : protectedPacketRestQuadraticV5 D q (scheduledProtectedEndpointPacket g originals).val 1 =
      protectedPacketRestQuadraticV5 D q packet.val 1)
    {B : ℝ} (paid : let A := (scheduledProtectedEndpointPacket g originals).val
      ReservedWithinMoveAEV6 D A.base (fun u =>
        ReservedWithinMoveAEV6 D (u.apply A.first).after (fun v =>
          |pairedRestPayoffV6 q A u v - pairedPhysicalPayoffV6 q A u v| ≤ B / (D.N : ℝ)))) :
    ScheduledProtectedEndpointDataV5 g originals B :=
  ⟨nativeProtectedRestEndpointRowsV5 dom g (decide (q < p)) q,
    agreement.trans (restEndpoint D K tag dom p q originals source realized packet bound), paid⟩

end SKUpper.Route
