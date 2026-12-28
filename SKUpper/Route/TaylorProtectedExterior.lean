module
public import SKUpper.Route.PricedProtectedSiteEndpoint
public import SKUpper.Route.Marked.RestEndpointAgreement
public import SKUpper.Assemblies.III.TaylorEndpointRankChartsV2
import SKUpper.Marked.NativeScheduleSelection

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route

abbrev OrderedProtectedExterior (D : Trial) :=
  {z : Level × Level // orderedOriginals D z.1 z.2}

private theorem measurableSet_prescribedOriginal (D : Trial) :
    MeasurableSet {p : Level | prescribedOriginal D p} := by
  have interior : MeasurableSet physicalInterior :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  exact interior.inter (freeMeasure D).isClosed_support.measurableSet

private theorem measurableSet_orderedProtected (D : Trial) :
    MeasurableSet {z : Level × Level | orderedOriginals D z.1 z.2} :=
  ((measurableSet_prescribedOriginal D).preimage measurable_fst).inter
    (((measurableSet_prescribedOriginal D).preimage measurable_snd).inter
      (measurableSet_le (measurable_subtype_coe.comp measurable_snd)
        (measurable_subtype_coe.comp measurable_fst)))

private theorem measurable_tieUpper : Measurable protectedEndpointTieUpper := by
  unfold protectedEndpointTieUpper
  fun_prop

theorem measurable_protectedEndpointExterior (D : Trial) :
    Measurable (fun z : OrderedProtectedExterior D => protectedEndpointExterior z.val.1 z.val.2 z.property) := by
  have hp := (measurable_subtype_coe (p := fun z : Level × Level => orderedOriginals D z.1 z.2)).fst
  have hq := (measurable_subtype_coe (p := fun z : Level × Level => orderedOriginals D z.1 z.2)).snd
  have he : (fun z : OrderedProtectedExterior D => (protectedEndpointExterior z.val.1 z.val.2 z.property).val) =
      fun z => if z.val.2 < z.val.1 then z.val else (protectedEndpointTieUpper z.val.2,z.val.2) := by
    funext z
    unfold protectedEndpointExterior
    split_ifs <;> rfl
  apply Measurable.subtype_mk
  change Measurable (fun z : OrderedProtectedExterior D =>
    (protectedEndpointExterior z.val.1 z.val.2 z.property).val)
  rw [he]
  exact Measurable.ite (measurableSet_lt hq hp) measurable_subtype_coe
    ((measurable_tieUpper.comp hq).prodMk hq)

private def nativeProtectedPhaseValue {D : Trial} {choices : SourceChoices D}
    (g : Marked.NativeSchedule.AllGeometry choices) (strict : Bool) (x : ThermalPhaseSchedule.Exterior) : ℝ :=
  let P := ThermalPhaseSchedule.phaseAppends choices g strict
  sourcePrefactor D true * ScheduledMoveRows.nativeValue P
    (fun y => protectedRestEndpointReadoutV5 y.val.2 P y) x

private theorem measurable_nativeProtectedPhaseValue {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D}
    (g : Marked.NativeSchedule.AllGeometry choices) (strict : Bool) :
    Measurable (nativeProtectedPhaseValue g strict) :=
  measurable_const.mul (nativeProtectedRestEndpointRowsAtV5 dom g strict
    (fun y => y.val.2) measurable_subtype_coe.snd).measurableNative

private theorem protectedPhaseValue_agrees {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D}
    (g : Marked.NativeSchedule.AllGeometry choices) (z : OrderedProtectedExterior D) :
    activeQuadratic D .protectedPair z.val.1 z.val.2 1 =
      nativeProtectedPhaseValue g (decide (z.val.2 < z.val.1))
        (protectedEndpointExterior z.val.1 z.val.2 z.property) := by
  let x := protectedEndpointExterior z.val.1 z.val.2 z.property
  let P := ThermalPhaseSchedule.phaseAppends choices g (decide (z.val.2 < z.val.1))
  have hpacket := scheduledProtectedEndpointPacket_eq_append g z.property
  have hx : x.val.2 = z.val.2 := protectedEndpointExterior_earlier z.property
  rw [← RestEndpoint.restQuadratic_eq_active dom.2.2 z.property (scheduledProtectedEndpointPacket g z.property) 1]
  change sourcePrefactor D true * (scheduledProtectedEndpointPacket g z.property).val.integral
    (pairedRestPayoffV6 z.val.2 (scheduledProtectedEndpointPacket g z.property).val) =
      sourcePrefactor D true * (ThermalPhaseSchedule.connected P x).integral
        (pairedRestPayoffV6 x.val.2 (ThermalPhaseSchedule.connected P x))
  rw [hx,hpacket]

theorem protectedQuadratic_measurable {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) :
    Measurable (fun z : OrderedProtectedExterior D => activeQuadratic D .protectedPair z.val.1 z.val.2 1) := by
  let g := Marked.NativeSchedule.selectedGeometry K tag dom
  let x := fun z : OrderedProtectedExterior D => protectedEndpointExterior z.val.1 z.val.2 z.property
  have hp := (measurable_subtype_coe (p := fun z : Level × Level => orderedOriginals D z.1 z.2)).fst
  have hq := (measurable_subtype_coe (p := fun z : Level × Level => orderedOriginals D z.1 z.2)).snd
  have eq (z : OrderedProtectedExterior D) :
      activeQuadratic D .protectedPair z.val.1 z.val.2 1 =
        if z.val.2 < z.val.1 then nativeProtectedPhaseValue g true (x z)
          else nativeProtectedPhaseValue g false (x z) := by
    rw [protectedPhaseValue_agrees dom g z]
    split_ifs with h <;> simp [h,x]
  simp_rw [eq]
  exact Measurable.ite (measurableSet_lt hq hp)
    ((measurable_nativeProtectedPhaseValue dom g true).comp (measurable_protectedEndpointExterior D))
    ((measurable_nativeProtectedPhaseValue dom g false).comp (measurable_protectedEndpointExterior D))

theorem protectedQuadratic_aestronglyMeasurable {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {π : Measure (Level × Level)}
    (support : ∀ᵐ z ∂π, orderedOriginals D z.1 z.2) :
    AEStronglyMeasurable (fun z => activeQuadratic D .protectedPair z.1 z.2 1) π := by
  obtain ⟨f,hf,he⟩ := (MeasurableEmbedding.subtype_coe (measurableSet_orderedProtected D)).exists_measurable_extend
    (protectedQuadratic_measurable dom) (fun _ => ⟨(0 : ℝ)⟩)
  exact hf.aestronglyMeasurable.congr (support.mono fun z hz => congrFun he ⟨z,hz⟩)

theorem protectedQuadratic_on_taylorDomain {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {j : ℕ} {d : ℝ} {π : Measure (Level × Level)}
    (priced : TaylorPriceDomain D .protectedPair j d π) :
    AEStronglyMeasurable (fun z => activeQuadratic D .protectedPair z.1 z.2 1) π :=
  protectedQuadratic_aestronglyMeasurable dom priced.2.1

end SKUpper.Route
