module
public import USourceRealization
public import UPhysicalSourceEndpoint
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
public import SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Filter Set SKUpper
open scoped ENNReal

namespace SKSharp
noncomputable section

open private BindingTest BindingTest.value bindingTest_eq bindingOriginal_value bindingPrefix_value
  scalarRow_admissible from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main

theorem actualSingleForkBinding (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) : Nonempty (SingleForkRestoredBindingV4 D) := by
  have pruning := Marked.compensatedSourcePrunedRecordV3
  obtain ⟨A,hA⟩ := sourceRealization_at_time D clock.1.1
  let S : SingleForkRealizedSourceV4 D := ⟨A,hA⟩
  let appends (q : Level) := Marked.singleForkRealizedAppendsV4 q S.choices S.realized
  have hne (q : Level) : Nonempty (singleForkAppendsChoice D q) := ⟨appends q⟩
  have compare (q : Level) (hq : q ∈ physicalInterior) (test : BindingTest) :
      test.value q (appends q).val = test.value q (Classical.choice (hne q)).val :=
    bindingTest_eq clock (scalarRow_admissible D clock mass) pruning.2.1 pruning.2.2.2.1
      hq (appends q) (Classical.choice (hne q)) test
  have hval : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  have hm : MeasurableSet physicalInterior :=
    (measurableSet_lt measurable_const hval).inter (measurableSet_lt hval measurable_const)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro q hq
    unfold oneOriginalBothFreshQuadratic
    rw [dite_eq_left (hne q)]
    exact (compare q hq .fresh).symm
  · filter_upwards [ae_restrict_mem hm] with q hq
    unfold oneOriginalQuadratic
    rw [dite_eq_left (hne q)]
    exact compare q hq .full
  · filter_upwards [ae_restrict_mem hm] with q hq
    unfold singleForkFarBothOriginalQuadratic
    rw [dite_eq_left (hne q)]
    exact (compare q hq .original).trans (bindingOriginal_value q _)
  · filter_upwards [ae_restrict_mem hm] with q hq
    unfold singleForkTaggedPrefixQuadratic
    rw [dite_eq_left (hne q)]
    change singleForkTaggedPrefixWith D q (appends q).val =
      singleForkTaggedPrefixWith D q (Classical.choice (hne q)).val
    simpa only [bindingPrefix_value] using compare q hq .prefix

end
end SKSharp
