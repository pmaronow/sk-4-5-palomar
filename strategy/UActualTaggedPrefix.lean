module
public import UActualBinding
public import SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory SKUpper
open scoped Classical

namespace SKSharp
noncomputable section

open private taggedPrefix_factor_of_stemLaw singleFork_stemEntryLaw_native measurable_nativeEnteringState
  physicalRow_admissible taggedPrefix_measurable_of_restricted scalarRowData_of_clock modelFirst
  measurable_modelFirst modelFirst_eq_restricted from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

theorem actualTaggedPrefix_factor {D : Trial} (clock : VarianceClockGeometry D)
    {q : Level} (hq : prescribedOriginal D q) (A : singleForkAppendsChoice D q) :
    singleForkTaggedPrefixWith D q A.val =
      (sourcePrefactor D false*restrictedCumulantSum D A.val 0 1 q q)*singleForkPrefixVariance D q := by
  let record := Marked.compensatedSourcePrunedRecordV3
  exact taggedPrefix_factor_of_stemLaw record.2.2.2.2.1 record.2.2.2.2.2
    D (physicalRow_admissible D) q A
    (singleFork_stemEntryLaw_native D clock.1.1 q hq.1.1 A.val.base.original A.property.1)
    (measurable_nativeEnteringState D q)

theorem actualTaggedPrefix_measurable {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) :
    AEStronglyMeasurable (singleForkTaggedPrefixQuadratic D) ((freeMeasure D).restrict physicalInterior) := by
  let record := Marked.compensatedSourcePrunedRecordV3
  have hFactor (q : Level) (hq : prescribedOriginal D q) (h : Nonempty (singleForkAppendsChoice D q)) :=
    actualTaggedPrefix_factor clock hq (Classical.choice h)
  have hScalar := scalarRowData_of_clock D clock mass
  have hSame := record.2.1
  have hMarginal := record.2.2.2.1
  have hObserved := record.2.2.2.2.2
  obtain ⟨A,hA⟩ := sourceRealization_at_time D clock.1.1
  refine taggedPrefix_measurable_of_restricted D hFactor (modelFirst D)
    (measurable_modelFirst hMarginal D hScalar).aestronglyMeasurable (fun q _ => ?_)
  have h : Nonempty (singleForkAppendsChoice D q) := ⟨Marked.singleForkRealizedAppendsV4 q A hA⟩
  rw [dite_eq_left h]
  exact modelFirst_eq_restricted hSame hMarginal hObserved D hScalar q (Classical.choice h)

end
end SKSharp
