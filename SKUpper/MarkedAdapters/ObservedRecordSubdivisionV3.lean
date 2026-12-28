module
public import SKUpper.MarkedAdapters.FixedObservedPruningV3
public import SKUpper.Assemblies.III.PruneJointObservedRecordV2
import SKUpper.Joint.ContractedMeets
import all SKUpper.W.K_S_OldObservationLawStatement_1_31ef99cb1e0c.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

namespace SKUpper.Marked

open private observedTreeLaw_eq_of_meets from SKUpper.W.K_S_OldObservationLawStatement_1_31ef99cb1e0c.Main

theorem observedRecordSubdivisionV3 : ObservedRecordSubdivisionV2Statement := by
  intro m k l R hR G J hMeet path mark
  exact observedTreeLaw_eq_of_meets R hR G J path mark hMeet

theorem pruneJointObservedRecordV3 : PruneJointObservedRecordStatement :=
  pruneJointObservedRecordV2_of_parts sameOriginalTerminal_of_contraction
    fixedScheduleObservedPruningV3 observedRecordSubdivisionV3

end SKUpper.Marked
