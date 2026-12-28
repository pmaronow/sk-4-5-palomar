module
public import SKUpper.Route.Marked.ClockSupportingTransportAssembly
public import SKUpper.Route.Marked.ClockCofactorOriginalRows
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open SKUpper.Marked

namespace SKUpper.Route.MarkedHeat

open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

theorem supportingClockContactTransport (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) : SupportingClockContactTransportOn D := by
  apply supportingClockContactTransport_of_originalRows D K tag domain
  intro k H _ η color j z
  have hR : AdmissibleRow ((sourceMesh H.original).row (twoProbeRow D η) j) := admissible_rounded _
    ((physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 η) (sourceMesh H.original) j
  exact clockObservedContactScore_eq_originalPhysical D H (twoProbeRow D η) rfl rfl j hR color (incidentVariance D) z

end SKUpper.Route.MarkedHeat
