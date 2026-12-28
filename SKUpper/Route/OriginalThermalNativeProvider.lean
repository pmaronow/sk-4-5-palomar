module
public import SKUpper.Marked.NativeScheduledSupports
public import SKUpper.Route.ThermalPhaseSchedule

@[expose] public section
noncomputable section

namespace SKUpper.Route

private theorem nativeExpansion : ThermalPhaseSchedule.NativeExpansion := by
  intro D choices geometry family read
  exact Marked.NativeSchedule.nativeValue_eq_scheduledEvaluate choices geometry family read

theorem measuredProtectedThermalPhases_native : MeasuredProtectedThermalPhasesV1Statement :=
  ThermalPhaseSchedule.measuredProtectedThermalPhases_of_nativeExpansion nativeExpansion

theorem pairedOriginalThermalChartsV6_of_nativeSchedule : PairedOriginalThermalChartsV6Statement :=
  originalThermalCharts_of_oneSelection measuredProtectedThermalPhases_native

end SKUpper.Route
