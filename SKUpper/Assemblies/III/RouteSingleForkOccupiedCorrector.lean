module
public import SKUpper.Assemblies.III.RouteSingleForkOccupiedCount
public import SKUpper.Route.SelectedCorrectorRows

@[expose] public section
noncomputable section
open Set
open scoped BigOperators ENNReal

namespace SKUpper.Route

open Marked.NativeSchedule

theorem selectedCorrector_of_nativeOccupiedRows {D : Trial} (clock : VarianceClockGeometry D)
    (choices : SourceChoices D) (g : AllGeometry choices) (B : SingleForkRestoredBindingV4 D)
    (row : Fin (scheduledRows choices g singleForkFamily).rowCount → SelectedCorrectorMeasuredRow)
    (expands : ∀ q ∈ physicalInterior, B.source.bothFresh q = ∑ i, (row i).value q)
    {cap : ℝ} (cap_nonneg : 0 ≤ cap)
    (inactive : ∀ i ∉ singleForkOccupiedRows choices g,
      (row i).amplitudeMass + (row i).variationMass = 0)
    (active : ∀ i ∈ singleForkOccupiedRows choices g,
      (row i).amplitudeMass + (row i).variationMass ≤ cap) :
    ∃ P : Level → ℝ, Measurable P ∧
      (∀ q ∈ physicalInterior, P (varianceMap D q) = -B.source.bothFresh q) ∧
      ∀ w : Level, ENNReal.ofReal |P w| + eVariationOn P univ ≤
        ENNReal.ofReal ((singleForkOccupiedRowBound : ℝ) * cap) := by
  have mass := singleForkScheduled_sum_le_of_occupied choices g
    (fun i => (row i).amplitudeMass + (row i).variationMass) cap_nonneg inactive active
  have h (i : Fin (scheduledRows choices g singleForkFamily).rowCount) := (row i).integratedBounds
  obtain ⟨P, hP, read, bound⟩ := selectedCorrector_of_integratedRows clock
    (fun i => (row i).value) (fun i => (row i).amplitudeMass) (fun i => (row i).variationMass)
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1) (fun i => (h i).2.2.2)
  exact ⟨P, hP, fun q hq => (read q).trans (congrArg Neg.neg (expands q hq).symm),
    fun w => (bound w).trans (ENNReal.ofReal_le_ofReal mass)⟩

end SKUpper.Route
