module
public import SKUpper.Route.Marked.ClockOnlyRootDerivative
public import SKUpper.Route.Marked.RoundedClockRootPair
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
open SKUpper.Marked

namespace SKUpper.Route.MarkedHeat

open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

theorem roundedClockOnlyRoot_hasDerivAt_independentPair (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    let M := sourceMesh H.original
    let R := fun t => M.row (compensatingOnlyRow D ζ color t) j
    HasDerivAt (fun t => rootNormalizer (R t))
      (rootNormalizer (R x) * (D.s * (-(incidentVariance D / 2) *
        (1 - roundedClockIndependentPair D H j (R x) color)))) x := by
  intro M R
  have hr : AdmissibleRow (R x) := admissible_rounded _
    (PartialVarianceDirection.clock.admissible D K tag dom ζ color x) M j
  have h := roundedClockOnlyRoot_hasDerivAt D K tag dom H ζ color j hx
  dsimp only at h
  rw [roundedClockEntryScore_rootAverage D H j (R x) hr color rfl rfl] at h
  exact h

end SKUpper.Route.MarkedHeat
