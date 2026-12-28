module
public import SKUpper.Route.Marked.CubicRestorationAxisStep
import all SKUpper.Route.Marked.CubicRestorationAxisState
import all SKUpper.Route.Marked.CubicRestorationAxisBase
import all SKUpper.Route.Marked.CubicRestorationAxisStep
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private AxisFactorLists SplitAxisBound from SKUpper.Route.Marked.CubicRestorationAxisState
open private axisComponent splitAxis_nil from SKUpper.Route.Marked.CubicRestorationAxisBase
open private splitAxis_cons from SKUpper.Route.Marked.CubicRestorationAxisStep

private theorem splitAxis_closed (jets : CompensatedSourceRepeatedSourceJetStatement)
    (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (moves : List (Fin 2)) :
    ∀ (L : ℕ) (B : ℝ), 1 ≤ B → ActiveBoundedAxisV3 1
      (fun i t (z : AxisFactorLists D L B) => axisComponent A moves i t z.val) := by
  induction moves with
  | nil => exact splitAxis_nil jets normal dom A hA
  | cons c moves ih =>
    intro L B hB
    exact splitAxis_cons dom A hA c moves L B hB (ih (L+2) (2*B) (by linarith))

theorem restoredSplitJet_hasDerivWithinAt (jets : CompensatedSourceRepeatedSourceJetStatement)
    (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (moves : List (Fin 2)) (xs : List (SplitRawTreeTest D))
    {B : ℝ} (hB : 1 ≤ B)
    (tests : ∀ X ∈ xs, 0 < X.arity ∧ (∀ σ, |X.scalarTest σ| ≤ B) ∧ ∀ σ, |X.restTest σ| ≤ B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x => splitSourceJet A x false moves xs)
      (restoredSplitJet A t moves xs) (Icc 0 1) t := by
  let L := (xs.map SplitRawTreeTest.arity).sum
  let z : AxisFactorLists D L B := ⟨xs, le_rfl, tests⟩
  have hd := (splitAxis_closed jets normal dom A hA moves L B hB).2.1 0 (by decide) t ht z
  exact hd

end SKUpper.Route.MarkedHeat.CubicRestoration
