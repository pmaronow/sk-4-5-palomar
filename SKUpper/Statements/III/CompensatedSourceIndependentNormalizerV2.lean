module
public import SKUpper.Definitions.Local.III.Source

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

def CompensatedSourceIndependentNormalizerV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k →
  ∀ (choices : SourceChoices D), RealizedSourceChoices D choices →
  let A := choices k H
  ∀ (ζ : SourceParameters) (color : Fin 2),
    (∀ P : SourceTest D k,
      let F := rankedSourceTests D A ζ color P
      RankedSourceIntegrable D H.skeleton F ∧
      HasDerivWithinAt (fun x => originalTestValue D (sourceAxis ζ color x) H.original P)
        (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton F) (Icc 0 1) (ζ color : ℝ)) ∧
    ∀ (j : ℕ) (P : Fin j → SourceTest D k), 0 < j →
      let insert := fun B : AddressedAppend H =>
        let X : RawTreeTest D := ⟨k, H, fun _ => 1⟩
        let G := X.insert B (sourcePairTest D color (sourceDefect D))
        sourceConnectedValue B.after ζ (Fin.lastCases G.test (fun i σ => P i (σ ∘ B.keep.spin)))
      let F : RankedSourceTests H.vertices k := {
        oldPair := fun i j => if h : i ≠ j then insert (A.oldPair i j h) else 0
        oldFresh := fun i b => insert (A.oldFresh i b)
        separate := fun b c => insert (A.separate b c)
        same := fun b => insert (A.same b)
        branch := fun b w => insert (A.branch b w)
        independent := fun _ => 0 }
      RankedSourceIntegrable D H.skeleton F ∧
      HasDerivWithinAt (fun x => sourceConnectedValue H (sourceAxis ζ color x) P)
        (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton F) (Icc 0 1) (ζ color : ℝ)

end SKUpper
