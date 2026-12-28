module
public import SKUpper.Marked.ProtectedHeat

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper.Marked

def RankedSourceSections {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : RankedSourceTests v k) : Prop :=
  let ω := addressRankMeasure D T
  (∀ i, AEStronglyMeasurable (F.oldFresh i) ω) ∧
  AEStronglyMeasurable (Function.uncurry F.separate) (ω.prod ω) ∧
  AEStronglyMeasurable (fun a => cdf D (choiceAddress D T a).2 * F.same a) ω ∧
  AEStronglyMeasurable (fun r : AddressChoice v × ℝ =>
    if (choiceAddress D T r.1).2 < freeQuantile D r.2 then F.branch r.1 r.2 else 0)
    (ω.prod (freeRanks D.s)) ∧
  AEStronglyMeasurable F.independent (freeRanks D.s)

def ChosenSourceChartsStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∃ A : SourceChoices D,
      (∀ (k : ℕ) (H : HistoryTree k), 0 < k →
        CanonicalAppendGeometry (A k H) ∧
        ∀ ζ color P, RankedSourceSections D H.skeleton (rankedSourceTests D (A k H) ζ color P)) ∧
      ∀ (Z : SourceTest D 4) (ζ : SourceParameters) (moves : List (Fin 2)),
        moves.length ≤ 1 → Measurable (protectedJet A Z (fun _ => 1) ζ moves)

def ProtectedMixedSourceInputStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∃ A : SourceChoices D, RealizedSourceChoices D A ∧
      ∀ (π : Measure ProtectedIndex) (Z : SourceTest D 4) (w : ProtectedIndex → ℝ),
        Integrable w π →
        ∀ ζ moves, moves.length ≤ 1 → AEStronglyMeasurable (protectedJet A Z w ζ moves) π

end SKUpper.Marked
