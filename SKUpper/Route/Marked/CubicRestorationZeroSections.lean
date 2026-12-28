module
public import SKUpper.Route.Marked.MixedCubicSuffixRankSections
import all SKUpper.Route.Marked.MixedCubicSuffixRankSections
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private rankChartsAt_fixed from SKUpper.Route.Marked.MixedCubicSuffixRankSections

theorem splitRankIntegrable_of_uniform_bound
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (realized : RealizedSourceChoices D A) (c : Fin 2) (moves : List (Fin 2))
    (t : ℝ) (pre : List (SplitRawTreeTest D)) (X : SplitRawTreeTest D)
    (post : List (SplitRawTreeTest D)) (hk : 0 < X.arity) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ u : WithinMove X.history.vertices X.arity,
      |splitSourceJet A t false moves (pre ++ [X.insert (u.apply (A X.arity X.history)) c false] ++ post)| ≤ M)
    (hi : ∀ w : ℝ,
      |splitSourceJet A t false moves (pre ++
        [X,splitIndependentRawTest D ((A X.arity X.history).independent w) c false] ++ post)| ≤ M) :
    RankedSourceIntegrable D X.history.skeleton (activeSplitTestsV3 X (A X.arity X.history) c false
      (fun ys => splitSourceJet A t false moves (pre ++ ys ++ post))) := by
  obtain ⟨⟨g,hg,hagree⟩,hind⟩ := rankChartsAt_fixed dom A realized c moves t pre X post
  exact splitRankIntegrable_of_legalCharts X (A X.arity X.history) c false _ hk g hg hagree hind hM hw hi

end SKUpper.Route.MarkedHeat.CubicRestoration
