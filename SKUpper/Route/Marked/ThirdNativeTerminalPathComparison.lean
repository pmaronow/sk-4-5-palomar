module
public import SKUpper.Route.Marked.ThirdNativeTerminalOrigins
public import SKUpper.Route.Marked.ThirdNativeTerminalComparison

@[expose] public section
noncomputable section
open Set FourPapersCommon
open scoped BigOperators
namespace SKUpper.Route.MarkedHeat.ThirdNative

theorem TerminalPath.weighted_meets_le_envelope
    {D : Trial} {A : SourceChoices D} {cs : List (Fin 2)}
    {xs ys : List (SplitRawTreeTest D)} {r : Fin (rankSlots cs) → ℝ} {C : ℝ}
    (path : TerminalPath A cs xs r C ys) (geometry : RealizedSourceChoices D A)
    {p q : Level} {v R value : ℝ} (hp : v ≤ cdf D p) (hq : v ≤ cdf D q) (hR : 0 ≤ R)
    (noTop : ∀ i, r i ∈ Ioo 0 (1-D.s) → freeQuantile D (r i) ≠ 1)
    (initial : ∀ X ∈ xs, NativeRankState D p q r ∅ 1 X.history)
    (factor : Fin 3 → SplitRawTreeTest D) (onPath : ∀ a, factor a ∈ ys)
    (pair : ∀ a, Fin (factor a).arity × Fin (factor a).arity)
    (distinct : ∀ a, (pair a).1 ≠ (pair a).2)
    (physical : |value| ≤ R * ∏ a, cube D (pairMeet (factor a).history.original (pair a)) ^ (1/3 : ℝ))
    (low : ∀ z, (∀ a, pairMeet (factor a).history.original (pair a) = z) → cdf D z < v →
      |value| ≤ R * ((cutCost D 8 * (varianceMap D z : ℝ)) * cube D z) ∨
        ∃ Y ∈ ys, ThreeChildrenAt Y.history.original.level Y.history.original.tree z) :
    |C * value| ≤ R * terminalEnvelope D v p q r := by
  have state := path.rankState geometry noTop initial
  apply weightedTerminalEnvelope_of_meets r (fun a => pairMeet (factor a).history.original (pair a))
    path.unit hR (fun a => (state _ (onPath a)).pair (distinct a)) physical
  intro z same small
  refine (low z same small).imp_right ?_
  rintro ⟨Y,hy,three⟩
  exact (state Y hy).ternary z (low_strictly_before_band D small hp)
    (low_strictly_before_band D small hq) (three.originalLabels _ _)

end SKUpper.Route.MarkedHeat.ThirdNative
