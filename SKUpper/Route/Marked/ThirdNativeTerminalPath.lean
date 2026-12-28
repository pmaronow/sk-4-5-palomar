module
public import SKUpper.Route.Marked.ThirdNativeRankTape
public import SKUpper.Route.Marked.ThirdNativeLast

@[expose] public section
noncomputable section
open Set FourPapersCommon QuantitativePaper
namespace SKUpper.Route.MarkedHeat.ThirdNative

inductive TerminalStep {D : Trial} (A : SourceChoices D) (c : Fin 2) :
    List (SplitRawTreeTest D) → ℝ × ℝ → ℝ → List (SplitRawTreeTest D) → Prop
  | within (pre : List (SplitRawTreeTest D)) (X : SplitRawTreeTest D) (post : List (SplitRawTreeTest D))
      (u : WithinMove X.history.vertices X.arity) (occupied : occupiedMove D X.history.skeleton u)
      (charged : moveCDF D X.history.skeleton u ≠ 0) :
      TerminalStep A c (pre ++ X::post) (moveRankPair u) (moveCDF D X.history.skeleton u)
        (pre ++ X.insert (u.apply (A X.arity X.history)) c true ::post)
  | independent (pre : List (SplitRawTreeTest D)) (X : SplitRawTreeTest D) (post : List (SplitRawTreeTest D))
      (w : ℝ) (active : w ∈ Ioo 0 (1-D.s)) :
      TerminalStep A c (pre ++ X::post) (w,0) 1
        (pre ++ X::splitIndependentRawTest D ((A X.arity X.history).independent w) c true ::post)

inductive TerminalPath {D : Trial} (A : SourceChoices D) :
    (cs : List (Fin 2)) → List (SplitRawTreeTest D) → (Fin (rankSlots cs) → ℝ) →
      ℝ → List (SplitRawTreeTest D) → Prop
  | nil (xs : List (SplitRawTreeTest D)) : TerminalPath A [] xs Fin.elim0 1 xs
  | cons {c : Fin 2} {cs : List (Fin 2)} {xs ys zs : List (SplitRawTreeTest D)}
      {r : ℝ × ℝ} {s : Fin (rankSlots cs) → ℝ} {u v : ℝ}
      (first : TerminalStep A c xs r u ys) (next : TerminalPath A cs ys s v zs) :
      TerminalPath A (c::cs) xs (prependPair r s) (u*v) zs

end SKUpper.Route.MarkedHeat.ThirdNative
