module
public import SpinePruneTree

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical
namespace SKSharp.Heat
noncomputable section

variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {S : Spine X}

open CompactTree
local infixr:65 " +++ " => CompactForest.append
variable {V : CompactTree X} {l r A B P : CompactForest X} {f : CompactTree X → ℝ}

namespace Deletion

variable {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {keep : X → Prop} {g : CompactForest X → ℝ}

variable {F : CompactTree X → ℝ} {G : CompactForest X → ℝ}

theorem run_keep (hm : s + ν.real univ = 1) (hν : ∀ q, ν {q} = 0)
    (ho : Ordered a T) (ht : T.trimKeep keep = some U)
    {xs : List X} (hk : ∀ x ∈ xs, keep x) (hf : Ready f) (hF : Tracks keep F f) :
    T.run (.ofFree s ν) a xs F = U.run (.ofFree s ν) a xs f := by
  induction xs generalizing T U with
  | nil => exact hF T U ht
  | cons x xs ih =>
    let w := CompactWeights.ofFree s ν
    let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
    have hw : Normal w := normal hm hν
    let g (t : CompactTree X) := t.run w a xs f
    let H (t : CompactTree X) := if Ordered a t then t.run w a xs F else (t.trimKeep keep).elim 0 g
    have hH : Tracks keep H g := by
      intro t u htu
      unfold H
      split
      · next h => exact ih h htu (fun y hy => hk y (List.mem_cons_of_mem _ hy))
      · rw [htu];rfl
    have e := tree_law hw (hk _ List.mem_cons_self) a T ho (hf.run s hν a xs) hH
    rw [ht] at e
    exact (choice_order w x a T ho (fun t => t.run w a xs F) H
      (fun _ h => (ite_eq_left h).symm)).trans e

theorem run_trimKeep (hm : s + ν.real univ = 1) (hν : ∀ q, ν {q} = 0)
    (ho : Ordered a T) (ht : T.trimKeep keep = some U)
    {xs : List X} (hk : ∀ x ∈ xs, keep x) (hf : Ready f) (fallback : CompactTree X) :
    T.run (.ofFree s ν) a xs (fun B => f ((B.trimKeep keep).getD fallback)) =
      U.run (.ofFree s ν) a xs f :=
  run_keep hm hν ho ht hk hf (by intro t u htu; dsimp only; rw [htu]; rfl)

end Deletion

end
end SKSharp.Heat
