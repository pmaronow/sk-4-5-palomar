module
public import SpineReorder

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

namespace Rearranged

theorem Stable.swap_choose (hf : Stable f) (w : CompactWeights) (x : X)
    (a p : ClockLevel) (l A B r : CompactForest X) :
    choose w x a (.fork p (l +++ A +++ B +++ r)) f =
      choose w x a (.fork p (l +++ B +++ A +++ r)) f := by
  have e (l A B r : CompactForest X) :
      f (.fork p (l +++ A +++ B +++ r)) = f (.fork p (l +++ B +++ A +++ r)) :=
    hf (.swap p l A B r)
  have el := funext fun l' => e l' A B r
  have ea := funext fun A' => e l A' B r
  have eb := funext fun B' => e l A B' r
  have er := funext fun r' => e l A B r'
  have ec : f (.fork p (.cons (twig x) (l +++ A +++ B +++ r))) =
      f (.fork p (.cons (twig x) (l +++ B +++ A +++ r))) := e (.cons (twig x) l) A B r
  have ei := funext fun z => hf ((swap p l A B r).branch z x)
  have hn : (l +++ A +++ B +++ r).length = (l +++ B +++ A +++ r).length := by
    simp only [Spine.length_append]
    omega
  simp only [choose,choose_append]
  rw [el,ea,eb,er,ec,hn,ei]
  ring

theorem Stable.flat_choose (hf : Stable f) (hw : w.left = w.right)
    (x : X) (a p : ClockLevel) (l b r : CompactForest X) :
    choose w x a (.fork p (l +++ .cons (.fork p b) r)) f =
      choose w x a (.fork p (l +++ b +++ r)) f := by
  have e (l b r : CompactForest X) :
      f (.fork p (l +++ .cons (.fork p b) r)) = f (.fork p (l +++ b +++ r)) :=
    hf (.flat p l b r)
  have el := funext fun l' => e l' b r
  have eb := funext fun b' => e l b' r
  have er := funext fun r' => e l b r'
  have ec : f (.fork p (.cons (twig x) (l +++ .cons (.fork p b) r))) =
      f (.fork p (.cons (twig x) (l +++ b +++ r))) := e (.cons (twig x) l) b r
  have ed : f (.fork p (l +++ .cons (.fork p (.cons (twig x) b)) r)) =
      f (.fork p (.cons (twig x) (l +++ b +++ r))) := by
    refine (e _ _ _).trans ?_
    exact hf (.swap p .nil l (.cons (twig x) .nil) (b +++ r))
  have ei := funext fun z => hf ((flat p l b r).branch z x)
  rw [choose,Spine.choose_frame,choose,choose,choose_append,choose_append]
  rw [el,eb,er,ec,ed,ei]
  simp only [hw,Spine.length_append,CompactForest.length,Nat.cast_add,Nat.cast_one,
    Ioo_self,Measure.restrict_empty,integral_zero_measure]
  ring

end Rearranged

end
end SKSharp.Heat
