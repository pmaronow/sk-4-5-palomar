module
public import SpineSwap
public import SpineThermal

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

theorem Stable.choose (hf : Stable f) (hw : w.left = w.right) (x : X) (a : ClockLevel) :
    Stable (fun t => t.choose w x a f) := by
  intro t u h
  induction h generalizing a f with
  | refl => rfl
  | symm _ ih => exact (ih hf a).symm
  | trans _ _ ih ih' => exact (ih hf a).trans (ih' hf a)
  | swap p l b c r => exact hf.swap_choose w x a p l b c r
  | flat p l b r => exact hf.flat_choose hw x a p l b r
  | @inside p l r t u he ih =>
    let s : Spine X := .fork p l .hole r
    change (s.plug t).choose w x a f = (s.plug u).choose w x a f
    rw [Spine.split,Spine.split]
    have h₁ := ih (hf.plug s) (s.cut a)
    have h₂ := funext fun S => hf (he.spine S)
    exact congrArg₂ (· + ·) h₁ (congrArg (Spine.outside w x a s) h₂)

theorem Stable.run (hf : Stable f) (hw : w.left = w.right) (xs : List X) (a : ClockLevel) :
    Stable (fun t => t.run w a xs f) := by
  induction xs with
  | nil => exact hf
  | cons x xs ih => exact ih.choose hw x a

theorem chart_spine (z : Fin 4 → X) (x y : X) (p q : ClockLevel) :
    Rearranged ((Spine.side x y p q).plug (Spine.star z p)) (Spine.chart z x y p q) := by
  unfold Spine.side Spine.chart
  split_ifs
  · exact .refl _
  · simpa only [CompactForest.append_nil] using!
      (flat p (.cons (.fork q (Spine.two x y)) .nil) (Spine.four z) .nil)
  · simpa only [CompactForest.append_nil] using! (flat p (Spine.two x y) (Spine.four z) .nil)

theorem Stable.run_chart (hf : Stable f) (hw : w.left = w.right)
    (xs : List X) (z : Fin 4 → X) (x y : X) (p q : ClockLevel) :
    (Spine.chart z x y p q).run w 0 xs f =
      ((Spine.side x y p q).plug (Spine.star z p)).run w 0 xs f :=
  ((hf.run hw xs 0) (chart_spine z x y p q)).symm

end Rearranged

end
end SKSharp.Heat
