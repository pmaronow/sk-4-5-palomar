module
public import SpineReorder
public import HeatEndpointTests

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

open CompactShape

mutual
  def restore (φ : ClockLevel → ClockLevel) (a : ClockLevel) :
      CompactTree X → CompactTree X
    | .leaf A => .leaf A
    | .fork q ts => .fork (φ (max a q)) (restoreForest φ (max a q) ts)

  def restoreForest (φ : ClockLevel → ClockLevel) (a : ClockLevel) :
      CompactForest X → CompactForest X
    | .nil => .nil
    | .cons t ts => .cons (restore φ a t) (restoreForest φ a ts)
end

mutual
  theorem restore_realize (φ : ClockLevel → ClockLevel) (a : ClockLevel) :
      (t : CompactShape X) → (v : clocks t) →
        restore φ a (realize t v) = realize t (mapClocks φ t (clip a t v))
    | .leaf _, _ => rfl
    | .fork ts, v => by
      simp only [realize,clip,mapClocks,restore,restoreForest_realize]

  theorem restoreForest_realize (φ : ClockLevel → ClockLevel) (a : ClockLevel) :
      (ts : CompactForestShape X) → (v : forestClocks ts) →
        restoreForest φ a (realizeForest ts v) =
          realizeForest ts (mapForestClocks φ ts (clipForest a ts v))
    | .nil, _ => rfl
    | .cons t ts, v => by
      simp only [realizeForest,clipForest,mapForestClocks,restoreForest,
        restore_realize,restoreForest_realize]
end

lemma restore_append (φ : ClockLevel → ClockLevel) (a : ClockLevel) (l r : CompactForest X) :
    restoreForest φ a (l +++ r) = restoreForest φ a l +++ restoreForest φ a r := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons t ts _ ih => simp [CompactForest.append,restoreForest,ih]

theorem clock (h : Rearranged T U) (φ : ClockLevel → ClockLevel) (a : ClockLevel) :
    Rearranged (restore φ a T) (restore φ a U) := by
  induction h generalizing a with
  | refl => exact .refl _
  | symm _ ih => exact (ih _).symm
  | trans _ _ ih ih' => exact (ih _).trans (ih' _)
  | inside p l r _ ih =>
    simp only [restore,restore_append,restoreForest]
    exact .inside _ _ _ (ih _)
  | swap =>
    simp only [restore,restore_append]
    exact .swap _ _ _ _ _
  | flat p l b r =>
    simp only [restore,restore_append,restoreForest,max_eq_left (le_max_right a p)]
    exact .flat _ _ _ _

end Rearranged

end
end SKSharp.Heat
