module
public import SpineLinear
public import SpineExterior

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree Deletion
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

namespace Spine

lemma choose_zero (w : CompactWeights) (x : X) (a : ClockLevel) (T : CompactTree X) :
    T.choose w x a (fun _ => 0) = 0 := by
  simpa only [zero_mul] using T.choose_mulConst w x a 0 (fun _ => 0)

lemma exterior_zero (w : CompactWeights) (x : X) (a p : ClockLevel) (S : Spine X) :
    S.exterior w x a p (fun _ => 0) = 0 := by
  simpa only [choose_zero,zero_add] using
    (splitAtFork w x a p S .nil (fun _ => 0)).symm

lemma no_inner (w : CompactWeights) (x : X) (a p : ClockLevel)
    (S : Spine X) (L : CompactForest X) (f : CompactTree X → ℝ)
    (h : ∀ R : Spine X, f (R.plug (.fork p L)) = 0) :
    (S.plug (.fork p L)).choose w x a f =
      (CompactTree.fork p L).choose w x p (fun U => f (S.plug U)) := by
  rw [splitAtFork w x a p S L f]
  simp only [h,exterior_zero,add_zero]

lemma second_outside (s : ℝ) (hν : ∀ z, ν {z} = 0) (x y : X) (a p : ClockLevel)
    (S : Spine X) (L : CompactForest X) (hf : Ready f) :
    let w := CompactWeights.ofFree s ν
    let T := CompactTree.fork p L
    T.choose w x p (fun U => (S.plug U).choose w y a f) =
      T.run w p [x,y] (fun U => f (S.plug U)) +
        T.choose w x p (fun U => S.exterior w y a p (fun R => f (R.plug U))) := by
  intro w T
  rw [← sub_eq_iff_eq_add']
  change _ - T.choose w x p (fun U => U.choose w y p (fun V => f (S.plug V))) = _
  rw [← Ready.choose_sub ((hf.after_choice s hν y a).plug S) ((hf.plug S).after_choice s hν y p)]
  refine at_congr w x p L _ _ ?_
  intro P
  rw [splitAtFork,add_sub_cancel_left]

theorem split_pair (s : ℝ) (hν : ∀ z, ν {z} = 0) (x y : X) (a p : ClockLevel)
    (S : Spine X) (L : CompactForest X) (hf : Ready f)
    (h : ∀ R : Spine X, f (R.plug (.fork p L)) = 0) :
    let w := CompactWeights.ofFree s ν
    let T := CompactTree.fork p L
    (S.plug T).run w a [x,y] f =
      T.run w p [x,y] (fun U => f (S.plug U)) +
        T.choose w x p (fun U => S.exterior w y a p (fun R => f (R.plug U))) +
        S.exterior w x a p (fun R => T.choose w y p (fun U => f (R.plug U))) := by
  intro w T
  refine (splitAtFork w x a p S L (fun U => U.choose w y a f)).trans ?_
  exact congrArg₂ (· + ·) (second_outside s hν x y a p S L hf)
    (congrArg (S.exterior w x a p) (funext fun R => no_inner w y a p R L f h))

end Spine

end
end SKSharp.Heat
