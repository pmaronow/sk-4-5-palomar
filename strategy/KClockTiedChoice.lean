module
public import KCompactWindowSupport
public import SpineSwap

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

open CompactTree
local infixr:65 " +++ " => CompactForest.append

def CompactWeights.tiedLeft (w : CompactWeights) (a q : ClockLevel) : ℝ :=
  if a=q then w.right q else w.left q

mutual
  def CompactTree.chooseTied (w : CompactWeights) (x : X) (a : ClockLevel) :
      CompactTree X → (CompactTree X → ℝ) → ℝ
    | .leaf A, f => f (.leaf (x ::ₘ A)) -
        ∫ q in Ioc a 1, f (branchAt q x (.leaf A)) ∂w.free
    | .fork q cs, f =>
        chooseTiedChildren w x q cs (fun ds => f (.fork q ds)) +
          (w.tiedLeft a q-(cs.length:ℝ)*w.right q)*f (.fork q (.cons (twig x) cs)) -
            ∫ r in Ioo a q, f (branchAt r x (.fork q cs)) ∂w.free

  def CompactTree.chooseTiedChildren (w : CompactWeights) (x : X) (a : ClockLevel) :
      CompactForest X → (CompactForest X → ℝ) → ℝ
    | .nil, _ => 0
    | .cons T cs, f => T.chooseTied w x a (fun U => f (.cons U cs)) +
        chooseTiedChildren w x a cs (fun ds => f (.cons T ds))
end

def CompactTree.runTied (w : CompactWeights) (a : ClockLevel) :
    List X → CompactTree X → (CompactTree X → ℝ) → ℝ
  | [], T, f => f T
  | x::xs, T, f => T.chooseTied w x a (fun U => U.runTied w a xs f)

theorem chooseTied_append (w : CompactWeights) (x : X) (q : ClockLevel)
    (l r : CompactForest X) (g : CompactForest X → ℝ) :
    chooseTiedChildren w x q (l +++ r) g =
      chooseTiedChildren w x q l (fun L => g (L +++ r)) +
      chooseTiedChildren w x q r (fun R => g (l +++ R)) := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) generalizing g with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append,chooseTiedChildren]
  | cons T ts _ ih =>
    simp only [CompactForest.append,chooseTiedChildren]
    rw [ih]
    ring

private theorem chooseTied_frame (w : CompactWeights) (x : X) (q : ClockLevel)
    (l r : CompactForest X) (T : CompactTree X) (g : CompactForest X → ℝ) :
    chooseTiedChildren w x q (l +++ .cons T r) g =
      T.chooseTied w x q (fun U => g (l +++ .cons U r)) +
      (chooseTiedChildren w x q l (fun L => g (L +++ .cons T r)) +
        chooseTiedChildren w x q r (fun R => g (l +++ .cons T R))) := by
  rw [chooseTied_append,chooseTiedChildren]
  ring

namespace Rearranged

theorem Stable.swap_chooseTied {f : CompactTree X → ℝ} (hf : Stable f)
    (w : CompactWeights) (x : X) (a p : ClockLevel) (l A B r : CompactForest X) :
    chooseTied w x a (.fork p (l +++ A +++ B +++ r)) f =
      chooseTied w x a (.fork p (l +++ B +++ A +++ r)) f := by
  have e (l A B r : CompactForest X) :
      f (.fork p (l +++ A +++ B +++ r)) = f (.fork p (l +++ B +++ A +++ r)) :=
    hf (.swap p l A B r)
  have ec : f (.fork p (.cons (twig x) (l +++ A +++ B +++ r))) =
      f (.fork p (.cons (twig x) (l +++ B +++ A +++ r))) := e (.cons (twig x) l) A B r
  have ei := funext fun z => hf ((swap p l A B r).branch z x)
  have hn : (l +++ A +++ B +++ r).length = (l +++ B +++ A +++ r).length := by
    simp only [Spine.length_append]
    omega
  simp only [chooseTied,chooseTied_append]
  rw [funext (fun l' => e l' A B r),funext (fun A' => e l A' B r),
    funext (fun B' => e l A B' r),funext (fun r' => e l A B r'),ec,hn,ei]
  ring

theorem Stable.flat_chooseTied {f : CompactTree X → ℝ} (hf : Stable f) (w : CompactWeights)
    (x : X) (a p : ClockLevel) (l b r : CompactForest X) :
    chooseTied w x a (.fork p (l +++ .cons (.fork p b) r)) f =
      chooseTied w x a (.fork p (l +++ b +++ r)) f := by
  have e (l b r : CompactForest X) :
      f (.fork p (l +++ .cons (.fork p b) r)) = f (.fork p (l +++ b +++ r)) :=
    hf (.flat p l b r)
  have ec : f (.fork p (.cons (twig x) (l +++ .cons (.fork p b) r))) =
      f (.fork p (.cons (twig x) (l +++ b +++ r))) := e (.cons (twig x) l) b r
  have ed : f (.fork p (l +++ .cons (.fork p (.cons (twig x) b)) r)) =
      f (.fork p (.cons (twig x) (l +++ b +++ r))) := by
    refine (e _ _ _).trans ?_
    exact hf (.swap p .nil l (.cons (twig x) .nil) (b +++ r))
  have ei := funext fun z => hf ((flat p l b r).branch z x)
  rw [chooseTied,chooseTied_frame,chooseTied,chooseTied,chooseTied_append,chooseTied_append]
  rw [funext (fun l' => e l' b r),funext (fun b' => e l b' r),
    funext (fun r' => e l b r'),ec,ed,ei]
  simp only [CompactWeights.tiedLeft,ite_true,Spine.length_append,CompactForest.length,
    Nat.cast_add,Nat.cast_one,Ioo_self,Measure.restrict_empty,integral_zero_measure]
  ring

theorem Stable.chooseTied {f : CompactTree X → ℝ} (hf : Stable f)
    (w : CompactWeights) (x : X) (a : ClockLevel) :
    Stable (fun t => t.chooseTied w x a f) := by
  intro t u h
  induction h generalizing a f with
  | refl => rfl
  | symm _ ih => exact (ih hf a).symm
  | trans _ _ ih ih' => exact (ih hf a).trans (ih' hf a)
  | swap p l b c r => exact hf.swap_chooseTied w x a p l b c r
  | flat p l b r => exact hf.flat_chooseTied w x a p l b r
  | @inside p l r T U he ih =>
    let S : Spine X := .fork p l .hole r
    have h₁ := ih (hf.plug S) p
    have h₂ (L R : CompactForest X) : f (.fork p (L +++ .cons T R)) = f (.fork p (L +++ .cons U R)) :=
      hf (Rearranged.inside p L R he)
    have hc : f (.fork p (.cons (twig x) (l +++ .cons T r))) =
        f (.fork p (.cons (twig x) (l +++ .cons U r))) := h₂ (.cons (twig x) l) r
    have hi := funext fun z => hf ((Rearranged.inside p l r he).branch z x)
    change CompactTree.chooseTied w x a (.fork p (l +++ .cons T r)) f =
      CompactTree.chooseTied w x a (.fork p (l +++ .cons U r)) f
    rw [CompactTree.chooseTied,CompactTree.chooseTied,chooseTied_frame,chooseTied_frame,
      show T.chooseTied w x p (fun V => f (.fork p (l +++ .cons V r))) = _ from h₁,
      funext (fun L => h₂ L r),funext (fun R => h₂ l R),hc,hi]
    simp only [Spine.length_append,CompactForest.length]
    rfl

theorem Stable.runTied {f : CompactTree X → ℝ} (hf : Stable f)
    (w : CompactWeights) (a : ClockLevel) (xs : List X) :
    Stable (fun t => t.runTied w a xs f) := by
  induction xs with
  | nil => exact hf
  | cons x xs ih => exact ih.chooseTied w x a

end Rearranged

mutual
  theorem CompactTree.chooseTied_eq_choose (w : CompactWeights) (x : X) (a : ClockLevel)
      (T : CompactTree X) (ho : T.orderedForks) (ha : Sites.Before a T) (f : CompactTree X → ℝ) :
      T.chooseTied w x a f = T.choose w x a f := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [chooseTied,choose,CompactWeights.tiedLeft,ne_of_lt (ha q cs rfl),ite_false]
      rw [CompactForest.chooseTied_eq_choose w x q cs ho]
  termination_by structural T

  theorem CompactForest.chooseTied_eq_choose (w : CompactWeights) (x : X) (a : ClockLevel)
      (cs : CompactForest X) (ho : CompactTree.orderedForest a cs) (f : CompactForest X → ℝ) :
      chooseTiedChildren w x a cs f = chooseChildren w x a cs f := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [chooseTiedChildren,chooseChildren]
      rw [CompactTree.chooseTied_eq_choose w x a T ho.2.1 ho.1,
        CompactForest.chooseTied_eq_choose w x a ts ho.2.2]
  termination_by structural cs
end

theorem CompactTree.runTied_eq_run (w : CompactWeights) (a : ClockLevel) (xs : List X)
    (T : CompactTree X) (ho : T.orderedForks) (ha : Sites.Before a T) (f : CompactTree X → ℝ) :
    T.runTied w a xs f = T.run w a xs f := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    rw [runTied,run,CompactTree.chooseTied_eq_choose w x a T ho ha]
    exact Sites.choice_keep (keep := fun _ => False) w (by simp) a T ho _ _
      (fun U hU hMap _ => ih U hU (hMap ha))

end
end SKSharp.Heat
