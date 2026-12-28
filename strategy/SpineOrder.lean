module
public import SpineReorder
public import HeatGridEmbed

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

mutual
  def Ordered (a : ClockLevel) : CompactTree X → Prop
    | .leaf _ => True
    | .fork p ts => a ≤ p ∧ OrderedForest p ts
  def OrderedForest (a : ClockLevel) : CompactForest X → Prop
    | .nil => True
    | .cons t ts => Ordered a t ∧ OrderedForest a ts
end

lemma Ordered.mono (h : Ordered a T) (ha : q ≤ a) : Ordered q T := by
  cases T with
  | leaf => trivial
  | fork => exact ⟨ha.trans h.1,h.2⟩

lemma Ordered.birth (h : Ordered p T) (ha : a ≤ p) (x : X) :
    Ordered a (branchAt p x T) := ⟨ha,h,trivial,trivial⟩

lemma from_strict (h : T.orderedForks) : Ordered 0 T := by
  have aux (ts : CompactForest X) (a : ClockLevel)
      (ho : orderedForest a ts) : OrderedForest a ts := by
    induction ts using CompactForest.rec
      (motive_1 := fun t => ∀ a p cs, t = CompactTree.fork p cs →
         a ≤ p → t.orderedForks → Ordered a t) generalizing a with
    | leaf A a b cs he _ _ => cases he
    | fork p ts ih a b cs he hle ho =>
      cases he
      exact ⟨hle,ih p ho⟩
    | nil => trivial
    | cons t ts ih ih' =>
      refine ⟨?_,ih' a ho.2.2⟩
      cases t with
      | leaf => trivial
      | fork p l => exact ih a p l rfl (ho.1 _ _ rfl).le ho.2.1
  cases T with
  | leaf => trivial
  | fork q ts => exact ⟨bot_le,aux ts q h⟩

mutual
  theorem choice_order (w : CompactWeights) (x : X) (a : ClockLevel) (T : CompactTree X)
      (h : Ordered a T) (f g : CompactTree X → ℝ)
      (e : ∀ u, Ordered a u → f u = g u) :
      T.choose w x a f = T.choose w x a g := by
    cases T with
    | leaf A =>
      rw [choose,choose,e _ (by trivial)]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun z hz =>
        e _ ((show Ordered z (.leaf A) from trivial).birth hz.1.le x)
    | fork p l =>
      rw [choose,choose,e (.fork p (.cons (twig x) l)) ⟨h.1,trivial,h.2⟩]
      apply congrArg₂ (· - ·)
      · exact congrArg (· + _) (forest_order w x p l h.2 (fun u => f (.fork p u))
          (fun u => g (.fork p u)) (fun u hu => e (.fork p u) ⟨h.1,hu⟩))
      · exact setIntegral_congr_fun measurableSet_Ioo fun z hz =>
          e _ ((show Ordered z (.fork p l) from ⟨hz.2.le,h.2⟩).birth hz.1.le x)
  termination_by structural T

  theorem forest_order (w : CompactWeights) (x : X) (a : ClockLevel) (L : CompactForest X)
      (h : OrderedForest a L) (f g : CompactForest X → ℝ)
      (e : ∀ u, OrderedForest a u → f u = g u) :
      chooseChildren w x a L f = chooseChildren w x a L g := by
    cases L with
    | nil => rfl
    | cons t ts =>
      rw [chooseChildren,chooseChildren]
      exact congrArg₂ (· + ·)
        (choice_order w x a t h.1 _ _ (fun u hu => e _ ⟨hu,h.2⟩))
        (forest_order w x a ts h.2 _ _ (fun r hr => e _ ⟨h.1,hr⟩))
  termination_by structural L
end

end Deletion

end
end SKSharp.Heat
