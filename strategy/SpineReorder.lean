module
public import SpineSupport

@[expose] public section

open MeasureTheory Set Filter Multiset
open scoped Classical
namespace SKSharp.Heat
noncomputable section

variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {S : Spine X}

open CompactTree
local infixr:65 " +++ " => CompactForest.append
variable {V : CompactTree X} {l r A B P : CompactForest X} {f : CompactTree X → ℝ}

lemma CompactForest.append_nil (l : CompactForest X) : l +++ .nil = l := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons t ts _ ih => simp [CompactForest.append,ih]

lemma CompactForest.append_assoc (l b r : CompactForest X) :
    (l +++ b) +++ r = l +++ b +++ r := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons t ts _ ih => simp [CompactForest.append,ih]

lemma choose_append (w : CompactWeights) (x : X) (q : ClockLevel)
    (l r : CompactForest X) (g : CompactForest X → ℝ) :
    chooseChildren w x q (l +++ r) g =
      chooseChildren w x q l (fun L => g (L +++ r)) +
      chooseChildren w x q r (fun R => g (l +++ R)) := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) generalizing g with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append,chooseChildren]
  | cons t ts _ ih =>
    simp only [CompactForest.append,chooseChildren]
    rw [ih]
    ring

inductive Rearranged : CompactTree X → CompactTree X → Prop
  | refl (t) : Rearranged t t
  | symm {t u} : Rearranged t u → Rearranged u t
  | trans {t u v} : Rearranged t u → Rearranged u v → Rearranged t v
  | inside (p : ClockLevel) (l r : CompactForest X) {t u} : Rearranged t u →
      Rearranged (.fork p (l +++ .cons t r)) (.fork p (l +++ .cons u r))
  | swap (p : ClockLevel) (l a b r : CompactForest X) :
      Rearranged (.fork p (l +++ a +++ b +++ r)) (.fork p (l +++ b +++ a +++ r))
  | flat (p : ClockLevel) (l b r : CompactForest X) :
      Rearranged (.fork p (l +++ .cons (.fork p b) r)) (.fork p (l +++ b +++ r))

namespace Rearranged

theorem labels (h : Rearranged T U) : T.labels = U.labels := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | inside p l r _ ih =>
    simp only [CompactTree.labels,Spine.append_labels,forestLabels,ih]
  | swap => simp only [CompactTree.labels,Spine.append_labels]; ac_rfl
  | flat => simp only [CompactTree.labels,Spine.append_labels,forestLabels]

theorem spine (h : Rearranged T U) (s : Spine X) : Rearranged (s.plug T) (s.plug U) := by
  induction s with
  | hole => exact h
  | fork q l s r ih => exact .inside q l r ih

theorem branch (h : Rearranged T U) (z : ClockLevel) (x : X) :
    Rearranged (branchAt z x T) (branchAt z x U) :=
  .inside z .nil (.cons (twig x) .nil) h

def Stable (f : CompactTree X → ℝ) : Prop :=
  ∀ ⦃t u⦄, Rearranged t u → f t = f u

theorem Stable.plug (h : Stable f) (s : Spine X) :
    Stable (fun t => f (s.plug t)) := fun _ _ e => h (e.spine s)

end Rearranged

end
end SKSharp.Heat
