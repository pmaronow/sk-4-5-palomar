module
public import ShortThermalTensor

@[expose] public section

open MeasureTheory Set Filter Multiset
open scoped Classical
namespace SKSharp.Heat
noncomputable section

inductive Spine (X : Type) : Type
  | hole
  | fork (q : ClockLevel) (left : CompactForest X) (next : Spine X) (right : CompactForest X)

namespace Spine

variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {S : Spine X}

def plug : Spine X → CompactTree X → CompactTree X
  | .hole, t => t
  | .fork q l s r, t => .fork q (l.append (.cons (s.plug t) r))

def cut (a : ClockLevel) : Spine X → ClockLevel
  | .hole => a
  | .fork q _ s _ => cut q s

def lb (s : Spine X) (x : X) (q : ClockLevel) : Spine X :=
  .fork q .nil s (.cons (CompactTree.twig x) .nil)

theorem lb_plug : (S.lb x q).plug T = CompactTree.branchAt q x (S.plug T) := rfl

theorem length_append (l r : CompactForest X) :
    (l.append r).length = l.length+r.length := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.length,CompactForest.append]
  | cons t ts _ ih => simp [CompactForest.length,CompactForest.append,ih,Nat.add_assoc]

theorem choose_frame (w : CompactWeights) (x : X) (q : ClockLevel)
    (l : CompactForest X) (t : CompactTree X) (r : CompactForest X)
    (f : CompactForest X → ℝ) :
    CompactTree.chooseChildren w x q (l.append (.cons t r)) f =
      CompactTree.choose w x q t (fun u => f (l.append (.cons u r))) +
      CompactTree.chooseChildren w x q l (fun L => f (L.append (.cons t r))) +
      CompactTree.chooseChildren w x q r (fun R => f (l.append (.cons t R))) := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) generalizing f with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append,CompactTree.chooseChildren]
  | cons u us _ ih =>
    simp only [CompactForest.append,CompactTree.chooseChildren]
    rw [ih]
    ring

def outside (w : CompactWeights) (x : X) (a : ClockLevel) :
    Spine X → (Spine X → ℝ) → ℝ
  | .hole, _ => 0
  | .fork q l s r, f =>
    outside w x q s (fun u => f (.fork q l u r)) +
    CompactTree.chooseChildren w x q l (fun L => f (.fork q L s r)) +
    CompactTree.chooseChildren w x q r (fun R => f (.fork q l s R)) +
    (w.left q-((l.length+(1+r.length):ℕ):ℝ)*w.right q)*
      f (.fork q (.cons (CompactTree.twig x) l) s r) -
    ∫ z in Ioo a q, f ((Spine.fork q l s r).lb x z) ∂w.free

theorem split (w : CompactWeights) (x : X) (a : ClockLevel)
    (s : Spine X) (t : CompactTree X) (f : CompactTree X → ℝ) :
    CompactTree.choose w x a (s.plug t) f =
      CompactTree.choose w x (s.cut a) t (fun u => f (s.plug u)) +
      s.outside w x a (fun u => f (u.plug t)) := by
  induction s generalizing a f with
  | hole => simp [plug,cut,outside]
  | fork q l s r ih =>
    rw [plug,CompactTree.choose,choose_frame,length_append,ih]
    simp only [outside,cut,lb_plug,plug,CompactForest.length,CompactForest.append]
    ring

end Spine

end
end SKSharp.Heat
