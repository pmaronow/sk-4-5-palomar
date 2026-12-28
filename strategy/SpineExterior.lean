module
public import Spine

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

namespace Spine

def onEdge (x : X) (z : ClockLevel) : Spine X → Spine X
  | .hole => lb .hole x z
  | .fork q l S r => .fork q l (onEdge x z S) r

lemma onEdge_plug (x : X) (z : ClockLevel) (S : Spine X) (T : CompactTree X) :
    (S.onEdge x z).plug T = S.plug (branchAt z x T) := by
  induction S with
  | hole => rfl
  | fork q l S r ih => simp only [onEdge,plug,ih]

def exterior (w : CompactWeights) (x : X) (a p : ClockLevel) (S : Spine X)
    (F : Spine X → ℝ) :=
  S.outside w x a F - ∫ z in Ioo (S.cut a) p, F (S.onEdge x z) ∂w.free

theorem choose_at (w : CompactWeights) (x : X) (p : ClockLevel) (L : CompactForest X)
    (f : CompactTree X → ℝ) :
    (CompactTree.fork p L).choose w x p f =
      chooseChildren w x p L (fun P => f (CompactTree.fork p P)) +
      (w.left p - (L.length : ℝ) * w.right p) * f (CompactTree.fork p (.cons (twig x) L)) := by
  rw [choose,Ioo_self,setIntegral_empty,sub_zero]

lemma at_congr (w : CompactWeights) (x : X) (p : ClockLevel) (L : CompactForest X)
    (f g : CompactTree X → ℝ) (h : ∀ P, f (CompactTree.fork p P) = g (CompactTree.fork p P)) :
    (CompactTree.fork p L).choose w x p f = (CompactTree.fork p L).choose w x p g := by
  simp only [choose_at,h]

theorem splitAtFork (w : CompactWeights) (x : X) (a p : ClockLevel)
    (S : Spine X) (L : CompactForest X) (f : CompactTree X → ℝ) :
    (S.plug (CompactTree.fork p L)).choose w x a f =
      (CompactTree.fork p L).choose w x p (fun u => f (S.plug u)) +
        S.exterior w x a p (fun R => f (R.plug (CompactTree.fork p L))) := by
  rw [Spine.split,choose_at,choose]
  simp only [exterior,onEdge_plug]
  ring

end Spine

end
end SKSharp.Heat
