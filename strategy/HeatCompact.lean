module
public import HeatRate
public import Paper.ParisiCDFGrid

@[expose] public section

open MeasureTheory Set Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

abbrev ClockLevel := Paper.Overlap

mutual

  inductive CompactTree (X : Type) : Type
    | leaf (marks : Multiset X)
    | fork (q : ClockLevel) (children : CompactForest X)

  inductive CompactForest (X : Type) : Type
    | nil
    | cons (child : CompactTree X) (rest : CompactForest X)
end

namespace CompactForest

variable {X : Type}

def length : CompactForest X → ℕ
  | .nil => 0
  | .cons _ cs => 1+cs.length

end CompactForest

structure CompactWeights where
  free : Measure ClockLevel
  left : ClockLevel → ℝ
  right : ClockLevel → ℝ

def CompactWeights.atomless (ν : Measure ClockLevel) (a : ClockLevel → ℝ) : CompactWeights :=
  ⟨ν,a,a⟩

namespace CompactTree

variable {X : Type}

def twig (x : X) : CompactTree X := .leaf (x ::ₘ 0)

def branchAt (z : ClockLevel) (x : X) (t : CompactTree X) : CompactTree X :=
  .fork z (.cons t (.cons (twig x) .nil))

mutual

  def choose (w : CompactWeights) (x : X) (lower : ClockLevel) :
      CompactTree X → (CompactTree X → ℝ) → ℝ
    | .leaf A, f =>
      f (.leaf (x ::ₘ A)) - ∫ q in Ioc lower 1, f (branchAt q x (.leaf A)) ∂w.free
    | .fork q cs, f =>
      chooseChildren w x q cs (fun ds => f (.fork q ds)) +
        (w.left q-(cs.length:ℝ)*w.right q)*f (.fork q (.cons (twig x) cs)) -
          ∫ r in Ioo lower q, f (branchAt r x (.fork q cs)) ∂w.free

  def chooseChildren (w : CompactWeights) (x : X) (lower : ClockLevel) :
      CompactForest X → (CompactForest X → ℝ) → ℝ
    | .nil, _ => 0
    | .cons t ts, f => choose w x lower t (fun u => f (.cons u ts)) +
      chooseChildren w x lower ts (fun us => f (.cons t us))
end

def run (w : CompactWeights) (lower : ClockLevel) :
    List X → CompactTree X → (CompactTree X → ℝ) → ℝ
  | [], t, f => f t
  | x::xs, t, f => choose w x lower t (fun u => run w lower xs u f)

mutual
  def labels : CompactTree X → Multiset X
    | .leaf A => A
    | .fork _ cs => forestLabels cs

  def forestLabels : CompactForest X → Multiset X
    | .nil => 0
    | .cons t ts => labels t + forestLabels ts
end

mutual
  def shareLeaf (x y : X) : CompactTree X → Prop
    | .leaf A => x ∈ A ∧ y ∈ A
    | .fork _ cs => shareLeafForest x y cs

  def shareLeafForest (x y : X) : CompactForest X → Prop
    | .nil => False
    | .cons t ts => shareLeaf x y t ∨ shareLeafForest x y ts
end

mutual
  def sharedLevel (x y : X) : CompactTree X → ClockLevel
    | .leaf _ => 1
    | .fork q cs => sharedLevelForest x y q cs

  def sharedLevelForest (x y : X) (fallback : ClockLevel) : CompactForest X → ClockLevel
    | .nil => fallback
    | .cons t ts => if x ∈ labels t ∧ y ∈ labels t then sharedLevel x y t else sharedLevelForest x y fallback ts
end

theorem forkWeight_atomless (ν : Measure ClockLevel) (a : ClockLevel → ℝ) (q : ClockLevel)
    (cs : CompactForest X) :
    (CompactWeights.atomless ν a).left q-(cs.length:ℝ)*(CompactWeights.atomless ν a).right q =
      -((cs.length:ℝ)-1)*a q := by
  change a q-(cs.length:ℝ)*a q = _
  ring

end CompactTree
end
end SKSharp.Heat
