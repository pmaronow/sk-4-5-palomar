module
public import SpinePruneTest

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

variable {F : CompactTree X → ℝ} {G : CompactForest X → ℝ}

def Tracks (keep : X → Prop) (F f : CompactTree X → ℝ) :=
  ∀ T U, T.trimKeep keep = some U → F T = f U

def Reads (keep : X → Prop) (G : CompactForest X → ℝ) (p : ClockLevel)
    (f : CompactTree X → ℝ) (l : CompactForest X) :=
  ∀ ts, ts.trimKeep keep ≠ .nil → G ts = node p f (l +++ ts.trimKeep keep)

def TreeLaw (w : CompactWeights) (x : X) (keep : X → Prop) (a : ClockLevel) (t : CompactTree X) :=
  ∀ {F f}, Ready f → Tracks keep F f → t.choose w x a F =
    match t.trimKeep keep with
    | none => w.right a * f (twig x)
    | some u => u.choose w x a f

def ForestLaw (w : CompactWeights) (x : X) (keep : X → Prop) (a : ClockLevel) (ts : CompactForest X) :=
  ∀ {G f} (l : CompactForest X), Ready f → Reads keep G a f l →
    chooseChildren w x a ts G =
      chooseChildren w x a (ts.trimKeep keep) (fun r => node a f (l +++ r)) +
      ((ts.length:ℝ)-((ts.trimKeep keep).length:ℝ))*w.right a*
        node a f (l +++ .cons (twig x) (ts.trimKeep keep))

lemma Reads.head (h : Reads keep G a f l) (r : CompactForest X) :
    Tracks keep (fun t => G (.cons t r)) (fun t => node a f (l +++ .cons t (r.trimKeep keep))) := by
  intro T U he
  dsimp only
  rw [h (.cons T r) (by rw [CompactForest.trimKeep,he]; simp),CompactForest.trimKeep,he]

lemma Reads.tail_none (h : Reads keep G a f l) (ht : T.trimKeep keep = none) :
    Reads keep (fun r => G (.cons T r)) a f l := by
  intro ts he
  dsimp only
  rw [h (.cons T ts) (by simpa only [CompactForest.trimKeep,ht] using he),CompactForest.trimKeep,ht]

lemma Reads.tail_some (h : Reads keep G a f l) (ht : T.trimKeep keep = some U) :
    Reads keep (fun r => G (.cons T r)) a f (l +++ .cons U .nil) := by
  intro ts _
  dsimp only
  rw [h (.cons T ts) (by rw [CompactForest.trimKeep,ht];simp),CompactForest.trimKeep,ht,append_right]

lemma nil_law (w : CompactWeights) (x : X) (keep : X → Prop) (a : ClockLevel) :
    ForestLaw w x keep a .nil := by
  intro G f l hf h
  simp [chooseChildren,CompactForest.trimKeep]

lemma cons_law (ht : TreeLaw w x keep a T) (hr : ForestLaw w x keep a r) :
    ForestLaw w x keep a (.cons T r) := by
  intro G f l hf h
  rw [chooseChildren,ht (node_ready hf a l _) (h.head r)]
  cases e : T.trimKeep keep with
  | none =>
    rw [hr l hf (h.tail_none e)]
    simp only [CompactForest.trimKeep,e,CompactForest.length,Nat.cast_add,Nat.cast_one]
    ring
  | some u =>
    rw [hr _ hf (h.tail_some e)]
    simp only [CompactForest.trimKeep,e,CompactForest.length,Nat.cast_add,Nat.cast_one,
      chooseChildren,append_right]
    rw [node_swap hf a l _ u (twig x)]
    ring

end Deletion

end
end SKSharp.Heat
