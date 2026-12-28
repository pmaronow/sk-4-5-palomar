module
public import SpinePruneLaw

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

def lift (x : X) (z : ClockLevel) (f : CompactTree X → ℝ) :
    Option (CompactTree X) → ℝ
  | none => f (twig x)
  | some t => f (branchAt z x t)

def result (w : CompactWeights) (x : X) (a : ClockLevel) (f : CompactTree X → ℝ) :
    Option (CompactTree X) → ℝ
  | none => w.right a * f (twig x)
  | some t => t.choose w x a f

lemma compress [IsFiniteMeasure w.free] (hw : Normal w) (ha : a ≤ p)
    (ho : OrderedForest p l) (x : X) (hf : Ready f) :
    chooseChildren w x p l (node p f) +
        (w.left p-(l.length:ℝ)*w.right p)*node p f (.cons (twig x) l) -
        (∫ z in Ioo a p, lift x z f (contract p l) ∂w.free) =
      result w x a f (contract p l) := by
  cases l with
  | nil =>
    simp only [chooseChildren,CompactForest.length,Nat.cast_zero,zero_mul,sub_zero,
      zero_add,contract,lift,node,Option.elim,result,setIntegral_const,smul_eq_mul]
    rw [hw.agree,← sub_mul,hw.edge ha]
  | cons t ts =>
    cases ts with
    | nil =>
      simp only [chooseChildren,CompactForest.length,Nat.cast_one,
        one_mul,add_zero,hw.agree,sub_self,zero_mul,contract,lift,result]
      exact (choose_lower hw x ha ho.1 hf).symm
    | cons u us =>
      change _ = choose w x a (.fork p (.cons t (.cons u us))) f
      rw [choose]
      rfl

lemma Tracks.edge (h : Tracks keep F f) (hx : keep x) (z : ClockLevel) (T : CompactTree X) :
    F (branchAt z x T) = lift x z f (T.trimKeep keep) := by
  rw [h _ _ (trim_birth hx T z)]
  cases T.trimKeep keep <;> rfl

lemma Tracks.vertex (h : Tracks keep F f) (hx : keep x) (p : ClockLevel) (l : CompactForest X) :
    F (.fork p (.cons (twig x) l)) = node p f (.cons (twig x) (l.trimKeep keep)) := by
  obtain ⟨u,hu⟩ := has_branch (L := .cons (twig x) (l.trimKeep keep)) (by simp) p
  have he : (fork p (.cons (twig x) l)).trimKeep keep = some u := by
    rw [trim_fork,trim_extra hx,hu]
  rw [h _ _ he,node,hu]
  rfl

lemma Tracks.fork (h : Tracks keep F f) (p : ClockLevel) :
    Reads keep (fun r => F (.fork p r)) p f .nil := by
  intro ts ht
  obtain ⟨u,hu⟩ := has_branch ht p
  have he : (CompactTree.fork p ts).trimKeep keep = some u := (trim_fork _ _ _).trans hu
  change F (.fork p ts) = node p f (ts.trimKeep keep)
  rw [h _ _ he,node,hu]
  rfl

end Deletion

end
end SKSharp.Heat
