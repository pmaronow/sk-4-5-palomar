module
public import SpineContract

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

def node (p : ClockLevel) (f : CompactTree X → ℝ) (l : CompactForest X) : ℝ :=
  (contract p l).elim 0 f

lemma node_fork (h : 2 ≤ L.length) (p : ClockLevel) (f : CompactTree X → ℝ) :
    node p f L = f (.fork p L) := by
  cases L with
  | nil => simp [CompactForest.length] at h
  | cons t ts =>
    cases ts with
    | nil => simp [CompactForest.length] at h
    | cons => rfl

lemma node_ready (hf : Ready f) (p : ClockLevel) (l r : CompactForest X) :
    Ready (fun t => node p f (l +++ .cons t r)) := by
  by_cases h : 2 ≤ l.length+1+r.length
  · have e (t : CompactTree X) : 2 ≤ (l +++ .cons t r).length := by
      rw [Spine.length_append,CompactForest.length]
      omega
    simp_rw [fun t => node_fork (e t) p f]
    exact hf.inside p l r
  cases l <;> cases r <;> simp only [CompactForest.length] at h
  · exact hf
  all_goals omega

lemma node_swap (hf : Ready f) (p : ClockLevel) (l r : CompactForest X) (t u : CompactTree X) :
    node p f (l +++ .cons t (.cons u r)) = node p f (l +++ .cons u (.cons t r)) := by
  have he (t u : CompactTree X) : 2 ≤ (l +++ .cons t (.cons u r)).length := by
    simp only [Spine.length_append,CompactForest.length]
    omega
  rw [node_fork (he _ _),node_fork (he _ _)]
  exact hf.stable (.swap p l (.cons t .nil) (.cons u .nil) r)

lemma append_right (l r : CompactForest X) (t : CompactTree X) :
    (l +++ .cons t .nil) +++ r = l +++ .cons t r := by rw [CompactForest.append_assoc]; rfl

lemma trim_twig (hk : keep x) : (twig x).trimKeep keep = some (twig x) := by
  simp [twig,CompactTree.trimKeep,hk]

lemma trim_extra (hk : keep x) (l : CompactForest X) :
    (CompactForest.cons (twig x) l).trimKeep keep = .cons (twig x) (l.trimKeep keep) := by
  rw [CompactForest.trimKeep,trim_twig hk]

lemma trim_birth (hk : keep x) (T : CompactTree X) (q : ClockLevel) :
    (branchAt q x T).trimKeep keep = some (match T.trimKeep keep with
      | none => twig x | some t => branchAt q x t) := by
  unfold branchAt
  rw [trim_fork,CompactForest.trimKeep,trim_extra hk]
  cases T.trimKeep keep <;> rfl

end Deletion

end
end SKSharp.Heat
