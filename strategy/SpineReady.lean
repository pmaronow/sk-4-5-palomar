module
public import SpineLabels
public import KCompactRunIntegrate
public import HeatPruneCompact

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

structure Ready (f : CompactTree X → ℝ) : Prop where
  stable : Rearranged.Stable f
  meas : TreeTestMeasurable (fun _ : Unit => f)
  bound : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t.size ≤ k → ‖f t‖ ≤ C

lemma add_prefix {G : Unit → CompactForest X → ℝ} (h : ForestTestMeasurable G)
    (l : CompactForest X) : ForestTestMeasurable (fun e u => G e (l +++ u)) := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) generalizing G with
  | leaf => trivial
  | fork => trivial
  | nil => exact h
  | cons t ts _ ih => exact ih (h.tailFixed t)

lemma size_append (l r : CompactForest X) : (l +++ r).size = l.size + r.size := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append,CompactForest.size]
  | cons t ts _ ih => simp [CompactForest.append,CompactForest.size,ih,Nat.add_assoc]

lemma Ready.inside (h : Ready f) (p : ClockLevel) (l r : CompactForest X) :
    Ready (fun t => f (.fork p (l +++ .cons t r))) := by
  refine ⟨fun _ _ e => h.stable (.inside p l r e), (add_prefix (h.meas.forkFixed p) l).headFixed r,?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := h.bound (1+l.size+k+r.size)
  refine ⟨C,hC,fun t ht => hb _ ?_⟩
  simp only [CompactTree.size,size_append,CompactForest.size]
  omega

lemma Ready.edge (h : Ready f) (x : X) (T : CompactTree X) (ν : Measure ClockLevel)
    [IsFiniteMeasure ν] : Integrable (fun z => f (branchAt z x T)) ν := by
  obtain ⟨C,_,hb⟩ := h.bound (T.size+2)
  have hm : Measurable (fun z => f (branchAt z x T)) :=
    ((h.meas.birth x).eval T).comp
      (show Measurable (fun z : ClockLevel => ((),z)) from measurable_const.prodMk measurable_id)
  refine (integrable_const C).mono' hm.aestronglyMeasurable (.of_forall fun z => hb _ ?_)
  simp only [branchAt,twig,CompactTree.size,CompactForest.size]
  omega

lemma Ready.run (h : Ready f) (s : ℝ) (hν : ∀ q, ν {q} = 0) (a : ClockLevel) (xs : List X) :
    Ready (fun T => T.run (.ofFree s ν) a xs f) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    let _ : IsFiniteMeasure (CompactWeights.ofFree s ν).free := inferInstanceAs (IsFiniteMeasure ν)
    have hw := CompactWeights.ofFree_bounded s ν
    refine ⟨ih.stable.choose (CompactWeights.ofFree_agree s ν hν) x a,
      ih.meas.choose_each _ (CompactWeights.ofFree_left_measurable _ _)
        (CompactWeights.ofFree_right_measurable _ _) x a,?_⟩
    intro k
    obtain ⟨C,hC,hb⟩ := ih.bound (k+2)
    let B := 1+(‖s‖+ν.real univ)+ν.real univ
    have hB : 0 ≤ B := by unfold B; positivity
    refine ⟨B*(k:ℝ)^2*C,by positivity,fun t ht => ?_⟩
    refine (choose_bound _ hw hC x a t (fun U => U.run (.ofFree s ν) a xs f)
      (fun u hu => hb u (by omega))).trans ?_
    change B*(t.size:ℝ)^2*C ≤ _
    gcongr

end Deletion

end
end SKSharp.Heat
