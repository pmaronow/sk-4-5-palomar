module
public import SpineActiveFacts
public import SpineSideTrim

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree Deletion
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

namespace Spine
open SKSharp.Thermal SKSharp.Energy CompactShape

variable {d b c m k : X} {t : ClockLevel} {K : CompactForest X}

open Multiset
variable {r u v l : X} {U₀ : Option ClockLevel}

lemma trim_append (P : X → Prop) (L R : CompactForest X) :
    (L.append R).trimKeep P = (L.trimKeep P).append (R.trimKeep P) := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T U _ ih =>
    cases e : T.trimKeep P <;> simp only [CompactForest.trimKeep,CompactForest.append,ih,e]

lemma forest_one (R : CompactForest X) (h : ReducedForest R)
    (hl : forestLabels R = {k}) : R = .cons (twig k) .nil := by
  have hn := reducedForest_length_le_card h
  rw [hl,Multiset.card_singleton] at hn
  cases R with
  | nil => simp [forestLabels] at hl
  | cons T R =>
    cases R with
    | nil =>
      have he := reduced_singleton h.1 k (by simpa [forestLabels] using hl)
      rw [he]
    | cons => simp [CompactForest.length] at hn

theorem trim_aux (R : CompactForest X) (ho : orderedForest t R)
    (hl : forestLabels R = k ::ₘ x ::ₘ y ::ₘ 0)
    (P : X → Prop) (hk : P k) (hx : ¬P x) (hy : ¬P y) :
    R.trimKeep P = .cons (twig k) .nil := by
  have h := trimKeepForest_facts P t R ho
  apply forest_one _ h.reduced
  rw [h.labels,hl]
  simp only [filter_cons,filter_zero,ite_eq_left hk,ite_eq_right hx,ite_eq_right hy,add_zero]

theorem trim_sideFrame (R : CompactForest X) (ho : orderedForest t R)
    (hl : forestLabels R = k ::ₘ x ::ₘ y ::ₘ 0)
    (P : X → Prop) (hk : P k) (hx : ¬P x) (hy : ¬P y) (T : CompactTree X) :
    ((sideFrame t R).plug T).trimKeep P =
      ((sideFrame t (.cons (twig k) .nil)).plug T).trimKeep P := by
  simp only [plug,CompactTree.trimKeep,trim_append,trim_aux R ho hl P hk hx hy,
    CompactForest.trimKeep,trim_twig hk]

lemma frame_labels (R : CompactForest X) (t : ClockLevel) (T : CompactTree X) :
    ((sideFrame t R).plug T).labels = forestLabels R + T.labels := by
  simp [plug_labels,sideFrame,Spine.labels,forestLabels]

lemma frame_order (R : CompactForest X) (ho : orderedForest t R) (T : CompactTree X)
    (ht : T.forward t) : ((sideFrame t R).plug T).forward 0 := by
  refine (clockOrdered_plug (sideFrame t R) 0 T).mpr ⟨⟨bot_le,trivial⟩,⟨?_,trivial,trivial⟩,ht⟩
  exact Sites.forwardForest _ _ (from_strict (T := CompactTree.fork t R) ho).2

end Spine

end
end SKSharp.Heat
