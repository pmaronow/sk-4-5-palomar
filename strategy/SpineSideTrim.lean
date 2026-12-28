module
public import SpineTrim
public import SpineArms
public import SitesSplit
public import KSpineRetainedLocality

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

theorem side_labels (x y : X) (p q : ClockLevel) : (side x y p q).labels = x ::ₘ y ::ₘ 0 := by
  unfold side
  split_ifs <;> simp [Spine.labels,forestLabels,CompactTree.labels,two,twig]

lemma side_omits (x y r : X) (p q : ClockLevel) (hx : r ≠ x) (hy : r ≠ y) :
    (side x y p q).omitsOutside r := by
  unfold side
  split_ifs <;> simp [omitsOutside,forestLabels,CompactTree.labels,two,twig,hx,hy]

lemma frame_side (x y : X) (p q : ClockLevel) (T : CompactTree X) :
    Rearranged ((Sites.frame x y p q).plug T) ((side x y p q).plug T) := by
  unfold Sites.frame Sites.sideForest side
  rcases lt_or_ge q p with h|h
  · rw [ite_eq_right (not_lt.mpr h.le),ite_eq_left h,min_eq_right h.le]
    exact frame_first q _ _
  · rw [ite_eq_right (not_lt.mpr h),min_eq_left h]
    split_ifs <;> exact .refl _

lemma side_forward (x y : X) (p q : ClockLevel) (T : CompactTree X) (ho : T.forward p) :
    ((side x y p q).plug T).forward 0 := by
  unfold side
  split
  next h => exact ⟨bot_le,CompactTree.forward_mono h.le ho,trivial,trivial,trivial⟩
  · split
    next h => exact ⟨bot_le,⟨h.le,trivial,trivial,trivial⟩,ho,trivial⟩
    · exact ⟨bot_le,trivial,trivial,ho,trivial⟩

lemma trim_side (x y : X) (p q : ClockLevel) (T : CompactTree X)
    (P : X → Prop) (hx : ¬P x) (hy : ¬P y) :
    ((side x y p q).plug T).trimKeep P = T.trimKeep P := by
  unfold side
  split_ifs <;> cases e : T.trimKeep P <;>
    simp [plug,two,twig,CompactForest.append,CompactTree.trimKeep,CompactForest.trimKeep,e,hx,hy]

lemma trim_some_of_mem (T : CompactTree X) (P : X → Prop)
    (hx : x ∈ T.labels) (hp : P x) : ∃ U, T.trimKeep P = some U := by
  cases e : T.trimKeep P with
  | some U => exact ⟨U,rfl⟩
  | none =>
    have he := CompactTree.trimKeep_labels P T
    rw [e,Option.elim_none] at he
    have hh : x ∈ T.labels.filter P := Multiset.mem_filter.mpr ⟨hx,hp⟩
    rw [← he] at hh
    simp at hh

end Spine

end
end SKSharp.Heat
