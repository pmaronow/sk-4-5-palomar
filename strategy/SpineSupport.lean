module
public import Spine
public import KCompactChoiceSupport

@[expose] public section

open MeasureTheory Set Filter Multiset
open scoped Classical
namespace SKSharp.Heat
noncomputable section

namespace Spine

variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {S : Spine X}

def ordered (a : ClockLevel) : Spine X → Prop
  | .hole => True
  | .fork q _ s _ => a ≤ q ∧ ordered q s

def labels : Spine X → Multiset X
  | .hole => 0
  | .fork _ l s r => CompactTree.forestLabels l + s.labels + CompactTree.forestLabels r

lemma append_labels (l r : CompactForest X) :
    CompactTree.forestLabels (l.append r) =
      CompactTree.forestLabels l + CompactTree.forestLabels r := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactTree.forestLabels,CompactForest.append]
  | cons t ts _ ih => simp [CompactTree.forestLabels,CompactForest.append,ih,add_assoc]

theorem plug_labels (s : Spine X) (t : CompactTree X) :
    (s.plug t).labels = s.labels + t.labels := by
  induction s with
  | hole => simp [plug,labels]
  | fork q l s r ih =>
    simp only [plug,CompactTree.labels,append_labels,CompactTree.forestLabels,ih,labels]
    ac_rfl

theorem le_cut (h : S.ordered a) : a ≤ S.cut a := by
  induction S generalizing a with
  | hole => exact le_rfl
  | fork q l s r ih => exact h.1.trans (ih h.2)

theorem ordered_mono (h : S.ordered a) (h' : p ≤ a) : S.ordered p := by
  cases S with
  | hole => trivial
  | fork q l s r => exact ⟨h'.trans h.1,h.2⟩

structure Added (x : X) (a : ClockLevel) (s u : Spine X) : Prop where
  ordered : u.ordered a
  cut : u.cut a = s.cut a
  labels : u.labels = x ::ₘ s.labels

end Spine

end
end SKSharp.Heat
