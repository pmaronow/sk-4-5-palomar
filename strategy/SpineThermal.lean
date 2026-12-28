module
public import SpineSupport
public import ShortThermalIncidence
public import HeatGridRetained

@[expose] public section

open MeasureTheory Set Filter Multiset
open scoped Classical
namespace SKSharp.Heat
noncomputable section

namespace Spine

variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {S : Spine X}

open CompactTree Thermal

def two (x y : X) : CompactForest X := .cons (twig x) (.cons (twig y) .nil)

def four (a : Fin 4 → X) : CompactForest X :=
  indexedForest (fun i => twig (a i))

def star (a : Fin 4 → X) (p : ClockLevel) : CompactTree X :=
  .fork p (four a)

def chart (a : Fin 4 → X) (x y : X) (p q : ClockLevel) : CompactTree X :=
  if q < p then .fork q (.cons (star a p) (two x y))
  else if p < q then .fork p (.cons (.fork q (two x y)) (four a))
  else .fork p ((two x y).append (four a))

def side (x y : X) (p q : ClockLevel) : Spine X :=
  if q < p then .fork q .nil .hole (two x y)
  else if p < q then .fork p (.cons (.fork q (two x y)) .nil) .hole .nil
  else .fork p (two x y) .hole .nil

theorem side_cut (x y : X) (p q : ClockLevel) :
    (side x y p q).cut 0 = min p q := by
  rcases lt_trichotomy q p with h|h|h
  · simp [side,h,min_eq_right h.le,cut]
  · subst q; simp [side,cut]
  · simp [side,h.not_gt,h,min_eq_left h.le,cut]

theorem side_ordered (x y : X) (p q : ClockLevel) :
    (side x y p q).ordered 0 := by
  unfold side
  split_ifs <;> exact ⟨bot_le,trivial⟩

theorem chart_labels (a : Fin 4 → X) (x y : X) (p q : ClockLevel) :
    (chart a x y p q).labels = x ::ₘ y ::ₘ (star a p).labels := by
  unfold chart
  split_ifs <;>
    simp [CompactTree.labels,CompactTree.forestLabels,star,two,CompactTree.twig,
      Multiset.add_comm,Multiset.cons_add,append_labels]

theorem chart_ordered (a : Fin 4 → X) (x y : X) (p q : ClockLevel) :
    (chart a x y p q).orderedForks := by
  unfold chart
  split_ifs with h h' <;>
    simp [star,four,indexedForest,two,CompactForest.append,twig,orderedForks,orderedForest] <;> assumption

theorem chart_occupied (a : Fin 4 → X) (x y : X) (p q : ClockLevel) :
    (chart a x y p q).occupied := by
  unfold chart
  split_ifs <;>
    simp [star,four,indexedForest,two,CompactForest.append,twig,
      CompactTree.occupied,CompactForest.occupied,CompactForest.length]

theorem chart_size (a : Fin 4 → X) (x y : X) (p q : ClockLevel) :
    (chart a x y p q).leafCount = 6 := by
  unfold chart
  split_ifs <;> rfl

end Spine

end
end SKSharp.Heat
