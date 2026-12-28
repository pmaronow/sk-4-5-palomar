module
public import PlacementSpine

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

open SKSharp.Scalar
abbrev Observations (X : Type) := List (ClockLevel × X × X)

variable (x y : X) (b : Observations X)

def comb : Observations X → Spine X
  | [] => .hole
  | (q,c,d)::s => .fork q (.cons (twig c) (.cons (twig d) .nil)) (comb s) .nil

def combTree (x y : X) (p : ClockLevel) (b : Observations X) := (comb b).pairChart x y p

theorem comb_cons (p q : ClockLevel) (c d : X) :
    combTree x y p ((q,c,d)::b) =
      .fork q (.cons (twig c) (.cons (twig d) (.cons (combTree x y p b) .nil))) := rfl

theorem comb_empty (p : ClockLevel) : combTree x y p [] = scalarPairTree x y p := rfl

theorem comb_size (p : ClockLevel) : (combTree x y p b).size = 3*b.length+3 := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q,c,d⟩ := z
    rw [comb_cons]
    simp only [CompactTree.size,CompactForest.size,twig,ih,List.length_cons]
    omega

theorem comb_clocks (p : ClockLevel) : (combTree x y p b).windowForks univ =
    (↑(b.map Prod.fst) : Multiset ClockLevel) + (p ::ₘ 0) := by
  induction b with
  | nil => simp [comb_empty,scalarPairTree,windowForks,CompactForest.windowForks]
  | cons z b ih =>
    obtain ⟨q,c,d⟩ := z
    simp only [comb_cons,windowForks,Set.mem_univ,ite_true,CompactForest.windowForks,windowForks_twig,
      ih,zero_add,add_zero,List.map_cons,←Multiset.cons_coe,cons_add]

theorem comb_reduced (p : ClockLevel) : (combTree x y p b).Reduced := by
  induction b with
  | nil => simp [comb_empty,scalarPairTree,Reduced,ReducedForest,twig,CompactForest.length]
  | cons z b ih =>
    obtain ⟨q,c,d⟩ := z
    simp [comb_cons,Reduced,ReducedForest,twig,ih,CompactForest.length]

theorem comb_labels (p : ClockLevel) :
    (combTree x y p b).labels = (↑(b.flatMap fun z => [z.2.1,z.2.2]) : Multiset X) + (x ::ₘ y ::ₘ 0) := by
  induction b with
  | nil => simp [comb_empty,scalarPairTree,labels,forestLabels,twig]
  | cons z b ih =>
    obtain ⟨q,c,d⟩ := z
    simp only [comb_cons,labels,forestLabels,twig,ih,zero_add,add_zero,List.flatMap_cons,
      List.cons_append,List.nil_append,←Multiset.cons_coe,cons_add]

theorem comb_current (p q : ClockLevel) : Below q x True (combTree x y p b) := by
  induction b with
  | nil => simp [comb_empty,scalarPairTree,Below,BelowForest,forestLabels,twig,labels]
  | cons z b ih =>
    obtain ⟨r,c,d⟩ := z
    simp [comb_cons,Below,BelowForest,forestLabels,twig,labels,ih,comb_labels]

theorem comb_side (p : ClockLevel) (z : X) (hx : z≠x) (hy : z≠y)
    (hp : p∉b.map Prod.fst) : Below p z False (combTree x y p b) := by
  induction b with
  | nil => simp [comb_empty,scalarPairTree,Below,BelowForest,forestLabels,twig,labels,hx,hy]
  | cons r b ih =>
    obtain ⟨q,c,d⟩ := r
    simp only [List.map_cons,List.mem_cons,not_or] at hp
    simp [comb_cons,Below,BelowForest,twig,Ne.symm hp.1,ih hp.2]

theorem comb_order (a p : ClockLevel) :
    StrictAt a (combTree x y p b) ↔ List.Pairwise (· < ·) (a::(b.map Prod.fst ++ [p])) := by
  induction b generalizing a with
  | nil => simp [comb_empty,scalarPairTree,twig,orderedForest,StrictAt,Sites.Before,orderedForks]
  | cons z b ih =>
    obtain ⟨q,c,d⟩ := z
    rw [comb_cons,strict_fork,ordered_cons,ordered_cons,ordered_cons]
    simp only [twig,strict_leaf,true_and,show orderedForest q (.nil : CompactForest X) from trivial,
      and_true,ih,List.map_cons,List.cons_append]
    exact List.pairwise_cons_cons_iff_of_trans.symm

end
end SKSharp.Heat.Placement
