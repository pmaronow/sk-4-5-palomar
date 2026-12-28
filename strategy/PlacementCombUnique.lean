module
public import PlacementCombFrame

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

open SKSharp.Scalar Deletion

variable {S : Spine X} {y : X} {B : Observations X} {L R : CompactForest X}

theorem comb_time_inj (h : combTree x y p B = combTree x y q B) : p=q := by
  induction B with
  | nil => exact (CompactTree.fork.inj h).1
  | cons z B ih =>
    obtain ⟨r,c,d⟩ := z
    simp only [comb_cons,CompactTree.fork.injEq,CompactForest.cons.injEq,true_and,and_true] at h
    exact ih h

theorem plug_ne_twig (S : Spine X) (x : X) (p : ClockLevel) (cs : CompactForest X) :
    S.plug (.fork p cs)≠twig x := by cases S <;> simp [Spine.plug,twig]

theorem comb_tail {c d : X} {T : CompactForest X}
    (he : L.append (.cons (S.plug (.fork p cs)) R)=.cons (twig c) (.cons (twig d) T)) :
    ∃ U : CompactForest X, T=U.append (.cons (S.plug (.fork p cs)) R) ∧
      L=.cons (twig c) (.cons (twig d) U) := by
  cases L with
  | nil => exact (plug_ne_twig _ _ _ _ (CompactForest.cons.inj he).1).elim
  | cons t L =>
    obtain ⟨rfl,h⟩ := CompactForest.cons.inj he
    cases L with
    | nil => exact (plug_ne_twig _ _ _ _ (CompactForest.cons.inj h).1).elim
    | cons u U =>
      obtain ⟨rfl,hU⟩ := CompactForest.cons.inj h
      exact ⟨U,hU.symm,rfl⟩

theorem append_ne_nil (L R : CompactForest X) (T : CompactTree X) :
    L.append (.cons T R)≠.nil := by cases L <;> simp [CompactForest.append]

theorem comb_unique (hp : p∉B.map Prod.fst) (he : S.plug (.fork p cs) = combTree x y p B) :
    S=comb B ∧ .fork p cs = scalarPairTree x y p := by
  induction B generalizing S with
  | nil =>
    cases S with
    | hole => exact ⟨rfl,he⟩
    | fork q L S R =>
      obtain ⟨_,h⟩ := CompactTree.fork.inj he
      obtain ⟨U,hu,_⟩ := comb_tail h
      exact (append_ne_nil _ _ _ hu.symm).elim
  | cons z B ih =>
    obtain ⟨q,c,d⟩ := z
    simp only [List.map_cons,List.mem_cons,not_or] at hp
    cases S with
    | hole => exact (hp.1 (CompactTree.fork.inj he).1).elim
    | fork t L S R =>
      obtain ⟨rfl,h⟩ := CompactTree.fork.inj he
      obtain ⟨U,hu,rfl⟩ := comb_tail h
      cases U with
      | nil =>
        obtain ⟨hS,rfl⟩ := CompactForest.cons.inj hu
        obtain ⟨rfl,hq⟩ := ih hp.2 hS.symm
        exact ⟨rfl,hq⟩
      | cons W U =>
        exact (append_ne_nil _ _ _ (CompactForest.cons.inj hu).2.symm).elim

end
end SKSharp.Heat.Placement
