module
public import KSitesFreezeGeometry
public import SpineOneAux
public import KCompactRunLinear

@[expose] public section

open MeasureTheory Set Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree
local infixr:65 " +++ " => CompactForest.append
variable {X : Type}

theorem orderedForest_append_iff (a : ClockLevel) (L R : CompactForest X) :
    orderedForest a (L +++ R) ↔ orderedForest a L ∧ orderedForest a R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append,orderedForest]
  | cons T ts _ ih => simp only [CompactForest.append,orderedForest,ih,and_assoc]

theorem reducedForest_append_iff (L R : CompactForest X) :
    ReducedForest (L +++ R) ↔ ReducedForest L ∧ ReducedForest R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append,ReducedForest]
  | cons T ts _ ih => simp only [CompactForest.append,ReducedForest,ih,and_assoc]

theorem Spine.strict_plug_replace (S : Spine X) (T U : CompactTree X) (lower : ClockLevel)
    (hT : (S.plug T).orderedForks) (hU : U.orderedForks) (hb : Sites.Before (S.cut lower) U) :
    (S.plug U).orderedForks := by
  induction S generalizing lower with
  | hole => exact hU
  | fork q L S R ih =>
    have h := (orderedForest_append_iff q L (.cons (S.plug T) R)).mp hT
    apply (orderedForest_append_iff q L (.cons (S.plug U) R)).mpr
    refine ⟨h.1,?_,ih q h.2.2.1 hb,h.2.2.2⟩
    cases S with
    | hole => exact hb
    | fork p A P B =>
      rintro _ _ ⟨⟩
      exact h.2.1 _ _ rfl

theorem Spine.before_plug_replace (S : Spine X) (T U : CompactTree X) (lower : ClockLevel)
    (hT : Sites.Before lower (S.plug T)) (hU : Sites.Before (S.cut lower) U) :
    Sites.Before lower (S.plug U) := by
  cases S with
  | hole => exact hU
  | fork p L S R =>
    rintro _ _ ⟨⟩
    exact hT _ _ rfl

theorem Spine.cut_lt_of_strict_plug_fork (S : Spine X) (p q : ClockLevel) (B : CompactForest X)
    (h : (S.plug (.fork q B)).orderedForks)
    (hp : S=.hole → p<q) : S.cut p<q := by
  induction S generalizing p with
  | hole => exact hp rfl
  | fork r L S R ih =>
    have hS := ((orderedForest_append_iff r L (.cons (S.plug (.fork q B)) R)).mp h).2
    cases S with
    | hole => exact hS.1 _ _ rfl
    | fork r' A W C =>
      exact ih r hS.2.1 (by intro h; cases h)

theorem CompactTree.run_congr_chronology (w : CompactWeights) (a : ClockLevel) (xs : List X)
    (T : CompactTree X) (hT : T.orderedForks) (ha : Sites.Before a T) (f g : CompactTree X → ℝ)
    (he : ∀ U, U.orderedForks → Sites.Before a U → f U=g U) :
    T.run w a xs f = T.run w a xs g := by
  induction xs generalizing T with
  | nil => exact he T hT ha
  | cons x xs ih =>
    rw [CompactTree.run,CompactTree.run]
    exact Sites.choice_keep (keep := fun _ => False) w (by simp) a T hT _ _
      (fun U hU hMap _ => ih U hU (hMap ha))

theorem CompactTree.run_congr_chronology_labels (w : CompactWeights) (a : ClockLevel) (xs : List X)
    (T : CompactTree X) (hT : T.orderedForks) (ha : Sites.Before a T) (f g : CompactTree X → ℝ)
    (he : ∀ U, U.orderedForks → Sites.Before a U → U.labels=(↑xs : Multiset X)+T.labels → f U=g U) :
    T.run w a xs f = T.run w a xs g := by
  let F (U : CompactTree X) := if U.labels=(↑xs : Multiset X)+T.labels then f U else g U
  calc
    _ = T.run w a xs F := T.run_labels w a xs _ _ (fun U hU => (ite_eq_left hU).symm)
    _ = _ := T.run_congr_chronology w a xs hT ha F g (fun U hU hb => by
      unfold F
      split_ifs with h
      · exact he U hU hb h
      · rfl)

theorem Deletion.contract_eq_of_length (q : ClockLevel) (cs : CompactForest X) (h : 2≤cs.length) :
    Deletion.contract q cs = some (.fork q cs) := by
  cases cs with
  | nil => simp [CompactForest.length] at h
  | cons T ts =>
    cases ts with
    | nil => simp [CompactForest.length] at h
    | cons U us => rfl

theorem Spine.trim_keep_sides (S : Spine X) (T U V : CompactTree X)
    (hT : (S.plug T).Reduced) (keep : X → Prop) (hKeep : ∀ x∈S.labels,keep x)
    (hU : U.trimKeep keep=some V) :
    (S.plug U).trimKeep keep=some (S.plug V) := by
  induction S with
  | hole => exact hU
  | fork p L S R ih =>
    have hR := (reducedForest_append_iff L (.cons (S.plug T) R)).mp hT.2
    have hL : L.trimKeep keep=L := CompactForest.trimKeep_all_reduced _ L hR.1
      (fun x hx => hKeep x (mem_add.mpr (.inl (mem_add.mpr (.inl hx)))))
    have hRR : R.trimKeep keep=R := CompactForest.trimKeep_all_reduced _ R hR.2.2
      (fun x hx => hKeep x (mem_add.mpr (.inr hx)))
    have hKeeps (x : X) (hx : x∈S.labels) : keep x :=
      hKeep x (mem_add.mpr (.inl (mem_add.mpr (.inr hx))))
    rw [Spine.plug,Deletion.trim_fork,Spine.trim_append,hL,CompactForest.trimKeep,
      ih hR.2.1 hKeeps,hRR]
    apply Deletion.contract_eq_of_length
    have h := hT.1
    simp only [Spine.length_append,CompactForest.length] at h ⊢
    exact h

end
end SKSharp.Heat
