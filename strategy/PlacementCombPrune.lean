module
public import PlacementCombUnique
public import PlacementRoutePrune
public import ShortMixedCombRight
public import KSpineOutsideTrim
public import ShortMixedPrefixRetime
public import KSitesFreezeGeometry

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

open SKSharp.Scalar Deletion SKSharp.Thermal

variable {S : Spine X} {y : X} {B : Observations X} {L R : CompactForest X}

variable {keep : X → Prop} {k : ℕ} {U : Fin k → CompactTree X}

theorem Frame.keep_current (hf : Frame T p (combTree x y p B) x y S U) (hp : p∉B.map Prod.fst)
    (h : T.trimKeep keep = some (combTree x y p B)) :
    ∃ cs, (CompactTree.fork p (indexedForest U)).trimKeep keep=some (.fork p cs) := by
  obtain ⟨q,hq⟩ := exists_ne p
  have hq' : ∀ z∉({p}:Set ClockLevel), Function.update id p q z=z :=
    fun z hz => Function.update_of_ne (show z≠p from hz) _ _
  have he := (T.retime_trim (Function.update id p q) keep).trans (by
    rw [h,Option.map_some,Sites.comb_update_slot _ _ _ _ _ hp]
    : (T.trimKeep keep).map (CompactTree.retimeClocks (Function.update id p q)) =
        some (combTree x y q B))
  have hp' : p ∈ (combTree x y p B).forkNodes := (comb_forks p).mpr (Or.inr rfl)
  have hF := CompactForest.retime_eq_of_fixed (Function.update id p q) (indexedForest U)
    (fun z hz => Function.update_of_ne (show z≠p from fun e => hf.late _ hp' (e ▸ hz)) _ _)
  rw [hf.plug,S.retime_plug_of_avoidsWindow {p} _ hq' hf.free,
    CompactTree.retimeClocks,Function.update_self,hF] at he
  rw [hf.plug] at h
  have hn : (CompactTree.fork q (indexedForest U)).trimKeep keep ≠
      (CompactTree.fork p (indexedForest U)).trimKeep keep := by
    intro heq
    exact hq (comb_time_inj (Option.some.inj (he.symm.trans
      ((S.trim_plug_congr keep _ _ heq).trans h))))
  rw [trim_fork,trim_fork] at hn
  rw [trim_fork]
  generalize (indexedForest U).trimKeep keep = F at hn ⊢
  cases F with
  | nil => exact (hn rfl).elim
  | cons t ts =>
    cases ts with
    | nil => exact (hn rfl).elim
    | cons u us => exact ⟨_,rfl⟩

theorem Frame.prune_comb {l : List (X × ClockLevel)} {r : Route X}
    (hf : Frame r.tree p (combTree x y p B) x y S U) (hp : p∉B.map Prod.fst)
    (hr : r∈routes a l (combTree x y p B))
    (hold : ∀ z∈(combTree x y p B).labels, keep z) (hnew : ∀ z∈l, ¬keep z.1) :
    S.trimSide keep = comb B ∧ (CompactTree.fork p (indexedForest U)).trimKeep keep =
      some (scalarPairTree x y p) := by
  have ht := (route_prune hnew hr).trans
    ((combTree x y p B).trimKeep_all_reduced keep (comb_reduced x y B p) hold)
  obtain ⟨cs,hcs⟩ := hf.keep_current hp ht
  rw [hf.plug,S.trim_side_plug keep _ _ hcs] at ht
  obtain ⟨hS,he⟩ := comb_unique hp (Option.some.inj ht)
  exact ⟨hS,hcs.trans (congrArg some he)⟩

end
end SKSharp.Heat.Placement
