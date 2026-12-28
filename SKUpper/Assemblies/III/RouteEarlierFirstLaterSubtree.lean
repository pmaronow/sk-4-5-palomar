module
public import SKUpper.Assemblies.III.RouteEarlierFirstOutsideOrientation
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main
import all SKUpper.Assemblies.VI.ReservedCanonicalMarkGeometryV11

public section
noncomputable section

open MeasureTheory Set SKUpper.Marked
open scoped Classical BigOperators

namespace SKUpper.Route.EarlierFirstLaterSubtree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

structure KeptLaterSubtree {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (late : Fin (H.vertices+1)) : Prop where
  vertices : ∀ j, onAncestry B.after.skeleton (B.keep.vertex late) j → ∃ i, B.keep.vertex i = j
  terminals : ∀ j, onAncestry B.after.skeleton (B.keep.vertex late) (B.after.skeleton.terminal j) →
    ∃ i, B.keep.spin i = j
  parent : ∀ i, onAncestry H.skeleton late i → i ≠ late →
    B.after.skeleton.parent (B.keep.vertex i) = B.keep.vertex (H.skeleton.parent i)
  degree : ∀ i, onAncestry H.skeleton late i →
    outgoingCount B.after.skeleton (B.keep.vertex i) = outgoingCount H.skeleton i

private theorem kept_ancestry {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (i j : Fin (H.vertices+1)) :
    onAncestry B.after.skeleton (B.keep.vertex i) (B.keep.vertex j) ↔ onAncestry H.skeleton i j := by
  have h := located_ancestry (Or.inl rfl) (Or.inl rfl) (B.keep.keep_vertex i) (B.keep.keep_vertex j)
  exact ⟨fun h' => (h.1 h').1, fun h' => h.2 ⟨h',ancestry_level_le h'⟩⟩

private theorem parents_of_kept_later {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (late : Fin (H.vertices+1))
    (only : ∀ j, onAncestry B.after.skeleton (B.keep.vertex late) j → ∃ i, B.keep.vertex i = j)
    (i : Fin (H.vertices+1)) (later : onAncestry H.skeleton late i) (ne : i ≠ late) :
    B.after.skeleton.parent (B.keep.vertex i) = B.keep.vertex (H.skeleton.parent i) := by
  let T := H.skeleton
  let U := B.after.skeleton
  let v := B.keep.vertex
  have hv : Function.Injective v := SourceConstruction.keep_vertex_injective B.keep
  have hLate := (kept_ancestry B late i).2 later
  have hne : v late ≠ v i := fun h => ne (hv h).symm
  obtain ⟨j,hj⟩ := only (U.parent (v i)) (ancestry_to_parent hLate hne)
  have hi0 : i ≠ 0 := by
    intro e
    have hlt := ancestry_level_lt later ne.symm
    rw [e,T.rootLevel] at hlt
    exact (not_lt_of_ge (T.level late).property.1) hlt
  have hvi0 : v i ≠ 0 := by
    rw [← keep_root B.keep]
    exact fun e => hi0 (hv e)
  have hpne : T.parent i ≠ i := (T.parentEarlier i hi0).1.ne
  have hpne' : U.parent (v i) ≠ v i := (U.parentEarlier (v i) hvi0).1.ne
  have hjAnc : onAncestry T j i :=
    (kept_ancestry B j i).1 (hj.symm ▸ ancestry_parent U (v i))
  have hjne : j ≠ i := fun e => hpne' (hj.symm.trans (congrArg v e))
  have hjp : onAncestry T j (T.parent i) := ancestry_to_parent hjAnc hjne
  have hOldP := (kept_ancestry B (T.parent i) i).2 (ancestry_parent T i)
  have hpj' := ancestry_to_parent hOldP (fun e => hpne (hv e))
  have hpj : onAncestry T (T.parent i) j := (kept_ancestry B (T.parent i) j).1 (hj ▸ hpj')
  have he : j = T.parent i := by
    by_contra h
    exact (ancestry_level_lt hjp h).not_ge (ancestry_level_le hpj)
  exact hj.symm.trans (congrArg v he)

private theorem child_is_not_late {v k : ℕ} (T : MarkedSkeleton v k)
    {late parent child : Fin (v+1)} (hLate : onAncestry T late parent)
    (hChild : child ≠ 0) (edge : T.parent child = parent) : child ≠ late := by
  rintro rfl
  have h := (T.parentEarlier _ hChild).2
  rw [edge] at h
  exact h.not_ge (ancestry_level_le hLate)

private theorem degrees_of_kept_later {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (late : Fin (H.vertices+1))
    (onlyV : ∀ j, onAncestry B.after.skeleton (B.keep.vertex late) j → ∃ i, B.keep.vertex i = j)
    (onlyL : ∀ j, onAncestry B.after.skeleton (B.keep.vertex late) (B.after.skeleton.terminal j) →
      ∃ i, B.keep.spin i = j)
    (i : Fin (H.vertices+1)) (later : onAncestry H.skeleton late i) :
    outgoingCount B.after.skeleton (B.keep.vertex i) = outgoingCount H.skeleton i := by
  let T := H.skeleton
  let U := B.after.skeleton
  let v : Fin (H.vertices+1) ↪ Fin (B.after.vertices+1) :=
    ⟨B.keep.vertex,SourceConstruction.keep_vertex_injective B.keep⟩
  let e : Fin k ↪ Fin B.arity := ⟨B.keep.spin,B.keep.spin_injective⟩
  have root : v 0 = 0 := keep_root B.keep
  have later' := (kept_ancestry B late i).2 later
  have children :
      (Finset.univ.filter (fun j => j ≠ 0 ∧ U.parent j = v i)) =
        Finset.map v (Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨h0,hp⟩
      have edge : onAncestry U (v i) j := by
        rw [← hp]
        exact ancestry_parent U j
      have hJ : onAncestry U (v late) j := ancestry_trans later' edge
      obtain ⟨a,ha⟩ := onlyV j hJ
      have ha' : v a = j := ha
      have hAnc : onAncestry T late a := (kept_ancestry B late a).1 (ha ▸ hJ)
      have ha0 : a ≠ 0 := fun e => h0 (ha.symm.trans ((congrArg v e).trans root))
      have hAn : a ≠ late := fun e => child_is_not_late U later' h0 hp
        (ha'.symm.trans (congrArg v e))
      have hPa := parents_of_kept_later B late onlyV a hAnc hAn
      have h := v.injective (hPa.symm.trans (by rw [show B.keep.vertex a = j from ha, hp]))
      exact ⟨a,⟨ha0,h⟩,ha'⟩
    · rintro ⟨a,⟨h0,hp⟩,rfl⟩
      have hAnc : onAncestry T late a := ancestry_trans later (hp ▸ ancestry_parent T a)
      have hn := child_is_not_late T later h0 hp
      refine ⟨fun e => h0 (v.injective (e.trans root.symm)),?_⟩
      exact (parents_of_kept_later B late onlyV a hAnc hn).trans (congrArg v hp)
  have draws :
      (Finset.univ.filter (fun j => U.terminal j = v i)) =
        Finset.map e (Finset.univ.filter (fun j => T.terminal j = i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h
      obtain ⟨l,hl⟩ := onlyL j (h ▸ later')
      refine ⟨l,v.injective ?_,hl⟩
      exact (B.keep.terminals l).trans (by rw [hl]; exact h)
    · rintro ⟨a,ha,rfl⟩
      exact (B.keep.terminals a).symm.trans (congrArg v ha)
  unfold outgoingCount
  change (Finset.univ.filter (fun j => j ≠ 0 ∧ U.parent j = v i)).card +
      (Finset.univ.filter (fun j => U.terminal j = v i)).card = _
  rw [children,draws,Finset.card_map,Finset.card_map]

theorem oldFresh_keeps_laterSubtree {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (native : CanonicalAppendGeometry A)
    (late : Fin (H.vertices+1)) (hl : H.skeleton.level late < 1)
    (i : Fin k) (a : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a)
    (outside : ¬ (onAncestry H.skeleton late (choiceAddress D H.skeleton a).1 ∧
      H.skeleton.level late ≤ (choiceAddress D H.skeleton a).2)) :
    KeptLaterSubtree (A.oldFresh i a) late := by
  let B := A.oldFresh i a
  let U := B.after.skeleton
  let L := B.keep.vertex late
  let label := B.after.skeleton.terminal B.second
  let site := choiceAddress D H.skeleton a
  obtain ⟨siteV,hSite,hOld,hExit,hAll,_⟩ := native.2.1 i a ha
  have hSiteLegal : legalAddress H.skeleton site := by
    cases a with
    | inl j => exact Or.inl rfl
    | inr j => exact ha.2
  have hV : ¬ onAncestry U L siteV := fun h =>
    outside ((located_ancestry (Or.inl rfl) hSiteLegal (B.keep.keep_vertex late) hSite).1 h)
  have hL : U.level L < 1 := by
    change B.after.skeleton.level (B.keep.vertex late) < 1
    rw [located_time (Or.inl rfl) (B.keep.keep_vertex late)]
    exact hl
  have hLabel : ¬ onAncestry U L label := by
    intro ht
    obtain ⟨_,exit⟩ := hExit
    change (if U.level siteV = 1 then label = siteV else
      label ≠ 0 ∧ U.parent label = siteV ∧ OutsideOld B label) at exit
    split at exit
    · exact hV (exit ▸ ht)
    · have hn : L ≠ label := fun he => hL.ne (he.symm ▸ U.ends B.second)
      exact hV (exit.2.1 ▸ ancestry_to_parent ht hn)
  have onlyVertices : ∀ j, onAncestry U L j → ∃ n, B.keep.vertex n = j := by
    intro j hj
    rcases hAll j with h | ⟨addr,hAddr,hLocate⟩ | h
    · exact h
    · obtain rfl := List.mem_singleton.1 hAddr
      have eq := located_unique hLocate hSite
      exact (hV (eq ▸ hj)).elim
    · obtain rfl := List.mem_singleton.1 h
      exact (hLabel hj).elim
  have onlyLabels : ∀ j, onAncestry U L (U.terminal j) → ∃ n, B.keep.spin n = j := by
    intro j hj
    rcases B.exhaustive j with h | e | e
    · exact h
    · exact ⟨i,hOld.symm.trans e.symm⟩
    · exfalso
      apply hLabel
      change onAncestry U L (U.terminal B.second)
      rw [← e]
      exact hj
  exact ⟨onlyVertices,onlyLabels,parents_of_kept_later B late onlyVertices,
    degrees_of_kept_later B late onlyVertices onlyLabels⟩

theorem oldPair_keeps_laterSubtree {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (native : CanonicalAppendGeometry A)
    (late : Fin (H.vertices+1)) (i j : Fin k) (hne : i ≠ j) :
    KeptLaterSubtree (A.oldPair i j hne) late := by
  let B := A.oldPair i j hne
  obtain ⟨hL,hR,hCover,_⟩ := native.1 i j hne
  have onlyV : ∀ t, onAncestry B.after.skeleton (B.keep.vertex late) t → ∃ n, B.keep.vertex n = t := by
    intro t _
    simpa using hCover t
  have onlyL : ∀ t, onAncestry B.after.skeleton (B.keep.vertex late) (B.after.skeleton.terminal t) →
      ∃ n, B.keep.spin n = t := fun t _ => oldPair_keepSpin_surjectiveV8 B hL hR t
  exact ⟨onlyV,onlyL,parents_of_kept_later B late onlyV,degrees_of_kept_later B late onlyV onlyL⟩

end SKUpper.Route.EarlierFirstLaterSubtree
