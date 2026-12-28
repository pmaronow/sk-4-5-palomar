module
public import SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.TaggedEarlierV3
import SKUpper.Marked.ClusterExitGeometry
import SKUpper.Marked.GenealogyCharges

public section
noncomputable section

open Set
open scoped Classical

namespace SKUpper.Route
open Marked TaggedEarlierV3

private def protectedExit (i : Fin 4) : List FieldStep × FieldStep :=
  (![ [.advance, .left, .advance, .left], [.advance, .left, .advance, .right],
      [.advance, .right, .left, .advance], [.advance, .right, .right, .advance] ] i,
    .advance)

private theorem protectedExit_injective : Function.Injective protectedExit := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private theorem protected_depth_zero (path : List FieldStep) :
    fieldNodeDepth protectedTree path = some 0 →
    ∃ i : Fin 4, path = (protectedExit i).1 ++ [(protectedExit i).2] := by
  intro h
  unfold protectedTree at h
  repeat first
  | exact ⟨0, rfl⟩
  | exact ⟨1, rfl⟩
  | exact ⟨2, rfl⟩
  | exact ⟨3, rfl⟩
  | solve | simp [fieldNodeDepth] at h
  | casesm FieldStep
  | casesm List FieldStep

theorem protected_tie_degree {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ v : Fin (A.val.base.vertices + 1),
      A.val.base.contraction.point [.advance] = (v, p) ∧
      A.val.base.skeleton.level v = p ∧ outgoingCount A.val.base.skeleton v = 4 := by
  let H := A.val.base
  obtain ⟨⟨_, hG⟩, ⟨M, _, _, _, hM⟩, _, _⟩ := A.property
  change H.original = _ at hG
  change H.contraction.point [.advance] = (M.vertex, H.skeleton.level M.vertex) at hM
  have hd : fieldNodeDepth H.original.tree [.advance] = some 2 := by rw [hG]; rfl
  have hp : H.skeleton.level M.vertex = p := by
    have h := (H.contraction.location _ 2 hd).2
    rw [hM, hG] at h
    exact h
  refine ⟨M.vertex, hM.trans (Prod.ext rfl hp), hp, ?_⟩
  let C := H.contraction
  let T := H.skeleton
  let v := M.vertex
  have hExit (i : Fin 4) : NativeFieldExit C v (protectedExit i) := by
    have hsrc : fieldNodeDepth H.original.tree (protectedExit i).1 = some 1 := by
      rw [hG]
      fin_cases i <;> rfl
    have hdst : fieldNodeDepth H.original.tree ((protectedExit i).1 ++ [(protectedExit i).2]) =
        some 0 := by
      rw [hG]
      fin_cases i <;> rfl
    have hprefix : ∃ path, [.advance] ++ path = (protectedExit i).1 := by
      fin_cases i <;> exact ⟨_, rfl⟩
    obtain ⟨path, hpath⟩ := hprefix
    have hsrc' := Marked.prefix_sameLevel_samePoint C [.advance] path hd (hpath.symm ▸ hsrc)
      (show H.original.level 2 = H.original.level 1 by rw [hG]; rfl)
    rw [hpath] at hsrc'
    refine ⟨⟨0, hdst⟩, hsrc'.trans hM, fun he => ?_⟩
    have h := (C.location _ 0 hdst).2
    rw [he, hsrc', hM, hp, hG] at h
    exact hp1.ne h
  have hExit_all (e : List FieldStep × FieldStep) (he : NativeFieldExit C v e) :
      ∃ i : Fin 4, protectedExit i = e := by
    obtain ⟨⟨j, hj⟩, hv, hne⟩ := he
    obtain ⟨d, hd', _⟩ := Marked.fieldNodeDepth_prefix H.original.tree e.1 [e.2] hj
    have he' := C.edge e.1 e.2 d j hd' hj
    have hlt : (C.point e.1).2 < (C.point (e.1 ++ [e.2])).2 := by
      split_ifs at he' with same
      · exact (hne he').elim
      · exact he'.1
    rw [hv, hp, (C.location _ j hj).2, hG] at hlt
    have hj0 : j = 0 := by
      rcases j with _ | _ | _ | j
      · rfl
      · exact (lt_irrefl p hlt).elim
      · exact (lt_irrefl p hlt).elim
      · exact ((not_lt_of_ge hp0.le) hlt).elim
    subst j
    have hterm : fieldNodeDepth protectedTree (e.1 ++ [e.2]) = some 0 := by
      rw [hG] at hj
      exact hj
    obtain ⟨i, hi⟩ := protected_depth_zero _ hterm
    have hh := List.append_inj' hi rfl
    exact ⟨i, Prod.ext hh.1.symm (List.cons.inj hh.2.symm).1⟩
  have hLabels : (Finset.univ.filter fun i => T.terminal i = v) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have ht := T.ends i
    rw [(Finset.mem_filter.mp hi).2] at ht
    exact hp1.ne (hp.symm.trans ht)
  have hcount : (Finset.univ : Finset (Fin 4)).card =
      (Finset.univ.filter fun i => i ≠ 0 ∧ T.parent i = v).card := by
    apply Finset.card_bij (fun i _ => nativeFieldExitTarget C (protectedExit i))
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, nativeFieldExit_reducedChild C (hExit i)⟩
    · intro i _ j _ hij
      exact protectedExit_injective (nativeFieldExit_target_injective C (hExit i) (hExit j) hij)
    · intro j hj
      obtain ⟨e, he, he'⟩ := reducedChild_has_nativeFieldExit C
        (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
      obtain ⟨i, hi⟩ := hExit_all e he
      exact ⟨i, Finset.mem_univ _, (congrArg (nativeFieldExitTarget C) hi).trans he'⟩
  change outgoingCount T v = 4
  rw [outgoingCount, hLabels, Finset.card_empty, add_zero, ← hcount]
  simp

private theorem vertexMeet_eq_level_iff {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    addressMeet T (a, T.level a) (b, T.level b) = T.level a ↔ onAncestry T a b := by
  by_cases e : a = b
  · subst b
    simp only [addressMeet, ite_true, min_self, true_iff]
    exact ⟨0, Nat.zero_le _, rfl⟩
  by_cases hab : onAncestry T a b
  · simp [addressMeet, e, hab]
  by_cases hba : onAncestry T b a
  · simp [addressMeet, e, hab, hba, (ancestryLevel_lt hba (Ne.symm e)).ne]
  have root (i : Fin (v+1)) : onAncestry T 0 i :=
    ⟨v, le_rfl, MarkedSkeleton.ascend_eq_root T i v (Nat.le_of_lt_succ i.isLt)⟩
  have ha0 : a ≠ 0 := fun h => hab (h.symm ▸ root b)
  let levels : Set ℝ := {r | ∃ i, onAncestry T i a ∧ onAncestry T i b ∧ r = (T.level i : ℝ)}
  have hzero : (T.level 0 : ℝ) ∈ levels := ⟨0, root a, root b, rfl⟩
  have hbound : ∀ r ∈ levels, r ≤ (T.level (T.parent a) : ℝ) := by
    rintro _ ⟨i, hia, hib, rfl⟩
    exact ancestryLevel_le (ancestryParent hia (fun h => hab (h ▸ hib)))
  have hsup : sSup levels < (T.level a : ℝ) :=
    (csSup_le ⟨_, hzero⟩ hbound).trans_lt (T.parentEarlier _ ha0).2
  have hmin : (0 : ℝ) ≤ sSup levels := by
    simpa [T.rootLevel] using le_csSup ⟨_, hbound⟩ hzero
  refine iff_of_false ?_ hab
  simp only [addressMeet, e, hab, hba, ite_false]
  change projIcc 0 1 _ (sSup levels) ≠ T.level a
  rw [projIcc_of_mem _ ⟨hmin, hsup.le.trans (T.level a).property.2⟩]
  exact fun h => hsup.ne (congrArg Subtype.val h)

private theorem kept_level {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (K : KeepsHistory H J) (i : Fin (H.vertices+1)) :
    J.skeleton.level (K.vertex i) = H.skeleton.level i := by
  simpa only [K.keep_vertex] using K.same_time (i, H.skeleton.level i) (Or.inl rfl)

private theorem kept_ancestry_iff {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (K : KeepsHistory H J) (i j : Fin (H.vertices+1)) :
    onAncestry J.skeleton (K.vertex i) (K.vertex j) ↔ onAncestry H.skeleton i j := by
  rw [← vertexMeet_eq_level_iff, ← vertexMeet_eq_level_iff,
    ← K.keep_vertex i, ← K.keep_vertex j, K.ancestry _ _ (Or.inl rfl) (Or.inl rfl), kept_level]

private theorem parent_is_ancestor {k v : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    onAncestry T (T.parent i) i := by
  by_cases h : i = 0
  · subst i
    exact ⟨0, Nat.zero_le _, T.rootParent.symm⟩
  · exact ⟨1, by have hi := i.isLt; have hn : i.val ≠ 0 := fun a => h (Fin.ext a); omega, rfl⟩

private theorem kept_parent_if_new_vertices_terminal {k l : ℕ}
    {H : HistoryTree k} {J : HistoryTree l} (K : KeepsHistory H J)
    (hNew : ∀ j, (∃ i, K.vertex i = j) ∨ J.skeleton.level j = 1)
    (i : Fin (H.vertices+1)) (hi : i ≠ 0) :
    J.skeleton.parent (K.vertex i) = K.vertex (H.skeleton.parent i) := by
  let T := H.skeleton
  let U := J.skeleton
  have hpos : 0 < T.level i := (T.level (T.parent i)).property.1.trans_lt (T.parentEarlier i hi).2
  have hi' : K.vertex i ≠ 0 := by
    intro h
    have hl := kept_level K i
    rw [h, J.skeleton.rootLevel] at hl
    exact hpos.ne hl
  have hlt := (U.parentEarlier _ hi').2
  have hj : ∃ j, K.vertex j = U.parent (K.vertex i) := by
    rcases hNew (U.parent (K.vertex i)) with hj | hj
    · exact hj
    · change U.level (U.parent (K.vertex i)) = 1 at hj
      rw [hj] at hlt
      exact ((not_lt_of_ge (U.level (K.vertex i)).property.2) hlt).elim
  obtain ⟨j, hj⟩ := hj
  have hji : onAncestry T j i := (kept_ancestry_iff K j i).1
    (hj.symm ▸ parent_is_ancestor U (K.vertex i))
  have hjne : j ≠ i := fun e => hlt.ne (congrArg U.level (e ▸ hj).symm)
  have hlo := ancestryLevel_le (ancestryParent hji hjne)
  have hold := (kept_ancestry_iff K (T.parent i) i).2 (parent_is_ancestor T i)
  have hparne : K.vertex (T.parent i) ≠ K.vertex i := by
    intro h
    exact (T.parentEarlier i hi).2.ne ((kept_level K _).symm.trans
      ((congrArg U.level h).trans (kept_level K _)))
  have hhi := ancestryLevel_le (ancestryParent hold hparne)
  apply ancestor_eq_of_level_eq (parent_is_ancestor U (K.vertex i)) hold
  apply le_antisymm _ hhi
  rw [← hj, kept_level, kept_level]
  exact hlo

private theorem outgoingCount_at_interior {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (hi : T.level i < 1) : outgoingCount T i =
      (Finset.univ.filter fun j => j ≠ 0 ∧ T.parent j = i).card := by
  have he : (Finset.univ.filter fun a => T.terminal a = i) = ∅ := by
    ext a
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false] using
      fun (e : T.terminal a = i) => hi.ne (e ▸ T.ends a)
  rw [outgoingCount, he, Finset.card_empty, add_zero]

private theorem degree_add_terminal_children {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (K : KeepsHistory H J) (i : Fin (H.vertices+1)) (hi : H.skeleton.level i < 1)
    (new : Finset (Fin (J.vertices+1)))
    (hnew : ∀ j ∈ new, j ≠ 0 ∧ J.skeleton.parent j = K.vertex i ∧
      J.skeleton.level j = 1 ∧ (∀ a, K.vertex a ≠ j))
    (hall : ∀ j, (∃ a, K.vertex a = j) ∨ j ∈ new) :
    outgoingCount J.skeleton (K.vertex i) = outgoingCount H.skeleton i + new.card := by
  let T := H.skeleton
  let U := J.skeleton
  let old := Finset.univ.filter fun a => a ≠ 0 ∧ T.parent a = i
  have hinj : Function.Injective K.vertex := fun a b h => H.vertexKeyInjective
    ((K.vertex_key a).symm.trans ((congrArg J.vertexKey h).trans (K.vertex_key b)))
  have hzero : K.vertex 0 = 0 := by
    by_contra hne
    have h := (U.parentEarlier _ hne).2
    change U.level (U.parent (K.vertex 0)) < U.level (K.vertex 0) at h
    rw [kept_level, T.rootLevel] at h
    exact not_lt_of_ge (U.level _).property.1 h
  have hpar (a : Fin (H.vertices+1)) (ha : a ≠ 0) :
      U.parent (K.vertex a) = K.vertex (T.parent a) :=
    kept_parent_if_new_vertices_terminal K
      (fun j => (hall j).imp_right (fun hj => (hnew j hj).2.2.1)) a ha
  have hd : Disjoint (old.image K.vertex) new := by
    rw [Finset.disjoint_left]
    intro j hjo hjn
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hjo
    exact (hnew j hjn).2.2.2 a ha
  have hchildren : (Finset.univ.filter fun j => j ≠ 0 ∧ U.parent j = K.vertex i) =
      old.image K.vertex ∪ new := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hj, hp⟩
      rcases hall j with ⟨a, rfl⟩ | hn
      · have ha : a ≠ 0 := fun h => hj ((congrArg K.vertex h).trans hzero)
        exact Or.inl ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha,
          hinj ((hpar a ha).symm.trans hp)⟩, rfl⟩
      · exact Or.inr hn
    · rintro (⟨a, ha, rfl⟩ | hn)
      · obtain ⟨han, hap⟩ := (Finset.mem_filter.mp ha).2
        exact ⟨fun h => han (hinj (h.trans hzero.symm)), (hpar a han).trans (congrArg K.vertex hap)⟩
      · exact ⟨(hnew j hn).1, (hnew j hn).2.1⟩
  rw [outgoingCount_at_interior _ _ ((kept_level K i).trans_lt hi),
    outgoingCount_at_interior _ _ hi, hchildren, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ hinj]

private theorem twoStructuralFresh_degree {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (i : Fin (H.vertices+1)) (hi : H.skeleton.level i < 1)
    (hFirst : FreshExit B (B.keep.vertex i) B.first)
    (hSecond : FreshExit B (B.keep.vertex i) B.second)
    (hDistinct : DistinctExitFields B (B.keep.vertex i) (B.keep.vertex i))
    (points : List (TreeAddress H.vertices))
    (hPoints : ∀ b ∈ points, b = (i, H.skeleton.level i))
    (hOnly : OnlyAppendVertices B points [B.after.skeleton.terminal B.first,
      B.after.skeleton.terminal B.second]) :
    outgoingCount B.after.skeleton (B.keep.vertex i) = outgoingCount H.skeleton i + 2 := by
  let T := B.after.skeleton
  let s := T.terminal B.first
  let t := T.terminal B.second
  have hi' := (kept_level B.keep i).trans_lt hi
  have hst : s ≠ t := fun h => hi'.ne (hDistinct h).2
  have hnew (a : Fin B.arity) (hExit : FreshExit B (B.keep.vertex i) a) :
      let j := T.terminal a
      j ≠ 0 ∧ T.parent j = B.keep.vertex i ∧ T.level j = 1 ∧ ∀ u, B.keep.vertex u ≠ j := by
    intro j
    have h := hExit.2
    change (if T.level (B.keep.vertex i) = 1 then _ else _) at h
    rw [ite_eq_right hi'.ne] at h
    refine ⟨h.1, h.2.1, T.ends a, ?_⟩
    intro u he
    apply h.2.2 (u, H.skeleton.level u) (Or.inl rfl)
    rw [Located, B.keep.keep_vertex, he]
  have hall (u : Fin (B.after.vertices+1)) :
      (∃ a, B.keep.vertex a = u) ∨ u ∈ ({s, t} : Finset _) := by
    rcases hOnly u with he | ⟨b, hb, hloc⟩ | he
    · exact Or.inl he
    · rw [hPoints b hb] at hloc
      exact Or.inl ⟨i, congrArg Prod.fst ((B.keep.keep_vertex i).symm.trans hloc)⟩
    · exact Or.inr (by simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false] using he)
  have hd := degree_add_terminal_children B.keep i hi {s, t} (by
    intro u hu
    rcases Finset.mem_insert.mp hu with hu | hu
    · rw [hu]
      exact hnew B.first hFirst
    · rw [Finset.mem_singleton.mp hu]
      exact hnew B.second hSecond) hall
  simpa [hst] using hd

theorem structuralSame_degree {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hA : CanonicalAppendGeometry A)
    (i : Fin (H.vertices+1)) (hi : H.skeleton.level i < 1) :
    let B := A.same (.inl i)
    outgoingCount B.after.skeleton (B.keep.vertex i) = outgoingCount H.skeleton i + 2 := by
  intro B
  obtain ⟨j, hj, hFirst, hSecond, hDistinct, hOnly, _⟩ := hA.2.2.2.1 (.inl i) trivial
  change Located B (i, H.skeleton.level i) j at hj
  have hji : j = B.keep.vertex i := congrArg Prod.fst (hj.symm.trans (B.keep.keep_vertex i))
  subst j
  exact twoStructuralFresh_degree B i hi hFirst hSecond hDistinct [(i, H.skeleton.level i)]
    (fun _ hb => List.mem_singleton.mp hb) hOnly

end SKUpper.Route
