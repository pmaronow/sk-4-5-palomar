module
public import SKUpper.Route.Marked.ThirdNativeExtraWithin
public import SKUpper.Assemblies.III.CrossedReuseRanks
import SKUpper.Assemblies.VI.ReservedCanonicalAttachmentSitesV12

@[expose] public section
noncomputable section
open Set FourPapersCommon
namespace SKUpper.Route.MarkedHeat.ThirdNative

private theorem keep_level {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (i : Fin (H.vertices+1)) : B.after.skeleton.level (B.keep.vertex i) = H.skeleton.level i := by
  have h := B.keep.same_time (i, H.skeleton.level i) (Or.inl rfl)
  rw [B.keep.keep_vertex] at h
  exact h

private theorem located_level {k : ℕ} {H : HistoryTree k} {B : AddressedAppend H}
    {b : TreeAddress H.vertices} (hb : legalAddress H.skeleton b) {i : Fin (B.after.vertices+1)}
    (loc : Located B b i) : B.after.skeleton.level i = b.2 := by
  have ht := B.keep.same_time b hb
  rw [loc] at ht
  exact ht

private theorem covered_level_provenance {D : Trial} {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (L : List (AddressChoice H.vertices)) (R : List ℝ) (extra : List (Fin (B.after.vertices+1)))
    (cover : OnlyAppendVertices B (L.map (choiceAddress D H.skeleton)) extra)
    (legal : ∀ b ∈ L, legalChoice D H.skeleton b)
    (outside : ∀ i ∈ extra, B.after.skeleton.level i = 1 ∨
      ∃ w ∈ R, freeQuantile D w = B.after.skeleton.level i)
    {ranks : List ℝ} (hranks : L.flatMap choiceRanks ++ R = ranks)
    (i : Fin (B.after.vertices+1)) (ht : B.after.skeleton.level i ≠ 1) :
    (∃ j, H.skeleton.level j = B.after.skeleton.level i) ∨
      (∃ w ∈ ranks, freeQuantile D w = B.after.skeleton.level i) := by
  rw [← hranks]
  rcases cover i with ⟨j,rfl⟩ | ⟨a,ha,loc⟩ | he
  · exact Or.inl ⟨j,(keep_level B j).symm⟩
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have e := located_level (reservedLegalChoice_addressV9 D H.skeleton b (legal b hb)) loc
    cases b with
    | inl j => exact Or.inl ⟨j,e.symm⟩
    | inr b =>
      obtain ⟨j,w⟩ := b
      exact Or.inr ⟨w,List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,hb,by simp [choiceRanks]⟩),e.symm⟩
  · obtain ⟨w,hw,he⟩ := (outside i he).resolve_left ht
    exact Or.inr ⟨w,List.mem_append_right _ hw,he⟩

theorem within_level_provenance {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u)
    (i : Fin ((u.apply A).after.vertices+1)) (ht : (u.apply A).after.skeleton.level i ≠ 1) :
    (∃ j, H.skeleton.level j = (u.apply A).after.skeleton.level i) ∨
      (∃ w ∈ u.creationRanks, freeQuantile D w = (u.apply A).after.skeleton.level i) := by
  cases u with
  | oldPair a b hab =>
    exact covered_level_provenance _ [] [] [] (geo.1 a b hab).2.2.1 (by simp) (by simp) rfl i ht
  | oldFresh a b =>
    obtain ⟨_,_,_,_,cover,_⟩ := geo.2.1 a b hu
    apply covered_level_provenance _ [b] [] [_] cover (by simpa) _ (by simp [WithinMove.creationRanks]) i ht
    intro j hj
    rw [List.mem_singleton.mp hj]
    exact Or.inl ((A.oldFresh a b).after.skeleton.ends _)
  | separate b c =>
    obtain ⟨_,_,_,_,_,_,_,cover,_⟩ := geo.2.2.1 b c hu.1 hu.2
    have hLegal : ∀ a ∈ [b,c], legalChoice D H.skeleton a := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact hu.1
      · rw [List.mem_singleton.mp h]
        exact hu.2
    apply covered_level_provenance _ [b,c] [] [_,_] cover hLegal _ (by simp [WithinMove.creationRanks]) i ht
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact Or.inl ((A.separate b c).after.skeleton.ends _)
    · rw [List.mem_singleton.mp h]
      exact Or.inl ((A.separate b c).after.skeleton.ends _)
  | same b =>
    obtain ⟨_,_,_,_,_,cover,_⟩ := geo.2.2.2.1 b hu
    apply covered_level_provenance _ [b] [] [_,_] cover (by simpa) _ (by simp [WithinMove.creationRanks]) i ht
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact Or.inl ((A.same b).after.skeleton.ends _)
    · rw [List.mem_singleton.mp h]
      exact Or.inl ((A.same b).after.skeleton.ends _)
  | branch b w =>
    obtain ⟨_,z,_,_,level,_,_,_,_,_,cover,_⟩ := geo.2.2.2.2.1 b w hu.1 hu.2.1 hu.2.2
    apply covered_level_provenance _ [b] [w] [z,_,_] cover (by simpa using hu.1) _ (by simp [WithinMove.creationRanks]) i ht
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact Or.inr ⟨w,by simp,level.symm⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ((A.branch b w).after.skeleton.ends _)
      · rw [List.mem_singleton.mp h]
        exact Or.inl ((A.branch b w).after.skeleton.ends _)

theorem oldMeet_has_vertex {k : ℕ} {H : HistoryTree k} {z : Level} (h : HasOldMeet H z) :
    ∃ i, H.skeleton.level i = z := by
  obtain ⟨a,b,hab⟩ := h
  exact ⟨H.testedVertex (a,b),(testedVertex_level H (a,b)).trans hab⟩

theorem has_vertex_original_level {k : ℕ} {H : HistoryTree k} {z : Level}
    (h : ∃ i, H.skeleton.level i = z) : ∃ n, H.original.level n = z := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨path,n,depth,loc⟩ := H.contraction.onto i
  have hl := (H.contraction.location path n depth).2
  rw [loc] at hl
  exact ⟨n,hl.symm.trans hi⟩

theorem singleFork_low_no_vertex {H : HistoryTree 2} {p z : Level}
    (shape : IsSingleForkOriginal p H.original) (positive : 0 < z) (lower : z < p) :
    ¬ ∃ i, H.skeleton.level i = z := by
  intro h
  obtain ⟨n,hn⟩ := has_vertex_original_level h
  obtain ⟨_,e⟩ := shape
  rw [e] at hn
  obtain _ | _ | n := n
  · exact (lower.trans_le p.property.2).ne hn.symm
  · exact lower.ne hn.symm
  · exact positive.ne hn

theorem protected_low_no_vertex {H : HistoryTree 4} {p q z : Level}
    (shape : IsProtectedOriginal p q H.original) (positive : 0 < z)
    (lowerP : z < p) (lowerQ : z < q) :
    ¬ ∃ i, H.skeleton.level i = z := by
  intro h
  obtain ⟨n,hn⟩ := has_vertex_original_level h
  obtain ⟨_,e⟩ := shape
  rw [e] at hn
  obtain _ | _ | _ | n := n
  · exact (lowerP.trans_le p.property.2).ne hn.symm
  · exact lowerP.ne hn.symm
  · exact lowerQ.ne hn.symm
  · exact positive.ne hn

theorem oldMeet_two_predecessors {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geoA : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u)
    (B : AddressedSource D (u.apply A).after) (geoB : CanonicalAppendGeometry B)
    (v : WithinMove (u.apply A).after.vertices (u.apply A).arity)
    (hv : legalMove D (u.apply A).after.skeleton v)
    {z : Level} (hz : z < 1) (h : HasOldMeet (v.apply B).after z) :
    (∃ n, H.original.level n = z) ∨
      (∃ w ∈ u.creationRanks, freeQuantile D w = z) ∨
      (∃ w ∈ v.creationRanks, freeQuantile D w = z) := by
  obtain ⟨i,hi⟩ := oldMeet_has_vertex h
  rcases within_level_provenance B geoB v hv i (hi.trans_ne hz.ne) with ⟨j,hj⟩ | ⟨w,hw,he⟩
  · have hjz := hj.trans hi
    rcases within_level_provenance A geoA u hu j (hjz.trans_ne hz.ne) with ⟨l,hl⟩ | ⟨w,hw,he⟩
    · exact Or.inl (has_vertex_original_level ⟨l,hl.trans hjz⟩)
    · exact Or.inr (Or.inl ⟨w,hw,he.trans hjz⟩)
  · exact Or.inr (Or.inr ⟨w,hw,he.trans hi⟩)

theorem independent_nonterminal_level {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) {w : ℝ}
    (hw : w ∈ Ioo 0 (1-D.s)) (i : Fin ((A.independent w).vertices+1))
    (h0 : (A.independent w).skeleton.level i ≠ 0) (h1 : (A.independent w).skeleton.level i ≠ 1) :
    (A.independent w).skeleton.level i = freeQuantile D w := by
  obtain ⟨z,hz,_,covers,_,_⟩ := geo.2.2.2.2.2 w hw
  rcases covers i with rfl | rfl | rfl | rfl
  · exact (h0 (A.independent w).skeleton.rootLevel).elim
  · exact hz
  · exact (h1 ((A.independent w).skeleton.ends 0)).elim
  · exact (h1 ((A.independent w).skeleton.ends 1)).elim

end SKUpper.Route.MarkedHeat.ThirdNative
