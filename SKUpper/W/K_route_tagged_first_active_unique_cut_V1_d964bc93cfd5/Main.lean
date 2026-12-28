module
public import SKUpper.Route.TaggedMixedChildCutReceiver
public import SKUpper.Route.TaggedMixedChildCuts
public import SKUpper.Assemblies.III.RouteTiedTaggedSame
public import SKUpper.Assemblies.III.TaggedEarlierV3
public import SKUpper.Assemblies.III.TaggedDisconnectedV3
public import SKUpper.Route.TaggedStrictPruningBase
import all SKUpper.Route.TaggedMixedChildCuts

open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators
open SKUpper SKUpper.Route SKUpper.TaggedDisconnectedV3

namespace SKUpper.W.K_route_tagged_first_active_unique_cut_V1_d964bc93cfd5

private theorem newChoiceMark_rank {v v' : ℕ} (name : ℕ) (i : Fin (v'+1)) (b : AddressChoice v) :
    ∀ m ∈ newChoiceMark name i b, m.rank ≠ none := by
  rcases b with b | ⟨_, w⟩
  · intro m hm
    simp [newChoiceMark] at hm
  · intro m hm
    simp [newChoiceMark] at hm
    subst hm
    simp

private def transportMark {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    (m : HistoryMark H.vertices) : HistoryMark U.after.vertices :=
  ⟨m.name, m.rank, U.keep.vertex m.vertex⟩

private theorem keep_level {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (K : KeepsHistory H J) (x : Fin (H.vertices+1)) :
    J.skeleton.level (K.vertex x) = H.skeleton.level x := by
  have h := K.same_time (x, H.skeleton.level x) (Or.inl rfl)
  rw [K.keep_vertex x] at h
  exact h

private theorem firstRow_marks {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (u : WithinMove A.base.vertices k) (hu : legalWithinMove D A.base u) :
    ∃ extra : List (HistoryMark (u.apply A.first).after.vertices),
      (u.apply A.first).after.marks = A.base.marks.map (transportMark (u.apply A.first)) ++ extra ∧
      ∀ m ∈ extra, m.rank ≠ none := by
  have hG := A.firstGeometry
  unfold CanonicalAppendGeometry at hG
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := hG
  cases u with
  | oldPair i j h =>
    obtain ⟨-, -, -, hm⟩ := g1 i j h
    obtain ⟨-, hm2⟩ := hm
    exact ⟨[], hm2, by simp⟩
  | oldFresh i b =>
    obtain ⟨v, -, -, -, -, hm⟩ := g2 i b hu
    obtain ⟨-, hm2⟩ := hm
    exact ⟨_, hm2, newChoiceMark_rank _ _ _⟩
  | separate b c =>
    obtain ⟨v, w, -, -, -, -, -, -, hm⟩ := g3 b c hu.1 hu.2
    obtain ⟨-, hm2⟩ := hm
    refine ⟨_, hm2, ?_⟩
    intro m hm'
    rcases List.mem_append.1 hm' with h | h
    · exact newChoiceMark_rank _ _ _ m h
    · exact newChoiceMark_rank _ _ _ m h
  | same b =>
    obtain ⟨v, -, -, -, -, -, hm⟩ := g4 b hu
    obtain ⟨-, hm2⟩ := hm
    exact ⟨_, hm2, newChoiceMark_rank _ _ _⟩
  | branch b w =>
    obtain ⟨v, z, -, -, -, -, -, -, -, -, -, hm⟩ := g5 b w hu.1 hu.2.1 hu.2.2
    obtain ⟨-, hm2⟩ := hm
    refine ⟨_, hm2, ?_⟩
    intro m hm'
    rcases List.mem_append.1 hm' with h | h
    · exact newChoiceMark_rank _ _ _ m h
    · have h2 := List.mem_singleton.mp h
      subst h2
      simp

private theorem transport_general {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    (extra : List (HistoryMark U.after.vertices))
    (hmarks : U.after.marks = H.marks.map (transportMark U) ++ extra)
    (hext : ∀ m ∈ extra, m.rank ≠ none)
    (q0 : Fin (H.vertices+1)) (hbase : UniqueOriginalCut H q0)
    (hrank : ∀ m ∈ H.marks, m.rank = none) :
    UniqueOriginalCut U.after (U.keep.vertex q0) ∧
      U.after.skeleton.level (U.keep.vertex q0) = H.skeleton.level q0 := by
  have hlev : ∀ x, U.after.skeleton.level (U.keep.vertex x) = H.skeleton.level x :=
    fun x => keep_level U.keep x
  have hfind : ∀ j, U.after.marks.find? (fun M => decide (M.vertex = j)) =
      ((H.marks.map (transportMark U)).find? (fun M => decide (M.vertex = j))).or
        (extra.find? (fun M => decide (M.vertex = j))) := by
    intro j
    rw [hmarks, List.find?_append]
  unfold UniqueOriginalCut at hbase
  obtain ⟨⟨m0, hfind0, -⟩, hbase2⟩ := hbase
  refine ⟨?_, hlev q0⟩
  unfold UniqueOriginalCut
  refine ⟨?_, ?_⟩
  · have hm0mem := List.mem_of_find?_eq_some hfind0
    have h0 := List.find?_some hfind0
    have hm0v : m0.vertex = q0 := of_decide_eq_true h0
    have hsome : ((H.marks.map (transportMark U)).find?
        (fun M => decide (M.vertex = U.keep.vertex q0))).isSome :=
      List.find?_isSome.2 ⟨transportMark U m0, List.mem_map.2 ⟨m0, hm0mem, rfl⟩,
        by simp [transportMark, hm0v]⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
    have hyr : y.rank = none := by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hy)
      exact hrank m hm
    refine ⟨y, ?_, hyr⟩
    rw [hfind, hy, Option.some_or]
  · rintro j hlevj ⟨m, hfindj, hmr⟩
    rw [hfind] at hfindj
    rcases Option.eq_none_or_eq_some
        ((H.marks.map (transportMark U)).find? (fun M => decide (M.vertex = j))) with
      hnone | ⟨y, hy⟩
    · rw [hnone, Option.none_or] at hfindj
      exact absurd hmr (hext m (List.mem_of_find?_eq_some hfindj))
    · obtain ⟨mb, hmb, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hy)
      have h1 := List.find?_some hy
      have hyj : U.keep.vertex mb.vertex = j := of_decide_eq_true h1
      have hi : H.skeleton.level mb.vertex = H.skeleton.level q0 := by
        rw [← hlev mb.vertex, hyj, hlevj, hlev q0]
      have hw : ∃ m', H.marks.find? (fun M => decide (M.vertex = mb.vertex)) = some m' ∧
          m'.rank = none := by
        have hsome : (H.marks.find? (fun M => decide (M.vertex = mb.vertex))).isSome :=
          List.find?_isSome.2 ⟨mb, hmb, decide_eq_true rfl⟩
        obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 hsome
        exact ⟨m', hm', hrank m' (List.mem_of_find?_eq_some hm')⟩
      have heq := hbase2 mb.vertex hi hw
      rw [← hyj, heq]

private theorem cut_of_two {k : ℕ} {H : HistoryTree k} (v w : Fin (H.vertices+1))
    (hall : ∀ m ∈ H.marks, m.vertex = v ∨ m.vertex = w)
    (hcol : H.skeleton.level w = H.skeleton.level v → w = v)
    (hv : ∃ m ∈ H.marks, m.vertex = v)
    (hrank : ∀ m ∈ H.marks, m.rank = none) :
    UniqueOriginalCut H v := by
  obtain ⟨m₀, hm₀, hm₀v⟩ := hv
  unfold UniqueOriginalCut
  refine ⟨?_, ?_⟩
  · have hsome : (H.marks.find? (fun m => decide (m.vertex = v))).isSome :=
      List.find?_isSome.2 ⟨m₀, hm₀, decide_eq_true hm₀v⟩
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 hsome
    exact ⟨m', hm', hrank m' (List.mem_of_find?_eq_some hm')⟩
  · rintro j hlev ⟨m, hfind, hmr⟩
    have hmem := List.mem_of_find?_eq_some hfind
    have hmv : m.vertex = j := by simpa using List.find?_some hfind
    rcases hall m hmem with h | h
    · exact hmv.symm.trans h
    · have hjw : j = w := hmv.symm.trans h
      exact hjw.trans (hcol (by rw [← hjw]; exact hlev))

private theorem named_level {k : ℕ} {H : HistoryTree k} {path : List FieldStep} {j : ℕ}
    {M : HistoryMark H.vertices} (hdep : fieldNodeDepth H.original.tree path = some j)
    (hM : H.contraction.point path = (M.vertex, H.skeleton.level M.vertex)) :
    H.skeleton.level M.vertex = H.original.level j := by
  have h := (H.contraction.location path j hdep).2
  rw [hM] at h
  exact h

private theorem protected_point_eq {p q : Level} {H : HistoryTree 4}
    (hG : IsProtectedOriginal p q H.original) (hpq : p = q) :
    H.contraction.point [FieldStep.advance] =
      H.contraction.point [FieldStep.advance, FieldStep.left, FieldStep.advance] := by
  obtain ⟨_, hG'⟩ := hG
  have d0 : fieldNodeDepth H.original.tree [FieldStep.advance] = some 2 := by
    rw [hG']; rfl
  have d1 : fieldNodeDepth H.original.tree ([FieldStep.advance] ++ [FieldStep.left]) = some 2 := by
    rw [hG']; rfl
  have d3 : fieldNodeDepth H.original.tree [FieldStep.advance, FieldStep.left] = some 2 := by
    rw [hG']; rfl
  have d2 : fieldNodeDepth H.original.tree
      ([FieldStep.advance, FieldStep.left] ++ [FieldStep.advance]) = some 1 := by
    rw [hG']; rfl
  have lv : H.original.level 2 = H.original.level 1 := by
    rw [hG']
    exact hpq.symm
  have e1 := H.contraction.edge [FieldStep.advance] FieldStep.left 2 2 d0 d1
  have e2 := H.contraction.edge [FieldStep.advance, FieldStep.left] FieldStep.advance 2 1 d3 d2
  simp only [↓reduceIte] at e1
  simp only [lv, ↓reduceIte] at e2
  exact e1.symm.trans e2.symm

private theorem single_base {p s : Level} {H : HistoryTree 2}
    (hG : IsSingleForkOriginal p H.original)
    (hN0 : NamedOriginalFork H 0 [FieldStep.advance])
    (hnext : H.nextMark = 1) (hs : s = p) :
    ∃ q0 : Fin (H.vertices+1), UniqueOriginalCut H q0 ∧ H.skeleton.level q0 = s ∧
      ∀ m ∈ H.marks, m.rank = none := by
  obtain ⟨M0, hM0mem, hM0name, hM0rank, hM0pt⟩ := hN0
  have hdom : ∀ m ∈ H.marks, m = M0 := by
    intro m hm
    have hb := H.marksBelow m hm
    rw [hnext] at hb
    exact H.marksNamed m hm M0 hM0mem (by omega)
  have hrank : ∀ m ∈ H.marks, m.rank = none := by
    intro m hm
    rw [hdom m hm]
    exact hM0rank
  obtain ⟨_, hG'⟩ := hG
  have hd0 : fieldNodeDepth H.original.tree [FieldStep.advance] = some 1 := by
    rw [hG']; rfl
  have hl0 : H.skeleton.level M0.vertex = p := by
    rw [named_level hd0 hM0pt, hG']
    rfl
  refine ⟨M0.vertex, cut_of_two M0.vertex M0.vertex
    (fun m hm => Or.inl (by rw [hdom m hm])) (fun _ => rfl) ⟨M0, hM0mem, rfl⟩ hrank,
    by rw [hl0, hs], hrank⟩

private theorem protected_base {p q s : Level} {H : HistoryTree 4}
    (hG : IsProtectedOriginal p q H.original)
    (hN0 : NamedOriginalFork H 0 [FieldStep.advance])
    (hN1 : NamedOriginalFork H 1 [FieldStep.advance, FieldStep.left, FieldStep.advance])
    (hnext : H.nextMark = 2) (hs : s = p ∨ s = q) :
    ∃ q0 : Fin (H.vertices+1), UniqueOriginalCut H q0 ∧ H.skeleton.level q0 = s ∧
      ∀ m ∈ H.marks, m.rank = none := by
  obtain ⟨M0, hM0mem, hM0name, hM0rank, hM0pt⟩ := hN0
  obtain ⟨M1, hM1mem, hM1name, hM1rank, hM1pt⟩ := hN1
  obtain ⟨hA, hG'⟩ := hG
  have hdom : ∀ m ∈ H.marks, m = M0 ∨ m = M1 := by
    intro m hm
    have hb := H.marksBelow m hm
    rw [hnext] at hb
    rcases (show m.name = 0 ∨ m.name = 1 by omega) with h | h
    · exact Or.inl (H.marksNamed m hm M0 hM0mem (h.trans hM0name.symm))
    · exact Or.inr (H.marksNamed m hm M1 hM1mem (h.trans hM1name.symm))
  have hrank : ∀ m ∈ H.marks, m.rank = none := by
    intro m hm
    rcases hdom m hm with h | h
    · rw [h]; exact hM0rank
    · rw [h]; exact hM1rank
  have hall : ∀ m ∈ H.marks, m.vertex = M0.vertex ∨ m.vertex = M1.vertex := by
    intro m hm
    rcases hdom m hm with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  have hd0 : fieldNodeDepth H.original.tree [FieldStep.advance] = some 2 := by
    rw [hG']; rfl
  have hd1 : fieldNodeDepth H.original.tree
      [FieldStep.advance, FieldStep.left, FieldStep.advance] = some 1 := by
    rw [hG']; rfl
  have hl0 : H.skeleton.level M0.vertex = q := by
    rw [named_level hd0 hM0pt, hG']
    rfl
  have hl1 : H.skeleton.level M1.vertex = p := by
    rw [named_level hd1 hM1pt, hG']
    rfl
  have htie : p = q → M0.vertex = M1.vertex := by
    intro hpq
    have h := protected_point_eq ⟨hA, hG'⟩ hpq
    rw [hM0pt, hM1pt] at h
    exact congrArg Prod.fst h
  have hcol0 : H.skeleton.level M1.vertex = H.skeleton.level M0.vertex → M1.vertex = M0.vertex := by
    intro h
    rw [hl0, hl1] at h
    exact (htie h).symm
  have hcol1 : H.skeleton.level M0.vertex = H.skeleton.level M1.vertex → M0.vertex = M1.vertex := by
    intro h
    rw [hl0, hl1] at h
    exact htie h.symm
  rcases hs with h | h
  · have hall' : ∀ m ∈ H.marks, m.vertex = M1.vertex ∨ m.vertex = M0.vertex :=
      fun m hm => (hall m hm).symm
    exact ⟨M1.vertex, cut_of_two M1.vertex M0.vertex hall' hcol1 ⟨M1, hM1mem, rfl⟩ hrank,
      by rw [hl1, h], hrank⟩
  · exact ⟨M0.vertex, cut_of_two M0.vertex M1.vertex hall hcol0 ⟨M0, hM0mem, rfl⟩ hrank,
      by rw [hl0, h], hrank⟩

end SKUpper.W.K_route_tagged_first_active_unique_cut_V1_d964bc93cfd5

open SKUpper.W.K_route_tagged_first_active_unique_cut_V1_d964bc93cfd5

public theorem SKUpper.W.K_route_tagged_first_active_unique_cut_V1_d964bc93cfd5.main : SKUpper.Route.TaggedFirstActiveUniqueCutStatement := by
  intro D K tag htag hD p hp
  refine ⟨fun A => ?_, fun q hq hqp A r s hr hs => ?_⟩
  · intro u hu _ U
    obtain ⟨q0, hq0, hl0, hrank⟩ :=
      single_base (s := p) A.property.1 A.property.2.1 A.property.2.2 rfl
    obtain ⟨extra, hmarks, hext⟩ := firstRow_marks A.val u hu
    obtain ⟨hU, hL⟩ := transport_general (u.apply A.val.first) extra hmarks hext q0 hq0 hrank
    exact ⟨U.keep.vertex q0, hU, hL.trans hl0⟩
  · intro u hu _ U
    have hs' : s = p ∨ s = q := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hs
    obtain ⟨q0, hq0, hl0, hrank⟩ :=
      protected_base (s := s) A.property.1 A.property.2.1 A.property.2.2.1 A.property.2.2.2 hs'
    obtain ⟨extra, hmarks, hext⟩ := firstRow_marks A.val u hu
    obtain ⟨hU, hL⟩ := transport_general (u.apply A.val.first) extra hmarks hext q0 hq0 hrank
    exact ⟨U.keep.vertex q0, hU, hL.trans hl0⟩
