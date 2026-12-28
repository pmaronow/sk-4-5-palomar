module
public import SKUpper.Marked.GenealogyHistoryAppend

public section
noncomputable section
namespace SKUpper
namespace StructuralGraft

private theorem choiceMark_name {v u : ℕ} (n : ℕ) (i : Fin (u+1)) (b : AddressChoice v)
    (M : HistoryMark u) (hM : M ∈ newChoiceMark n i b) : M.name = n := by
  cases b with
  | inl a => simp [newChoiceMark] at hM
  | inr a =>
    obtain ⟨j,w⟩ := a
    simp only [newChoiceMark, List.mem_singleton] at hM
    rw [hM]

private theorem choiceMark_unique {v u : ℕ} (n : ℕ) (i : Fin (u+1)) (b : AddressChoice v)
    (M N : HistoryMark u) (hM : M ∈ newChoiceMark n i b) (hN : N ∈ newChoiceMark n i b) :
    M = N := by
  cases b with
  | inl a => simp [newChoiceMark] at hM
  | inr a =>
    obtain ⟨j,w⟩ := a
    simp only [newChoiceMark, List.mem_singleton] at hM hN
    exact hM.trans hN.symm

@[expose] def newMarks {v u : ℕ} (n : ℕ) (b c : AddressChoice v) (i j : Fin (u+1)) :
    List (HistoryMark u) :=
  newChoiceMark n i b ++ newChoiceMark (n+1) j c

private theorem newMarks_name {v u : ℕ} (n : ℕ) (b c : AddressChoice v) (i j : Fin (u+1))
    (M : HistoryMark u) (hM : M ∈ newMarks n b c i j) :
    n ≤ M.name ∧ M.name < n+2 := by
  rcases List.mem_append.mp hM with hi | hj
  · have h := choiceMark_name n i b M hi
    omega
  · have h := choiceMark_name (n+1) j c M hj
    omega

private theorem newMarks_named {v u : ℕ} (n : ℕ) (b c : AddressChoice v) (i j : Fin (u+1))
    (M N : HistoryMark u) (hM : M ∈ newMarks n b c i j) (hN : N ∈ newMarks n b c i j)
    (h : M.name = N.name) : M = N := by
  rcases List.mem_append.mp hM with hMi | hMj <;> rcases List.mem_append.mp hN with hNi | hNj
  · exact choiceMark_unique n i b M N hMi hNi
  · have h1 := choiceMark_name n i b M hMi
    have h2 := choiceMark_name (n+1) j c N hNj
    omega
  · have h1 := choiceMark_name (n+1) j c M hMj
    have h2 := choiceMark_name n i b N hNi
    omega
  · exact choiceMark_unique (n+1) j c M N hMj hNj

private theorem newMarks_nodup {v u : ℕ} (n : ℕ) (b c : AddressChoice v) (i j : Fin (u+1)) :
    (newMarks n b c i j).Nodup := by
  cases b <;> cases c <;> simp [newMarks, newChoiceMark, HistoryMark.mk.injEq]

private theorem oldMark_name {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (hB : AppendMarks B []) (M : HistoryMark B.after.vertices) (h : M ∈ B.after.marks) :
    M.name < H.nextMark := by
  rw [hB.2, List.append_nil] at h
  obtain ⟨N,hN,rfl⟩ := List.mem_map.mp h
  exact H.marksBelow N hN

@[expose] def markedAfter {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (hB : AppendMarks B []) (b c : AddressChoice H.vertices)
    (i j : Fin (B.after.vertices+1)) : HistoryTree B.arity :=
  { B.after with
    marks := B.after.marks ++ newMarks H.nextMark b c i j
    marksNodup := by
      refine B.after.marksNodup.append (newMarks_nodup H.nextMark b c i j) ?_
      apply List.disjoint_left.mpr
      intro M hM hM'
      exact (not_lt_of_ge (newMarks_name H.nextMark b c i j M hM').1) (oldMark_name B hB M hM)
    marksBelow := by
      intro M hM
      rcases List.mem_append.mp hM with hM | hM
      · exact B.after.marksBelow M hM
      · rw [hB.1]
        exact (newMarks_name H.nextMark b c i j M hM).2
    marksNamed := by
      intro M hM N hN he
      rcases List.mem_append.mp hM with hMo | hMn <;> rcases List.mem_append.mp hN with hNo | hNn
      · exact B.after.marksNamed M hMo N hNo he
      · have hu := oldMark_name B hB M hMo
        have hl := (newMarks_name H.nextMark b c i j N hNn).1
        omega
      · have hl := (newMarks_name H.nextMark b c i j M hMn).1
        have hu := oldMark_name B hB N hNo
        omega
      · exact newMarks_named H.nextMark b c i j M N hMn hNn he }

@[expose] def attachRankMarks {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (hB : AppendMarks B []) (b c : AddressChoice H.vertices)
    (i j : Fin (B.after.vertices+1)) : AddressedAppend H where
  arity := B.arity
  after := markedAfter B hB b c i j
  first := B.first
  second := B.second
  distinct := B.distinct
  keep :=
    { spin := B.keep.spin
      spin_injective := B.keep.spin_injective
      vertex := B.keep.vertex
      vertex_key := B.keep.vertex_key
      point := B.keep.point
      point_injective := B.keep.point_injective
      keep_vertex := B.keep.keep_vertex
      same_time := B.keep.same_time
      legality := B.keep.legality
      ancestry := B.keep.ancestry
      terminals := B.keep.terminals }
  exhaustive := B.exhaustive

theorem attachRankMarks_marks {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (hB : AppendMarks B []) (b c : AddressChoice H.vertices)
    (i j : Fin (B.after.vertices+1)) :
    AppendMarks (attachRankMarks B hB b c i j)
      (newChoiceMark H.nextMark i b ++ newChoiceMark (H.nextMark+1) j c) := by
  refine ⟨hB.1,?_⟩
  change B.after.marks ++ newMarks H.nextMark b c i j = _
  rw [hB.2, List.append_nil]
  rfl

theorem attachRankMarks_original {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (hB : AppendMarks B []) (b c : AddressChoice H.vertices)
    (i j : Fin (B.after.vertices+1)) :
    (attachRankMarks B hB b c i j).after.original = B.after.original := by
  rfl

variable {k : ℕ} (H : HistoryTree k) (i : Fin (H.vertices+1))

private theorem oldFresh_noMarks (a : Fin k) : AppendMarks (oldFresh H i a) [] := by
  obtain ⟨u, hu, h1, h2, h3, h4⟩ := oldFresh_geometry H i a
  exact h4

private theorem separate_noMarks (j : Fin (H.vertices+1)) : AppendMarks (separate H i j) [] := by
  obtain ⟨v, w, h1, h2, h3, h4, h5, h6, h7⟩ := separate_geometry H i j
  exact h7

private theorem same_noMarks : AppendMarks (same H i) [] := by
  obtain ⟨v, h1, h2, h3, h4, h5, h6⟩ := same_geometry H i
  exact h6

def oldFreshAtVertex (a : Fin k) (b : AddressChoice H.vertices) : AddressedAppend H :=
  let B := oldFresh H i a
  attachRankMarks B (oldFresh_noMarks H i a) b (.inl i) (B.keep.vertex i) (B.keep.vertex i)

def separateAtVertices (j : Fin (H.vertices+1)) (b c : AddressChoice H.vertices) : AddressedAppend H :=
  let B := separate H i j
  attachRankMarks B (separate_noMarks H i j) b c (B.keep.vertex i) (B.keep.vertex j)

def sameAtVertex (b : AddressChoice H.vertices) : AddressedAppend H :=
  let B := same H i
  attachRankMarks B (same_noMarks H i) b (.inl i) (B.keep.vertex i) (B.keep.vertex i)

private theorem located_vertex_unique {A : AddressedAppend H} {u : Fin (A.after.vertices+1)}
    (h : Located A (i,H.skeleton.level i) u) : u = A.keep.vertex i := by
  exact (congrArg Prod.fst h).symm.trans (congrArg Prod.fst (A.keep.keep_vertex i))

theorem oldFreshAtVertex_geometry (D : Trial) (a : Fin k) (b : AddressChoice H.vertices)
    (hb : choiceAddress D H.skeleton b = (i,H.skeleton.level i)) :
    let B := oldFreshAtVertex H i a b
    ∃ v, Located B (choiceAddress D H.skeleton b) v ∧ B.first = B.keep.spin a ∧
      FreshExit B v B.second ∧
      OnlyAppendVertices B [choiceAddress D H.skeleton b] [B.after.skeleton.terminal B.second] ∧
      AppendMarks B (newChoiceMark H.nextMark v b) := by
  obtain ⟨v, hv, hfirst, hexit, honly, hm⟩ := oldFresh_geometry H i a
  obtain rfl := located_vertex_unique H i hv
  rw [hb]
  refine ⟨_, hv, hfirst, hexit, honly, ?_⟩
  have hm' := attachRankMarks_marks
    (oldFresh H i a) (oldFresh_noMarks H i a) b (.inl i)
    ((oldFresh H i a).keep.vertex i) ((oldFresh H i a).keep.vertex i)
  simp only [newChoiceMark, List.append_nil] at hm'
  exact hm'

theorem separateAtVertices_geometry (D : Trial) (j : Fin (H.vertices+1))
    (b c : AddressChoice H.vertices)
    (hb : choiceAddress D H.skeleton b = (i,H.skeleton.level i))
    (hc : choiceAddress D H.skeleton c = (j,H.skeleton.level j)) :
    let B := separateAtVertices H i j b c
    ∃ v w, Located B (choiceAddress D H.skeleton b) v ∧ Located B (choiceAddress D H.skeleton c) w ∧
      FreshExit B v B.first ∧ FreshExit B w B.second ∧ DistinctExitFields B v w ∧
      OnlyAppendVertices B [choiceAddress D H.skeleton b, choiceAddress D H.skeleton c]
        [B.after.skeleton.terminal B.first, B.after.skeleton.terminal B.second] ∧
      AppendMarks B (newChoiceMark H.nextMark v b ++ newChoiceMark (H.nextMark+1) w c) := by
  obtain ⟨v, w, hv, hw, h1, h2, hd, ho, hm⟩ := separate_geometry H i j
  obtain rfl := located_vertex_unique H i hv
  obtain rfl := located_vertex_unique H j hw
  rw [hb, hc]
  exact ⟨_, _, hv, hw, h1, h2, hd, ho, attachRankMarks_marks _ _ _ _ _ _⟩

theorem sameAtVertex_geometry (D : Trial) (b : AddressChoice H.vertices)
    (hb : choiceAddress D H.skeleton b = (i,H.skeleton.level i)) :
    let B := sameAtVertex H i b
    ∃ v, Located B (choiceAddress D H.skeleton b) v ∧
      FreshExit B v B.first ∧ FreshExit B v B.second ∧ DistinctExitFields B v v ∧
      OnlyAppendVertices B [choiceAddress D H.skeleton b]
        [B.after.skeleton.terminal B.first, B.after.skeleton.terminal B.second] ∧
      AppendMarks B (newChoiceMark H.nextMark v b) := by
  obtain ⟨v, hv, h1, h2, hd, ho, hm⟩ := same_geometry H i
  obtain rfl := located_vertex_unique H i hv
  rw [hb]
  refine ⟨_, hv, h1, h2, hd, ho, ?_⟩
  have hm' := attachRankMarks_marks
    (same H i) (same_noMarks H i) b (.inl i) ((same H i).keep.vertex i) ((same H i).keep.vertex i)
  simp only [newChoiceMark, List.append_nil] at hm'
  exact hm'

end StructuralGraft
end SKUpper
