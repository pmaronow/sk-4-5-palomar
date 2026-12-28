module
public import SKUpper.Marked.NativeAppend

@[expose] public section
noncomputable section
namespace SKUpper
open FourPapersCommon FiniteTerminalGenealogy FieldStep

def nativeVertexPath {d : ℕ} {T : FiniteTerminalGenealogy d} :
    FiniteCascadeRecordVertex T → List FieldStep
  | .root _ => []
  | .child i => advance :: nativeVertexPath i
  | .left i => left :: nativeVertexPath i
  | .right i => right :: nativeVertexPath i
termination_by structural i => i

def nativeVertexAt {d : ℕ} (T : FiniteTerminalGenealogy d) (p : List FieldStep) :
    Option (FiniteCascadeRecordVertex T) :=
  match T, p with
  | T, [] => some (.root T)
  | .advance U, .advance :: tail => (nativeVertexAt U tail).map FiniteCascadeRecordVertex.child
  | .fork U V, .left :: tail => (nativeVertexAt U tail).map (fun i => .left (U := V) i)
  | .fork U V, .right :: tail => (nativeVertexAt V tail).map (fun i => .right (T := U) i)
  | _, _ => none
termination_by structural T

theorem nativeVertexAt_depth {d : ℕ} (T : FiniteTerminalGenealogy d) (p : List FieldStep) :
    (nativeVertexAt T p).map FiniteCascadeRecordVertex.depth = fieldNodeDepth T p := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => rfl
    | cons s p => cases s <;> rfl
  | advance T ih =>
    cases p with
    | nil => rfl
    | cons s p => cases s <;> simp [nativeVertexAt, fieldNodeDepth, ← ih, Function.comp_def]
  | fork U V ihU ihV =>
    cases p with
    | nil => rfl
    | cons s p =>
      cases s <;> simp [nativeVertexAt, fieldNodeDepth, ← ihU, ← ihV, Function.comp_def]

theorem nativeVertexAt_path {d : ℕ} {T : FiniteTerminalGenealogy d}
    (i : FiniteCascadeRecordVertex T) : nativeVertexAt T (nativeVertexPath i) = some i := by
  induction i with
  | root T => cases T <;> rfl
  | child v ih => simp [nativeVertexPath, nativeVertexAt, ih]
  | left v ih => simp [nativeVertexPath, nativeVertexAt, ih]
  | right v ih => simp [nativeVertexPath, nativeVertexAt, ih]

theorem nativeVertexPath_depth {d : ℕ} {T : FiniteTerminalGenealogy d}
    (i : FiniteCascadeRecordVertex T) :
    fieldNodeDepth T (nativeVertexPath i) = some i.depth := by
  rw [← nativeVertexAt_depth, nativeVertexAt_path]
  rfl

theorem nativeVertexPath_of_at {d : ℕ} (T : FiniteTerminalGenealogy d) (p : List FieldStep)
    (i : FiniteCascadeRecordVertex T) (h : nativeVertexAt T p = some i) : nativeVertexPath i = p := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => cases h; rfl
    | cons s p => cases s <;> simp [nativeVertexAt] at h
  | advance T ih =>
    cases p with
    | nil => cases h; rfl
    | cons s p =>
      cases s <;> simp only [nativeVertexAt, reduceCtorEq, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      rw [nativeVertexPath, ih _ _ hj]
  | fork U V ihU ihV =>
    cases p with
    | nil => cases h; rfl
    | cons s p =>
      cases s <;> simp only [nativeVertexAt, reduceCtorEq, Option.map_eq_some_iff] at h
      · obtain ⟨j, hj, rfl⟩ := h
        rw [nativeVertexPath, ihU _ _ hj]
      · obtain ⟨j, hj, rfl⟩ := h
        rw [nativeVertexPath, ihV _ _ hj]

theorem HistoryTree.exists_nativeCursor {k : ℕ} (H : HistoryTree k)
    (i : Fin (H.vertices+1)) :
    ∃ u : FiniteCascadeRecordVertex H.original.tree,
      H.contraction.point (nativeVertexPath u) = (i, H.skeleton.level i) := by
  obtain ⟨p, d, hd, hp⟩ := H.contraction.onto i
  rw [← nativeVertexAt_depth] at hd
  obtain ⟨u, hu, _⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨u, (congrArg H.contraction.point (nativeVertexPath_of_at _ p u hu)).trans hp⟩

def HistoryTree.nativeCursor {k : ℕ} (H : HistoryTree k) (i : Fin (H.vertices+1)) :
    FiniteCascadeRecordVertex H.original.tree :=
  (H.exists_nativeCursor i).choose

theorem HistoryTree.nativeCursor_point {k : ℕ} (H : HistoryTree k) (i : Fin (H.vertices+1)) :
    H.contraction.point (nativeVertexPath (H.nativeCursor i)) = (i, H.skeleton.level i) :=
  (H.exists_nativeCursor i).choose_spec

theorem HistoryTree.nativeCursor_level {k : ℕ} (H : HistoryTree k) (i : Fin (H.vertices+1)) :
    H.original.level (H.nativeCursor i).depth = H.skeleton.level i := by
  have h := (H.contraction.location _ _ (nativeVertexPath_depth (H.nativeCursor i))).2
  rw [H.nativeCursor_point] at h
  exact h.symm

def HistoryTree.appendOriginalAt {k : ℕ} (H : HistoryTree k) (i : Fin (H.vertices+1)) :
    OriginalTree (k+1) :=
  Marked.appendTerminal H.original (H.nativeCursor i)

end SKUpper
