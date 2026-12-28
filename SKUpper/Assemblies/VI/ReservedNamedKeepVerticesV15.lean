module
public import SKUpper.Assemblies.VI.ReservedCanonicalMarkGeometryV11
public import SKUpper.Assemblies.VI.ReservedSinglePaddingAppendNextV12
public import SKUpper.Marked.FutureStem
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

@[expose] public section
noncomputable section
namespace SKUpper

theorem reservedTerminalDescendantV15 {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    ∃ t, onAncestry T i (T.terminal t) := by
  by_cases top : T.level i = 1
  · obtain ⟨j,hj⟩ := T.occupied i top
    exact ⟨j,hj.symm ▸ ancestry_refl T i⟩
  · have hl : T.level i < 1 := lt_of_le_of_ne (T.level i).property.2 top
    obtain ⟨j,nonroot,hj⟩ := T.continues i hl
    obtain ⟨t,desc⟩ := reservedTerminalDescendantV15 T j
    exact ⟨t,ancestry_trans (hj ▸ ancestry_parent T j) desc⟩
termination_by v+1-i.val
decreasing_by
  have lt : i.val < j.val := hj ▸ (T.parentEarlier j nonroot).1
  omega

theorem reservedNamedKeepAncestryV15 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (K : KeepsHistory H J) {i j : Fin (H.vertices+1)} (h : onAncestry H.skeleton i j) :
    onAncestry J.skeleton (K.vertex i) (K.vertex j) := by
  have h' := K.ancestry (vertexAddress H.skeleton i) (vertexAddress H.skeleton j)
    (vertexAddress_legal _ _) (vertexAddress_legal _ _)
  rw [show K.point (vertexAddress H.skeleton i) = vertexAddress J.skeleton (K.vertex i) from K.keep_vertex i,
    show K.point (vertexAddress H.skeleton j) = vertexAddress J.skeleton (K.vertex j) from K.keep_vertex j] at h'
  have goal := (meet_eq_left (vertexAddress_legal J.skeleton (K.vertex i))
    (vertexAddress_legal J.skeleton (K.vertex j))).1
  apply (goal ?_).1
  exact h'.trans (((meet_eq_left (vertexAddress_legal H.skeleton i) (vertexAddress_legal H.skeleton j)).2
    ⟨h,ancestry_level_le h⟩).trans (keep_level K i).symm)

theorem reservedNamedKeepVertexV15 {k l n m : ℕ}
    {H : HistoryTree k} {J : HistoryTree l} {X : HistoryTree n} {Y : HistoryTree m}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (S : ReservedSkeletonRelabelV7 X.skeleton Y.skeleton)
    (A : KeepsHistory H X) (B : KeepsHistory J Y)
    (names : ∀ i, S.spin (A.spin i) = B.spin (R.spin i)) (i : Fin (H.vertices+1)) :
    S.vertex (A.vertex i) = B.vertex (R.vertex i) := by
  obtain ⟨j,hj⟩ := reservedTerminalDescendantV15 H.skeleton i
  have ancA := (S.ancestry_iff (A.vertex i) (A.vertex (H.skeleton.terminal j))).2
    (reservedNamedKeepAncestryV15 A hj)
  rw [A.terminals,S.terminal,names,← B.terminals,← R.terminal] at ancA
  have ancB := reservedNamedKeepAncestryV15 B ((R.ancestry_iff i (H.skeleton.terminal j)).2 hj)
  apply reservedSameAncestorLevelV11 ancA ancB
  exact (S.level _).symm.trans ((keep_level A _).trans ((R.level i).trans (keep_level B _).symm))

end SKUpper
