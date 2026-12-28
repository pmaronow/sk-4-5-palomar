module
public import SKUpper.Marked.ContinuationGraft
public import SKUpper.Definitions.Local.III.Source
public import SKUpper.MarkedAdapters.RoundedRankGeometryV4
public import SKUpper.Marked.GenealogyShared
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.Joint.ContractedMeets
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace SKUpper.Marked

open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open private contractionAncestry from SKUpper.Joint.ContractedMeets
open private nativeMeet_eq_vertexMeet vertexMeet_eq_commonSup commonLevels commonLevels_upperBound
  from SKUpper.MarkedAdapters.RoundedRankGeometryV4

private theorem vertexDepth_le {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) : v.depth ≤ d := by
  induction v with
  | root T => exact le_rfl
  | child v ih => exact ih.trans (Nat.le_succ _)
  | left v ih => exact ih
  | right v ih => exact ih

private theorem exists_leaf_below_cursor {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) : ∃ s : SpinAddress T, nativeVertexPath v <+: terminalNode T s := by
  induction v with
  | root T =>
    have : Nonempty (SpinAddress T) := by
      induction T with
      | leaf => exact ⟨()⟩
      | advance U ih => exact ih
      | fork U V ihU ihV => exact ⟨.inl ihU.some⟩
    exact ⟨this.some, List.nil_prefix⟩
  | child v ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨s, by simpa only [nativeVertexPath, terminalNode, List.cons_prefix_cons, true_and] using hs⟩
  | left v ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨.inl s, by simpa only [nativeVertexPath,terminalNode,Sum.elim_inl,List.cons_prefix_cons, true_and] using hs⟩
  | right v ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨.inr s, by simpa only [nativeVertexPath,terminalNode,Sum.elim_inr,List.cons_prefix_cons, true_and] using hs⟩

private theorem vertex_entrance_disorder {m d : ℕ} {T : FiniteTerminalGenealogy d} (R : CascadeRow m)
    (q : ℕ → Level) (v : FiniteCascadeRecordVertex T) (z : RowEntrance m × RowRecords m T) :
    (rowVertexEntrance R q v z).1 = z.1.1 := by
  induction v with
  | root T => rfl
  | child v ih => exact ih _
  | left v ih => exact ih _
  | right v ih => exact ih _

theorem fieldAlong_eq_nativeVertexEntranceV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (q : ℕ → Level) (hq : Antitone q) (v : FiniteCascadeRecordVertex T)
    (a : SpinAddress T) (ha : nativeVertexPath v <+: terminalNode T a)
    (z : RowEntrance m × RowRecords m T) :
    fieldAlong R q T a z.1.2 z.2 (q v.depth) = (rowVertexEntrance R q v z).2 := by
  induction v with
  | root T => exact fieldAlong_before_entry R q hq T a z.1.2 z.2 _ le_rfl
  | @child d T v ih =>
    have h : nativeVertexPath v <+: terminalNode T a := by
      simpa only [nativeVertexPath, terminalNode, List.cons_prefix_cons, true_and] using ha
    have he := (hq (vertexDepth_le v))
    have hf := ih a h (advanceRowEntrance R (q (d+1)) (q d) (z.1,z.2.1),z.2.2)
    rw [rowVertexEntrance]
    change (if q v.depth ≤ q d then
      observedSegment R (q (d+1)) (q d) z.1.2 z.2.1 (q v.depth) else
      fieldAlong R q T a (edgeField R (q (d+1)) z.1.2 z.2.1 (q d)) z.2.2 (q v.depth)) = _
    by_cases eq : q v.depth ≤ q d
    · have eq := le_antisymm eq he
      rw [eq, ite_eq_left le_rfl]
      rw [eq] at hf
      rw [← hf, fieldAlong_before_entry R q hq T a _ _ _ le_rfl]
      simp [observedSegment, max_eq_right (hq (Nat.le_succ d)), advanceRowEntrance]
    · rw [ite_eq_right eq]
      exact hf
  | @left d T U v ih =>
    cases a with
    | inl a =>
      have h : nativeVertexPath v <+: terminalNode T a := by
        simpa only [nativeVertexPath, terminalNode, Sum.elim_inl, List.cons_prefix_cons, true_and] using ha
      exact ih a h (z.1,z.2.1)
    | inr a => simp [nativeVertexPath,terminalNode] at ha
  | @right d T U v ih =>
    cases a with
    | inl a => simp [nativeVertexPath,terminalNode] at ha
    | inr a =>
      have h : nativeVertexPath v <+: terminalNode U a := by
        simpa only [nativeVertexPath, terminalNode, Sum.elim_inr, List.cons_prefix_cons, true_and] using ha
      exact ih a h (z.1,z.2.2)

private theorem terminal_ancestor_of_cursor {k : ℕ} (H : HistoryTree k)
    (v : FiniteCascadeRecordVertex H.original.tree) (i : Fin k)
    (hi : nativeVertexPath v <+: terminalNode H.original.tree (H.original.labels i)) :
    onAncestry H.skeleton (H.contraction.point (nativeVertexPath v)).1 (H.skeleton.terminal i) := by
  obtain ⟨p,hp⟩ := hi
  have hd := fieldNodeDepth_terminalNode H.original.tree (H.original.labels i)
  rw [← hp] at hd
  have ha := contractionAncestry H.contraction (nativeVertexPath v) p hd
  rwa [hp, H.contraction.terminals] at ha

private theorem common_vertex_le_original_meet {k : ℕ} (H : HistoryTree k)
    (i j : Fin k) (v : Fin (H.vertices+1))
    (hi : onAncestry H.skeleton v (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton v (H.skeleton.terminal j)) :
    H.skeleton.level v ≤ meetLevel H.original.level (H.original.labels i) (H.original.labels j) := by
  rw [nativeMeet_eq_vertexMeet, vertexMeet_eq_commonSup]
  apply (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) (H.skeleton.level v).property).symm.le.trans
  apply monotone_projIcc (by norm_num : (0 : ℝ) ≤ 1)
  exact le_csSup (commonLevels_upperBound H.skeleton _ _) ⟨v,hi,hj,rfl⟩

theorem sourceAddressField_eq_descendingV4 {m k : ℕ} (R : CascadeRow m)
    (H : HistoryTree k) (b : TreeAddress H.vertices) (hb : legalAddress H.skeleton b)
    (i : Fin k) (hi : onAncestry H.skeleton b.1 (H.skeleton.terminal i)) (z : RowRecord m k H) :
    sourceAddressField R H b z =
      fieldAlong R H.original.level H.original.tree (H.original.labels i) 0 z.2 b.2 := by
  classical
  have he : ∃ j, onAncestry H.skeleton b.1 (H.skeleton.terminal j) := ⟨i,hi⟩
  unfold sourceAddressField
  rw [dite_eq_left he]
  exact fieldAlong_agree_before_meet R H.original.level H.original.schedule.1 H.original.tree
    (H.original.labels he.choose) (H.original.labels i) 0 z.2 b.2
    ((hb.elim Eq.le fun hh => hh.2.le).trans (common_vertex_le_original_meet H _ _ b.1 he.choose_spec hi))

theorem nativeCursor_entrance_eq_sourceAddressFieldV4 {m k : ℕ} (R : CascadeRow m)
    (H : HistoryTree k) (v : Fin (H.vertices+1)) (z : RowRecord m k H) :
    rowVertexEntrance R H.original.level (H.nativeCursor v) ((z.1,0),z.2) =
      (z.1,sourceAddressField R H (v,H.skeleton.level v) z) := by
  obtain ⟨a,ha⟩ := exists_leaf_below_cursor (H.nativeCursor v)
  obtain ⟨i,rfl⟩ := H.original.labels.surjective a
  have hAnc := terminal_ancestor_of_cursor H (H.nativeCursor v) i ha
  rw [H.nativeCursor_point] at hAnc
  refine Prod.ext (vertex_entrance_disorder R _ _ _) ?_
  have h := fieldAlong_eq_nativeVertexEntranceV4 R H.original.level H.original.schedule.1
    (H.nativeCursor v) _ ha ((z.1,0),z.2)
  rw [H.nativeCursor_level] at h
  exact h.symm.trans (sourceAddressField_eq_descendingV4 R H (v,H.skeleton.level v)
    (Or.inl rfl) i hAnc z).symm

end SKUpper.Marked
