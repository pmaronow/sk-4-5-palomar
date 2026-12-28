module
public import SKUpper.Assemblies.III.ReservedPrivateForkMomentV6
public import SKUpper.Statements.VI.ReservedExteriorAnalyticV4
public import SKUpper.Joint.MarkedAddresses
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
public import SKUpper.Marked.ClusterExitGeometry
public import SKUpper.Marked.GenealogyAttach

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon FiniteTerminalGenealogy
open SKUpper.Marked

namespace SKUpper
namespace PrivateForkGeometry

private theorem commonPath_spec {n : ℕ} (T : FiniteTerminalGenealogy n) (s t : SpinAddress T) :
    fieldNodeDepth T (commonFieldPath T s t) = some (observationCommonLevel T s t) ∧
    commonFieldPath T s t <+: terminalNode T s ∧
    commonFieldPath T s t <+: terminalNode T t := by
  induction T with
  | leaf => simp [commonFieldPath, terminalNode, fieldNodeDepth, observationCommonLevel]
  | advance U ih =>
    simpa only [commonFieldPath, terminalNode, fieldNodeDepth, observationCommonLevel,
      List.cons_prefix_cons, true_and] using ih s t
  | fork U V ihU ihV =>
    cases s with
    | inl s =>
      cases t with
      | inl t => simpa only [commonFieldPath, terminalNode, fieldNodeDepth,
          observationCommonLevel, Sum.elim_inl, List.cons_prefix_cons, true_and] using ihU s t
      | inr t => simp [commonFieldPath, fieldNodeDepth, observationCommonLevel]
    | inr s =>
      cases t with
      | inl t => simp [commonFieldPath, fieldNodeDepth, observationCommonLevel]
      | inr t => simpa only [commonFieldPath, terminalNode, fieldNodeDepth,
          observationCommonLevel, Sum.elim_inr, List.cons_prefix_cons, true_and] using ihV s t

private theorem contraction_prefix_ancestry {v k : ℕ} {T : MarkedSkeleton v k}
    {G : OriginalTree k} (C : FieldContraction T G) (p suffix : List FieldStep) {d : ℕ}
    (hs : fieldNodeDepth G.tree (p ++ suffix) = some d) :
    onAncestry T (C.point p).1 (C.point (p ++ suffix)).1 := by
  have hstep (i : Fin (v + 1)) (n : ℕ) : ascend T i (n + 1) = ascend T (T.parent i) n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg T.parent ih
  have hw : ∃ n, ascend T (C.point (p ++ suffix)).1 n = (C.point p).1 := by
    induction suffix using List.reverseRecOn generalizing d with
    | nil => exact ⟨0, by simp [ascend]⟩
    | append_singleton tail a ih =>
      rw [← List.append_assoc] at hs ⊢
      obtain ⟨e, he, _⟩ := Marked.fieldNodeDepth_prefix G.tree (p ++ tail) [a] hs
      obtain ⟨n, hn⟩ := ih he
      have hedge := C.edge (p ++ tail) a e d he hs
      split_ifs at hedge
      · exact ⟨n, by rw [hedge]; exact hn⟩
      · rcases hedge.2 with h | ⟨_, _, h⟩
        · exact ⟨n, h ▸ hn⟩
        · exact ⟨n + 1, by rw [hstep, h]; exact hn⟩
  obtain ⟨n, hn⟩ := hw
  by_cases hv : n ≤ v
  · exact ⟨n, hv, hn⟩
  have hi : (C.point (p ++ suffix)).1.val ≤ v := Nat.le_of_lt_succ (C.point _).1.isLt
  exact ⟨v, le_rfl, (T.ascend_eq_root _ _ hi).trans
    ((T.ascend_eq_root _ _ (hi.trans (by omega))).symm.trans hn)⟩

private theorem level_le_meet_of_ancestry
    (meets : SameOriginalTerminalStatement) {k : ℕ} (H : HistoryTree k)
    (i j : Fin k) (v : Fin (H.vertices + 1))
    (hi : onAncestry H.skeleton v (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton v (H.skeleton.terminal j)) :
    H.skeleton.level v ≤ pairMeet H.original (i,j) := by
  let T := H.skeleton
  rw [pairMeet, meets H.vertices k T H.original ⟨H.contraction⟩ i j]
  have hu : T.level v ≤ 1 := (T.level v).property.2
  unfold addressMeet
  split_ifs
  · simpa only [min_self] using hu
  · exact hu
  · exact hu
  · let V : Set ℝ := {r | ∃ w, onAncestry T w (T.terminal i) ∧
      onAncestry T w (T.terminal j) ∧ r = (T.level w : ℝ)}
    have hb : BddAbove V := ⟨1, fun r ⟨w, _, _, hw⟩ => hw ▸ (T.level w).property.2⟩
    have hv : (T.level v : ℝ) ∈ V := ⟨v, hi, hj, rfl⟩
    have hl := le_csSup hb hv
    change T.level v ≤ projIcc 0 1 _ (sSup V)
    rw [projIcc_of_mem _ ⟨(T.level v).property.1.trans hl,
      csSup_le ⟨_, hv⟩ (fun _ ⟨w, _, _, hw⟩ => hw ▸ (T.level w).property.2)⟩]
    exact hl

private theorem testedVertex_spec (meets : SameOriginalTerminalStatement) {k : ℕ}
    (H : HistoryTree k) (ab : Fin k × Fin k) :
    H.skeleton.level (H.testedVertex ab) = pairMeet H.original ab ∧
    onAncestry H.skeleton (H.testedVertex ab) (H.skeleton.terminal ab.1) ∧
    onAncestry H.skeleton (H.testedVertex ab) (H.skeleton.terminal ab.2) := by
  let G := H.original
  let s := G.labels ab.1
  let t := G.labels ab.2
  let path := commonFieldPath G.tree s t
  let v := H.testedVertex ab
  obtain ⟨hd, hps, hpt⟩ := commonPath_spec G.tree s t
  obtain ⟨ls, hls⟩ := hps
  obtain ⟨lt, hlt⟩ := hpt
  have hs := Marked.fieldNodeDepth_terminalNode G.tree s
  have ht := Marked.fieldNodeDepth_terminalNode G.tree t
  have ha := contraction_prefix_ancestry H.contraction path ls (hls ▸ hs)
  have hb := contraction_prefix_ancestry H.contraction path lt (hlt ▸ ht)
  have h₁ : onAncestry H.skeleton v (H.skeleton.terminal ab.1) := by
    rw [show path ++ ls = terminalNode G.tree s from hls, H.contraction.terminals ab.1] at ha
    exact ha
  have h₂ : onAncestry H.skeleton v (H.skeleton.terminal ab.2) := by
    rw [show path ++ lt = terminalNode G.tree t from hlt, H.contraction.terminals ab.2] at hb
    exact hb
  have hloc := H.contraction.location path _ hd
  refine ⟨le_antisymm (level_le_meet_of_ancestry meets H _ _ v h₁ h₂) ?_, h₁, h₂⟩
  change G.level (observationCommonLevel G.tree s t) ≤ H.skeleton.level v
  rw [← hloc.2]
  exact hloc.1.elim Eq.le (fun h => h.2.le)

private theorem keep_vertex_level {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (keep : KeepsHistory H J) (i : Fin (H.vertices + 1)) :
    J.skeleton.level (keep.vertex i) = H.skeleton.level i := by
  have h := keep.same_time (i, H.skeleton.level i) (Or.inl rfl)
  rwa [keep.keep_vertex] at h

private theorem level_le_of_ancestor {v k : ℕ} (T : MarkedSkeleton v k)
    {i j : Fin (v + 1)} (h : onAncestry T i j) : T.level i ≤ T.level j := by
  obtain ⟨n, hn, rfl⟩ := h
  clear hn
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [ascend]
    by_cases h : ascend T j n = 0
    · simpa only [h, T.rootParent] using ih
    · exact (T.parentEarlier _ h).2.le.trans ih

private theorem level_lt_of_ancestor {v k : ℕ} (T : MarkedSkeleton v k)
    {i j : Fin (v + 1)} (h : onAncestry T i j) (hne : i ≠ j) : T.level i < T.level j := by
  obtain ⟨n, hn, he⟩ := h
  cases n with
  | zero => exact (hne he.symm).elim
  | succ n =>
    have hj : j ≠ 0 := by
      intro h
      cases h
      have hz := T.ascend_eq_root 0 (n + 1) (Nat.zero_le _)
      exact hne (he.symm.trans hz)
    have hstep (n : ℕ) : ascend T j (n + 1) = ascend T (T.parent j) n := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg T.parent ih
    have hpa : onAncestry T i (T.parent j) :=
      ⟨n, (Nat.le_succ n).trans hn, (hstep n).symm.trans he⟩
    exact (level_le_of_ancestor T hpa).trans_lt (T.parentEarlier j hj).2

private theorem terminal_ancestor_of_meet {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v + 1)) (j : Fin k)
    (h : addressMeet T (i,T.level i) (T.terminal j,1) = T.level i) :
    onAncestry T i (T.terminal j) := by
  by_cases he : i = T.terminal j
  · exact ⟨0, Nat.zero_le _, he.symm⟩
  by_contra hn
  by_cases hj : onAncestry T (T.terminal j) i
  · have hlt := level_lt_of_ancestor T hj (Ne.symm he)
    rw [T.ends j] at hlt
    exact ((T.level i).property.2.not_gt hlt)
  let S : Set ℝ := {r | ∃ w, onAncestry T w i ∧ onAncestry T w (T.terminal j) ∧ r = (T.level w : ℝ)}
  have hroot (w : Fin (v + 1)) : onAncestry T 0 w :=
    ⟨v, le_rfl, T.ascend_eq_root w v (Nat.le_of_lt_succ w.isLt)⟩
  have hs : (0 : ℝ) ∈ S := ⟨0, hroot i, hroot _, by rw [T.rootLevel]; rfl⟩
  have hb : BddAbove S := ⟨1, fun r ⟨w,_,_,hw⟩ => hw ▸ (T.level w).property.2⟩
  have hf : S.Finite := (Set.finite_range fun w : Fin (v + 1) => (T.level w : ℝ)).subset
    (fun _ ⟨w,_,_,hw⟩ => ⟨w,hw.symm⟩)
  have hlt : sSup S < (T.level i : ℝ) := (hf.csSup_lt_iff ⟨_,hs⟩).2 (by
    rintro r ⟨w,hw,hj',rfl⟩
    exact level_lt_of_ancestor T hw (fun e => hn (e ▸ hj')))
  have hh : sSup S ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hb hs, csSup_le ⟨_,hs⟩ (fun r ⟨w,_,_,hw⟩ => hw ▸ (T.level w).property.2)⟩
  simp only [addressMeet, he, hn, hj, ite_false] at h
  change projIcc 0 1 _ (sSup S) = T.level i at h
  rw [projIcc_of_mem _ hh] at h
  exact hlt.ne (congrArg Subtype.val h)

private theorem keep_ancestor_terminal {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (keep : KeepsHistory H J) (i : Fin (H.vertices + 1)) (j : Fin k)
    (h : onAncestry H.skeleton i (H.skeleton.terminal j)) :
    onAncestry J.skeleton (keep.vertex i) (J.skeleton.terminal (keep.spin j)) := by
  have ht : keep.point (H.skeleton.terminal j,1) =
      (J.skeleton.terminal (keep.spin j),1) := by
    simpa only [H.skeleton.ends, J.skeleton.ends, keep.terminals] using
      keep.keep_vertex (H.skeleton.terminal j)
  have hm := keep.ancestry (i,H.skeleton.level i) (H.skeleton.terminal j,1)
    (Or.inl rfl) (Or.inl (H.skeleton.ends j).symm)
  rw [keep.keep_vertex, ht] at hm
  apply terminal_ancestor_of_meet
  rw [hm, keep_vertex_level]
  simp only [addressMeet, h]
  split_ifs
  · exact min_eq_left (H.skeleton.level i).property.2
  · rfl

private theorem pairMeet_keep (meets : SameOriginalTerminalStatement) {k l : ℕ}
    {H : HistoryTree k} {J : HistoryTree l} (keep : KeepsHistory H J) (i j : Fin k) :
    pairMeet J.original (keep.spin i, keep.spin j) = pairMeet H.original (i,j) := by
  rw [pairMeet, pairMeet, meets J.vertices l J.skeleton J.original ⟨J.contraction⟩,
    meets H.vertices k H.skeleton H.original ⟨H.contraction⟩]
  have hp (a : Fin k) : keep.point (H.skeleton.terminal a, 1) =
      (J.skeleton.terminal (keep.spin a), 1) := by
    simpa only [H.skeleton.ends, J.skeleton.ends, keep.terminals] using
      keep.keep_vertex (H.skeleton.terminal a)
  have ha (a : Fin k) : legalAddress H.skeleton (H.skeleton.terminal a, 1) :=
    Or.inl (H.skeleton.ends a).symm
  simpa only [hp] using keep.ancestry _ _ (ha i) (ha j)

private theorem appendMarks_for_move {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hA : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : ReservedMoveLegalV4 D H u) :
    ∃ L, AppendMarks (u.apply A) L ∧ ∀ m ∈ L, m.rank ≠ none := by
  have newRank (n : ℕ) (v : ℕ) (i : Fin (v + 1)) (b : AddressChoice H.vertices)
      (m : HistoryMark v) (hm : m ∈ newChoiceMark n i b) : m.rank ≠ none := by
    cases b with
    | inl b => simp [newChoiceMark] at hm
    | inr b => rcases b with ⟨j,w⟩; simp [newChoiceMark] at hm; simp [hm]
  cases u with
  | oldPair i j h => exact ⟨[], (hA.1 i j h).2.2.2, by simp⟩
  | oldFresh i b =>
    obtain ⟨v, _, _, _, _, hm⟩ := hA.2.1 i b hu
    exact ⟨_, hm, fun m h => newRank _ _ _ _ m h⟩
  | separate b c =>
    obtain ⟨v, w, _, _, _, _, _, _, hm⟩ := hA.2.2.1 b c hu.1 hu.2
    exact ⟨_, hm, fun m h => (List.mem_append.mp h).elim (newRank _ _ _ _ m) (newRank _ _ _ _ m)⟩
  | same b =>
    obtain ⟨v, _, _, _, _, _, hm⟩ := hA.2.2.2.1 b hu
    exact ⟨_, hm, fun m h => newRank _ _ _ _ m h⟩
  | branch b w =>
    obtain ⟨v, z, _, _, _, _, _, _, _, _, _, hm⟩ := hA.2.2.2.2.1 b w hu.1 hu.2.1 hu.2.2
    refine ⟨_, hm, fun m h => (List.mem_append.mp h).elim (newRank _ _ _ _ m) ?_⟩
    intro he
    rcases List.mem_singleton.mp he with rfl
    exact Option.some_ne_none _

private theorem unranked_mark_of_append {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hA : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : ReservedMoveLegalV4 D H u)
    (m : HistoryMark (u.apply A).after.vertices) (hm : m ∈ (u.apply A).after.marks)
    (hr : m.rank = none) :
    ∃ M ∈ H.marks, M.name = m.name ∧ M.rank = none ∧ (u.apply A).keep.vertex M.vertex = m.vertex := by
  obtain ⟨L, hL, hn⟩ := appendMarks_for_move A hA u hu
  rw [hL.2] at hm
  obtain ⟨M, hM, he⟩ := List.mem_map.mp ((List.mem_append.mp hm).resolve_right (fun h => hn m h hr))
  exact ⟨M, hM, congrArg HistoryMark.name he, (congrArg HistoryMark.rank he).trans hr,
    congrArg HistoryMark.vertex he⟩

private theorem unranked_mark_of_origin {k : ℕ} (H : HistoryTree k) (ab : Fin k × Fin k)
    (e : Bool)
    (h : H.testedOrigin ab = if e then .earlier else .later) :
    ∃ m ∈ H.marks, m.rank = none ∧ m.vertex = H.testedVertex ab ∧ (m.name = 0 ↔ e = true) := by
  let v := H.testedVertex ab
  unfold HistoryTree.testedOrigin at h
  change (match H.marks.find? (fun m => decide (m.vertex = v)) with
    | none => TestedOrigin.unmarked
    | some m => match m.rank with
      | some w => .drawn m.name w
      | none => if m.name = 0 then .earlier else .later) = _ at h
  cases he : H.marks.find? (fun m => decide (m.vertex = v)) with
  | none => cases e <;> simp [he] at h
  | some m =>
    have hb : decide (m.vertex = v) :=
      List.find?_some (p := fun m : HistoryMark H.vertices => decide (m.vertex = v)) he
    have hv : m.vertex = v := of_decide_eq_true hb
    cases hm : m.rank with
    | some w => cases e <;> simp [he, hm] at h
    | none =>
      refine ⟨m, List.mem_of_find?_eq_some he, hm, hv, ?_⟩
      cases e <;> by_cases hn : m.name = 0 <;> simp [he, hm, hn] at h ⊢

set_option maxHeartbeats 800000 in
private theorem originalMarkedLevel {p q : Level} {H : HistoryTree 4}
    (hG : IsProtectedOriginal p q H.original)
    (hq : NamedOriginalFork H 0 [.advance])
    (hp : NamedOriginalFork H 1 [.advance, .left, .advance]) (hn : H.nextMark = 2)
    (M : HistoryMark H.vertices) (hM : M ∈ H.marks) :
    H.skeleton.level M.vertex = if M.name = 0 then q else p := by
  obtain ⟨hl, hG⟩ := hG
  have hr : fieldNodeDepth H.original.tree [.advance] = some 2 := by rw [hG]; rfl
  have hs : fieldNodeDepth H.original.tree [.advance,.left,.advance] = some 1 := by
    rw [hG]; rfl
  obtain ⟨Q, hQ, nQ, _, pQ⟩ := hq
  obtain ⟨P, hP, nP, _, pP⟩ := hp
  have hq' : H.skeleton.level Q.vertex = q := by
    have h := (H.contraction.location _ _ hr).2
    rw [pQ, hG] at h
    exact h
  have hp' : H.skeleton.level P.vertex = p := by
    have h := (H.contraction.location _ _ hs).2
    rw [pP, hG] at h
    exact h
  have hbelow := H.marksBelow M hM
  rw [hn] at hbelow
  by_cases hname : M.name = 0
  · have he := H.marksNamed M hM Q hQ (hname.trans nQ.symm)
    simpa only [he, nQ, ite_true] using hq'
  · have hname' : M.name = 1 := by omega
    have he := H.marksNamed M hM P hP (hname'.trans nP.symm)
    rw [he, nP]
    simpa only [Nat.one_ne_zero, ite_false] using hp'

set_option maxHeartbeats 1000000 in
private theorem selectedOrigin_mark {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice)
    (hu : ReservedMoveLegalV4 D A.val.base u) (v : A.val.SecondChoice u)
    (hv : ReservedMoveLegalV4 D (u.apply A.val.first).after v) :
    let X := A.val.summand u v
    ∀ (ab : Fin X.arity × Fin X.arity) (e : Bool),
      X.history.testedOrigin ab = (if e then .earlier else .later) →
        ∃ M ∈ A.val.base.marks, (M.name = 0 ↔ e = true) ∧
          (v.apply (A.val.second u)).keep.vertex ((u.apply A.val.first).keep.vertex M.vertex) =
            X.history.testedVertex ab := by
  dsimp only
  intro ab e he
  let V := v.apply (A.val.second u)
  have h : V.after.testedOrigin ab = (if e then .earlier else .later) := he
  obtain ⟨m, hm, hr, hx, hn⟩ := unranked_mark_of_origin V.after ab e h
  obtain ⟨m', hm', hn', hr', hv'⟩ :=
    unranked_mark_of_append (A.val.second u) (A.val.secondGeometry u) v hv m hm hr
  obtain ⟨M, hM, hN, _, hu'⟩ :=
    unranked_mark_of_append A.val.first A.val.firstGeometry u hu m' hm' hr'
  refine ⟨M, hM, by simpa only [hN, hn'] using hn, ?_⟩
  change _ = V.after.testedVertex ab
  rw [hu', hv', hx]

set_option maxHeartbeats 1000000 in
theorem selectedOrigin_meet
    (meets : SameOriginalTerminalStatement) {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice)
    (hu : ReservedMoveLegalV4 D A.val.base u) (v : A.val.SecondChoice u)
    (hv : ReservedMoveLegalV4 D (u.apply A.val.first).after v) :
    let X := A.val.summand u v
    ∀ (ab : Fin X.arity × Fin X.arity) (e : Bool),
      X.history.testedOrigin ab = (if e then .earlier else .later) →
        pairMeet X.history.original ab = if e then q else p := by
  dsimp only
  intro ab e he
  let V := v.apply (A.val.second u)
  obtain ⟨M, hM, hn, hm⟩ := selectedOrigin_mark A u hu v hv ab e he
  have ht : A.val.base.skeleton.level M.vertex = if M.name = 0 then q else p :=
    originalMarkedLevel A.property.1 A.property.2.1 A.property.2.2.1 A.property.2.2.2 M hM
  change _ = V.after.testedVertex ab at hm
  change pairMeet V.after.original ab = _
  rw [← (testedVertex_spec meets V.after ab).1, ← hm, keep_vertex_level, keep_vertex_level, ht]
  simp only [hn]

set_option maxHeartbeats 800000 in
private theorem markedFork_on_path {p q : Level} {H : HistoryTree 4}
    (hG : IsProtectedOriginal p q H.original)
    (hq : NamedOriginalFork H 0 [.advance])
    (hp : NamedOriginalFork H 1 [.advance, .left, .advance]) (hn : H.nextMark = 2)
    (M : HistoryMark H.vertices) (hM : M ∈ H.marks) :
    onAncestry H.skeleton M.vertex (H.skeleton.terminal (if M.name = 0 then 2 else 0)) := by
  obtain ⟨hl, hG⟩ := hG
  have ancestry {s t : List FieldStep} {j : Fin 4}
      (he : s ++ t = terminalNode H.original.tree (H.original.labels j))
      {B : HistoryMark H.vertices} (hb : H.contraction.point s = (B.vertex,H.skeleton.level B.vertex)) :
      onAncestry H.skeleton B.vertex (H.skeleton.terminal j) := by
    have h := contraction_prefix_ancestry H.contraction s t
      (he ▸ Marked.fieldNodeDepth_terminalNode H.original.tree (H.original.labels j))
    rw [he, H.contraction.terminals, hb] at h
    exact h
  by_cases he : M.name = 0
  · obtain ⟨Q, hQ, nQ, _, pQ⟩ := hq
    rw [ite_eq_left he, H.marksNamed M hM Q hQ (he.trans nQ.symm)]
    exact ancestry (s := [.advance]) (t := [.right,.left,.advance,.advance])
      (by rw [hG]; rfl) pQ
  · have hbelow := H.marksBelow M hM
    rw [hn] at hbelow
    have hname : M.name = 1 := by omega
    obtain ⟨P, hP, nP, _, pP⟩ := hp
    rw [ite_eq_right he, H.marksNamed M hM P hP (hname.trans nP.symm)]
    exact ancestry (s := [.advance,.left,.advance]) (t := [.left,.advance])
      (by rw [hG]; rfl) pP

set_option maxHeartbeats 1400000 in
theorem summand_origin_field (meets : SameOriginalTerminalStatement)
    (obs : ObservedAddressStatement) {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice)
    (hu : ReservedMoveLegalV4 D A.val.base u) (v : A.val.SecondChoice u)
    (hv : ReservedMoveLegalV4 D (u.apply A.val.first).after v)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    let X := A.val.summand u v
    let G := X.history.original
    ∀ (ab : Fin X.arity × Fin X.arity) (e : Bool),
      X.history.testedOrigin ab = (if e then .earlier else .later) →
      ∀ᵐ z ∂rawLaw R G.level G.tree,
        fieldAlong R G.level G.tree (G.labels ab.1) 0 z.2 (pairMeet G ab) =
          fieldAlong R G.level G.tree (G.labels (X.original (if e then 2 else 0))) 0 z.2
            (if e then q else p) := by
  dsimp only
  intro ab e he
  let X := A.val.summand u v
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  let j : Fin 4 := if e then 2 else 0
  obtain ⟨M, hM, hn, hm⟩ := selectedOrigin_mark A u hu v hv ab e he
  change _ = V.after.testedVertex ab at hm
  have hManc : onAncestry A.val.base.skeleton M.vertex (A.val.base.skeleton.terminal j) := by
    simpa only [hn, j] using
      markedFork_on_path A.property.1 A.property.2.1 A.property.2.2.1 A.property.2.2.2 M hM
  have hj : onAncestry V.after.skeleton (V.after.testedVertex ab)
      (V.after.skeleton.terminal (X.original j)) := by
    rw [← hm]
    exact keep_ancestor_terminal V.keep _ _ (keep_ancestor_terminal U.keep _ _ hManc)
  let i := V.after.testedVertex ab
  let addr := (i, V.after.skeleton.level i)
  have heq := (obs m V.arity R hR V.after addr (Or.inl rfl)).2
    ab.1 (X.original j) (testedVertex_spec meets V.after ab).2.1 hj
  have ht : pairMeet V.after.original ab = (if e then q else p) :=
    selectedOrigin_meet meets A u hu v hv ab e he
  have haddr : addr.2 = (if e then q else p) :=
    (testedVertex_spec meets V.after ab).1.trans ht
  rw [haddr] at heq
  change ∀ᵐ z ∂rawLaw R V.after.original.level V.after.original.tree, _
  rw [show pairMeet X.history.original ab = (if e then q else p) from ht]
  exact heq

private theorem measurable_retain_observations {m k n l : ℕ} (keep : Fin k → Fin n) :
    Measurable (fun z : ObservedTreeSample m n l =>
      (z.1, z.2.1 ∘ keep, z.2.2)) :=
  measurable_fst.prodMk ((Measurable.of_eval (fun j =>
    (measurable_pi_apply (keep j)).comp measurable_snd.fst)).prodMk measurable_snd.snd)

private theorem summand_retained_observations (prune : OldObservationLawStatement)
    {D : Trial} {k : ℕ} (A : ConnectedAppends D k) (u : A.FirstChoice)
    (v : A.SecondChoice u) {m l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (path : Fin l → Fin k) (mark : Fin l → Level) :
    let X := A.summand u v
    (observedTreeLaw R X.history.original (X.original ∘ path) mark).map
      (fun z => (z.1, z.2.1 ∘ X.original, z.2.2)) =
        observedTreeLaw R A.base.original path mark := by
  let U := u.apply A.first
  let V := v.apply (A.second u)
  let F := fun z : ObservedTreeSample m U.arity l =>
    (z.1, z.2.1 ∘ U.keep.spin, z.2.2)
  let G := fun z : ObservedTreeSample m V.arity l =>
    (z.1, z.2.1 ∘ V.keep.spin, z.2.2)
  change (observedTreeLaw R V.after.original (V.keep.spin ∘ (U.keep.spin ∘ path)) mark).map (F ∘ G) = _
  rw [← Measure.map_map (measurable_retain_observations U.keep.spin)
    (measurable_retain_observations V.keep.spin)]
  rw [prune m U.arity l R hR U.after V (U.keep.spin ∘ path) mark]
  exact prune m k l R hR A.base U path mark

def OriginalPrefixPairOnV6 {D : Trial} (p q : Level) (G : OriginalTree 4) : Prop :=
  let path : Fin 2 → Fin 4 := ![0, 2]
  let mark : Fin 2 → Level := ![p, q]
  (observedTreeLaw (physicalRow D) G path mark).map
      (fun y => (y.1, y.2.2 0, y.2.2 1)) =
    (physicalLaw D).map (fun y =>
      ((physicalLawForkEntrance D p y).1, (physicalLawForkEntrance D p y).2,
        (physicalLawForkEntrance D q y).2))

private theorem native_mark_fields {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice)
    (hu : ReservedMoveLegalV4 D A.val.base u) (v : A.val.SecondChoice u)
    (hv : ReservedMoveLegalV4 D (u.apply A.val.first).after v) (earlyFirst : Bool)
    (late : let X := A.val.summand u v
      X.history.testedOrigin (if earlyFirst then X.second else X.first) = .later) :
    let X := A.val.summand u v
    let G := X.history.original
    let ab := if earlyFirst then X.second else X.first
    ∀ᵐ z ∂rawLaw (physicalRow D) G.level G.tree,
      fieldAlong (physicalRow D) G.level G.tree (G.labels ab.1) 0 z.2 (pairMeet G ab) =
        fieldAlong (physicalRow D) G.level G.tree (G.labels (X.original 0)) 0 z.2 p := by
  exact summand_origin_field sameOriginalTerminal_of_contraction
    (observedAddress_of_sameOriginalTerminal sameOriginalTerminal_of_contraction) A u hu v hv
    (physicalRow D) (physicalSourceRow_admissible D) _ false late

theorem privateForkPrefixPairOnV6_of_original {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice)
    (hu : ReservedMoveLegalV4 D A.val.base u) (v : A.val.SecondChoice u)
    (hv : ReservedMoveLegalV4 D (u.apply A.val.first).after v) (earlyFirst : Bool)
    (late : let X := A.val.summand u v
      X.history.testedOrigin (if earlyFirst then X.second else X.first) = .later)
    (original : OriginalPrefixPairOnV6 (D := D) p q A.val.base.original) :
    PrivateForkPrefixPairOnV6 (D := D) (A.val.summand u v) p q (if earlyFirst then 2 else 1) := by
  let X := A.val.summand u v
  let G := X.history.original
  let R := physicalRow D
  let ab := if earlyFirst then X.second else X.first
  let slot : Fin 3 := if earlyFirst then 2 else 1
  let path : Fin 2 → Fin 4 := ![0,2]
  let mark : Fin 2 → Level := ![p,q]
  let project : ObservedTreeSample D.N X.arity 3 →
      Couplings D.N × (Fin D.N → ℝ) × (Fin D.N → ℝ) :=
    fun y => (y.1,y.2.2 slot,y.2.2 0)
  have hmProject : Measurable project := measurable_fst.prodMk
    (((measurable_pi_apply slot).comp measurable_snd.snd).prodMk
      ((measurable_pi_apply 0).comp measurable_snd.snd))
  let newPath : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original 2 else if i = 1 then X.first.1 else X.second.1
  let newMark : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet G (X.original 2, X.original 3)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let nativeRead {l : ℕ} (paths : Fin l → Fin X.arity) (marks : Fin l → Level)
      (y : RawSample D.N G.tree) : ObservedTreeSample D.N X.arity l :=
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun i => fieldAlong R G.level G.tree (G.labels (paths i)) 0 y.2 (marks i))
  have hmNative {l : ℕ} (paths : Fin l → Fin X.arity) (marks : Fin l → Level) :
      Measurable (nativeRead paths marks) := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (paths i)) (marks i)).comp
        (measurable_const.prodMk measurable_snd)
  let Pkeep : ObservedTreeSample D.N X.arity 2 → ObservedTreeSample D.N 4 2 :=
    fun y => (y.1, y.2.1 ∘ X.original,y.2.2)
  have hmKeep : Measurable Pkeep := measurable_retain_observations X.original
  let projectOld : ObservedTreeSample D.N 4 2 →
      Couplings D.N × (Fin D.N → ℝ) × (Fin D.N → ℝ) :=
    fun y => (y.1,y.2.2 0,y.2.2 1)
  have hmOld : Measurable projectOld := measurable_fst.prodMk
    (((measurable_pi_apply 0).comp measurable_snd.snd).prodMk
      ((measurable_pi_apply 1).comp measurable_snd.snd))
  have he := native_mark_fields A u hu v hv earlyFirst late
  have hp : newPath slot = ab.1 := by cases earlyFirst <;> rfl
  have hq : newMark slot = pairMeet G ab := by cases earlyFirst <;> rfl
  have h₀ : newMark 0 = q := protectedAppend_pairMeet A u v
  have hmap : (rawLaw R G.level G.tree).map (project ∘ nativeRead newPath newMark) =
      (rawLaw R G.level G.tree).map (projectOld ∘ Pkeep ∘ nativeRead (X.original ∘ path) mark) := by
    apply Measure.map_congr
    filter_upwards [he] with y hy
    change (y.1, fieldAlong R G.level G.tree (G.labels (newPath slot)) 0 y.2 (newMark slot),
        fieldAlong R G.level G.tree (G.labels (X.original 2)) 0 y.2 (newMark 0)) =
      (y.1, fieldAlong R G.level G.tree (G.labels (X.original 0)) 0 y.2 p,
        fieldAlong R G.level G.tree (G.labels (X.original 2)) 0 y.2 q)
    rw [hp, hq, hy, h₀]
  change (rawLaw R G.level G.tree).map (project ∘ nativeRead newPath newMark) =
    (rawLaw R G.level G.tree).map ((projectOld ∘ Pkeep) ∘ nativeRead (X.original ∘ path) mark) at hmap
  rw [← Measure.map_map hmProject (hmNative _ _),
    ← Measure.map_map (hmOld.comp hmKeep) (hmNative _ _),
    ← Measure.map_map hmOld hmKeep] at hmap
  change (physicalSummandLaw D X 2 3).map project =
    ((observedTreeLaw R G (X.original ∘ path) mark).map Pkeep).map projectOld at hmap
  rw [summand_retained_observations Marked.oldObservationLawV3 A.val u v R
    (physicalSourceRow_admissible D) path mark] at hmap
  exact hmap.trans original

end PrivateForkGeometry
end SKUpper
