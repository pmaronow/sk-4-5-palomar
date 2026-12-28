module
public import SKUpper.Statements.VI.ReservedExteriorAnalyticV4
public import SKUpper.Marked.ClusterExitGeometry
public import SKUpper.Marked.GenealogyAttach

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper
open FourPapersCommon Set

private theorem commonPath {d : ℕ} (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) :
    fieldNodeDepth T (commonFieldPath T a b) = some (observationCommonLevel T a b) ∧
      commonFieldPath T a b <+: terminalNode T a ∧ commonFieldPath T a b <+: terminalNode T b := by
  induction T with
  | leaf => simp [commonFieldPath, terminalNode, fieldNodeDepth, observationCommonLevel]
  | advance T ih =>
    simpa [fieldNodeDepth, commonFieldPath, terminalNode, List.cons_prefix_cons, observationCommonLevel] using ih a b
  | fork S T hs ht =>
    rcases a with a | a <;> rcases b with b | b
    · simpa [fieldNodeDepth, commonFieldPath, terminalNode, List.cons_prefix_cons, observationCommonLevel] using hs a b
    · simp [fieldNodeDepth, commonFieldPath, observationCommonLevel]
    · simp [fieldNodeDepth, commonFieldPath, observationCommonLevel]
    · simpa [fieldNodeDepth, commonFieldPath, terminalNode, List.cons_prefix_cons, observationCommonLevel] using ht a b

private theorem prefixAncestry {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) (suffix : List FieldStep) {d : ℕ}
    (hvalid : fieldNodeDepth G.tree (p ++ suffix) = some d) :
    onAncestry T (C.point p).1 (C.point (p ++ suffix)).1 := by
  have ascent (i : Fin (v+1)) (n : ℕ) : ascend T (T.parent i) n = ascend T i (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [ascend, ih]
  have climb : ∃ h, ascend T (C.point (p ++ suffix)).1 h = (C.point p).1 := by
    induction suffix using List.reverseRecOn generalizing d with
    | nil => exact ⟨0, by simp only [List.append_nil, ascend]⟩
    | append_singleton suffix s ih =>
      rw [← List.append_assoc] at hvalid ⊢
      obtain ⟨a, ha, _⟩ := Marked.fieldNodeDepth_prefix G.tree (p ++ suffix) [s] hvalid
      obtain ⟨h, hh⟩ := ih ha
      have edge := C.edge _ s a d ha hvalid
      split_ifs at edge
      · rw [edge]
        exact ⟨h, hh⟩
      · rcases edge.2 with same | ⟨_, _, hparent⟩
        · exact ⟨h, same ▸ hh⟩
        · exact ⟨h+1, (ascent _ h).symm.trans (hparent.symm ▸ hh)⟩
  obtain ⟨h, hh⟩ := climb
  by_cases hv : h ≤ v
  · exact ⟨h, hv, hh⟩
  have hi : (C.point (p ++ suffix)).1.val ≤ v := Nat.le_of_lt_succ (C.point _).1.isLt
  exact ⟨v, le_rfl, (MarkedSkeleton.ascend_eq_root T _ _ hi).trans
    ((MarkedSkeleton.ascend_eq_root T _ _ (hi.trans (Nat.le_of_lt (Nat.lt_of_not_ge hv)))).symm.trans hh)⟩

private theorem nativeCommonVertex (meets : SameOriginalTerminalStatement) {k : ℕ} (H : HistoryTree k) (a b : Fin k) :
    let path := commonFieldPath H.original.tree (H.original.labels a) (H.original.labels b)
    let x := H.contraction.point path
    pairMeet H.original (a,b) = H.skeleton.level x.1 := by
  dsimp only
  let C := H.contraction
  let path := commonFieldPath H.original.tree (H.original.labels a) (H.original.labels b)
  let x := C.point path
  obtain ⟨depth, ⟨sa, hsa⟩, ⟨sb, hsb⟩⟩ := commonPath H.original.tree (H.original.labels a) (H.original.labels b)
  have r := C.location _ _ depth
  change pairMeet H.original (a,b) = H.skeleton.level x.1
  have hlevel : x.2 = pairMeet H.original (a,b) := r.2
  have upper : x.2 ≤ H.skeleton.level x.1 := r.1.elim Eq.le (fun h => h.2.le)
  rw [← hlevel]
  apply le_antisymm upper
  have ha := prefixAncestry C path sa (hsa ▸ Marked.fieldNodeDepth_terminalNode _ (H.original.labels a))
  have hb := prefixAncestry C path sb (hsb ▸ Marked.fieldNodeDepth_terminalNode _ (H.original.labels b))
  change path ++ sa = _ at hsa
  change path ++ sb = _ at hsb
  rw [hsa, C.terminals a] at ha
  rw [hsb, C.terminals b] at hb
  rw [hlevel]
  have eq := meets _ _ H.skeleton H.original ⟨C⟩ a b
  change pairMeet H.original (a,b) = _ at eq
  rw [eq]
  unfold addressMeet
  split_ifs
  · rw [min_self]
    exact (H.skeleton.level x.1).property.2
  · exact (H.skeleton.level x.1).property.2
  · exact (H.skeleton.level x.1).property.2
  · let levels : Set ℝ := {r | ∃ i, onAncestry H.skeleton i (H.skeleton.terminal a) ∧
        onAncestry H.skeleton i (H.skeleton.terminal b) ∧ r = (H.skeleton.level i : ℝ)}
    have upperLevel : BddAbove levels := ⟨1, by rintro _ ⟨i, _, _, rfl⟩; exact (H.skeleton.level i).2.2⟩
    have point : (H.skeleton.level x.1 : ℝ) ∈ levels := ⟨x.1, ha, hb, rfl⟩
    have hm := monotone_projIcc (by norm_num : (0 : ℝ) ≤ 1) (le_csSup upperLevel point)
    simpa only [projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) (H.skeleton.level x.1).property] using hm

private theorem choiceMarkRank {v v' : ℕ} (n : ℕ) (i : Fin (v'+1)) (b : AddressChoice v)
    {M : HistoryMark v'} (h : M ∈ newChoiceMark n i b) : M.rank ≠ none := by
  rcases b with b | ⟨b, w⟩ <;> simp [newChoiceMark] at h
  rcases h with rfl
  simp

private theorem appendedNamedTime {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {extra : List (HistoryMark A.after.vertices)} (marks : AppendMarks A extra)
    (fresh : ∀ ⦃M⦄, M ∈ extra → M.rank ≠ none)
    {M : HistoryMark A.after.vertices} (hin : M ∈ A.after.marks) (hn : M.rank = none) :
    ∃ N ∈ H.marks, N.rank = none ∧ M.name = N.name ∧
      A.after.skeleton.level M.vertex = H.skeleton.level N.vertex := by
  rw [marks.2, List.mem_append] at hin
  rcases hin with h | h
  · obtain ⟨N, hN, rfl⟩ := List.mem_map.mp h
    refine ⟨N, hN, hn, rfl, ?_⟩
    have legal : legalAddress H.skeleton (N.vertex, H.skeleton.level N.vertex) := Or.inl rfl
    simpa only [A.keep.keep_vertex] using A.keep.same_time _ legal
  · exact (fresh h hn).elim

private theorem moveNamedTime {k : ℕ} {H : HistoryTree k} {D : Trial} (A : AddressedSource D H)
    (geo : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (hu : ReservedMoveLegalV4 D H u) {M : HistoryMark (u.apply A).after.vertices}
    (hM : M ∈ (u.apply A).after.marks) (hn : M.rank = none) :
    ∃ N ∈ H.marks, N.rank = none ∧ M.name = N.name ∧
      (u.apply A).after.skeleton.level M.vertex = H.skeleton.level N.vertex := by
  cases u with
  | oldPair i j h =>
    exact appendedNamedTime _ (geo.1 i j h).2.2.2 (by simp) hM hn
  | oldFresh i b =>
    obtain ⟨x, _, _, _, _, marks⟩ := geo.2.1 i b hu
    exact appendedNamedTime _ marks (fun {_} hx => choiceMarkRank _ _ _ hx) hM hn
  | separate b c =>
    obtain ⟨x, y, _, _, _, _, _, _, marks⟩ := geo.2.2.1 b c hu.1 hu.2
    refine appendedNamedTime _ marks ?_ hM hn
    intro M h
    exact (List.mem_append.mp h).elim (choiceMarkRank _ _ _) (choiceMarkRank _ _ _)
  | same b =>
    obtain ⟨x, _, _, _, _, _, marks⟩ := geo.2.2.2.1 b hu
    exact appendedNamedTime _ marks (fun {_} hx => choiceMarkRank _ _ _ hx) hM hn
  | branch b w =>
    obtain ⟨x, z, _, _, _, _, _, _, _, _, _, marks⟩ := geo.2.2.2.2.1 b w hu.1 hu.2.1 hu.2.2
    refine appendedNamedTime _ marks ?_ hM hn
    intro M h
    rcases List.mem_append.mp h with h | h
    · exact choiceMarkRank _ _ _ h
    · simp only [List.mem_singleton] at h
      simp [h]

private theorem originalNamedTime {H : HistoryTree 4} {p q : Level}
    (horiginal : IsProtectedOriginal p q H.original)
    (h₀ : NamedOriginalFork H 0 [.advance]) (h₁ : NamedOriginalFork H 1 [.advance, .left, .advance])
    (hNext : H.nextMark = 2) {N : HistoryMark H.vertices} (hN : N ∈ H.marks) :
    (N.name = 0 → H.skeleton.level N.vertex = q) ∧
      (N.name ≠ 0 → H.skeleton.level N.vertex = p) := by
  obtain ⟨hs, e⟩ := horiginal
  have d₀ : fieldNodeDepth H.original.tree [.advance] = some 2 := by rw [e]; rfl
  have d₁ : fieldNodeDepth H.original.tree [.advance, .left, .advance] = some 1 := by rw [e]; rfl
  have g₀ : H.original.level 2 = q := by rw [e]; rfl
  have g₁ : H.original.level 1 = p := by rw [e]; rfl
  obtain ⟨M₀, hM₀, n₀, _, point₀⟩ := h₀
  obtain ⟨M₁, hM₁, n₁, _, point₁⟩ := h₁
  constructor
  · intro hz
    have eq := H.marksNamed N hN M₀ hM₀ (hz.trans n₀.symm)
    rw [eq]
    simpa only [point₀, g₀] using (H.contraction.location _ _ d₀).2
  · intro hz
    have nb := H.marksBelow N hN
    have n : N.name = 1 := by omega
    have eq := H.marksNamed N hN M₁ hM₁ (n.trans n₁.symm)
    rw [eq]
    simpa only [point₁, g₁] using (H.contraction.location _ _ d₁).2

theorem reservedClassFourMarkedMeetV5 (meets : SameOriginalTerminalStatement)
    {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice)
    (hu : ReservedMoveLegalV4 D A.val.base u) (v : A.val.SecondChoice u)
    (hv : ReservedMoveLegalV4 D (u.apply A.val.first).after v)
    (ab : Fin (A.val.summand u v).arity × Fin (A.val.summand u v).arity) :
    let Y := A.val.summand u v
    (Y.history.testedOrigin ab = .earlier → pairMeet Y.history.original ab = q) ∧
      (Y.history.testedOrigin ab = .later → pairMeet Y.history.original ab = p) := by
  let Y := A.val.summand u v
  change (Y.history.testedOrigin ab = .earlier → pairMeet Y.history.original ab = q) ∧
    (Y.history.testedOrigin ab = .later → pairMeet Y.history.original ab = p)
  let H := Y.history
  let path := commonFieldPath H.original.tree (H.original.labels ab.1) (H.original.labels ab.2)
  let d := observationCommonLevel H.original.tree (H.original.labels ab.1) (H.original.labels ab.2)
  have marked {M : HistoryMark H.vertices} (hm : M ∈ H.marks) (hr : M.rank = none)
      (hvertex : H.testedVertex ab = M.vertex) :
      (M.name = 0 → pairMeet H.original ab = q) ∧
        (M.name ≠ 0 → pairMeet H.original ab = p) := by
    have hv' : (H.contraction.point path).1 = M.vertex := hvertex
    have hl : H.original.level d = H.skeleton.level M.vertex := by
      have h := nativeCommonVertex meets H ab.1 ab.2
      change H.original.level d = H.skeleton.level (H.contraction.point path).1 at h
      rwa [hv'] at h
    obtain ⟨N, hn, hrn, name, time⟩ := moveNamedTime (A.val.second u) (A.val.secondGeometry u) v hv hm hr
    obtain ⟨Q, hQ, _, name', time'⟩ := moveNamedTime A.val.first A.val.firstGeometry u hu hn hrn
    obtain ⟨eq, ear, lat, cnt⟩ := A.property
    have h := originalNamedTime eq ear lat cnt hQ
    change (M.name = 0 → H.original.level d = q) ∧ (M.name ≠ 0 → H.original.level d = p)
    change H.skeleton.level M.vertex = _ at time
    rw [hl, time, time', name, name']
    exact h
  change (H.testedOrigin ab = .earlier → pairMeet H.original ab = q) ∧
    (H.testedOrigin ab = .later → pairMeet H.original ab = p)
  unfold HistoryTree.testedOrigin
  dsimp only
  cases hF : H.marks.find? (fun M => decide (M.vertex = H.testedVertex ab)) with
  | none => simp
  | some M =>
    have h₁ : M ∈ H.marks := List.mem_of_find?_eq_some hF
    have htest : (fun m : HistoryMark H.vertices => decide (m.vertex = H.testedVertex ab)) M = true :=
      List.find?_some (p := fun m : HistoryMark H.vertices => decide (m.vertex = H.testedVertex ab))
        (a := M) hF
    have h₂ : M.vertex = H.testedVertex ab := of_decide_eq_true htest
    cases hr : M.rank with
    | some w => simp [hr]
    | none =>
      obtain ⟨hEarly, hLater⟩ := marked h₁ hr h₂.symm
      by_cases hname : M.name = 0 <;> simp [hr, hname, hEarly, hLater]

private theorem appendMeet (meets : SameOriginalTerminalStatement) {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H) (a b : Fin k) :
    pairMeet A.after.original (A.keep.spin a, A.keep.spin b) = pairMeet H.original (a,b) := by
  have hA := meets _ _ A.after.skeleton A.after.original
    ⟨A.after.contraction⟩ (A.keep.spin a) (A.keep.spin b)
  have hH := meets _ _ H.skeleton H.original ⟨H.contraction⟩ a b
  change pairMeet A.after.original (A.keep.spin a, A.keep.spin b) = _ at hA
  change pairMeet H.original (a,b) = _ at hH
  rw [hA, hH]
  have law (j : Fin k) : A.keep.point (H.skeleton.terminal j, 1) =
      (A.after.skeleton.terminal (A.keep.spin j), 1) := by
    have e := A.keep.keep_vertex (H.skeleton.terminal j)
    rwa [A.keep.terminals, H.skeleton.ends, A.after.skeleton.ends] at e
  have legal (j : Fin k) : legalAddress H.skeleton (H.skeleton.terminal j, 1) :=
    Or.inl (H.skeleton.ends j).symm
  simpa only [law] using A.keep.ancestry (H.skeleton.terminal a, 1) (H.skeleton.terminal b, 1)
    (legal a) (legal b)

theorem reservedClassFourOriginalMeetV5 (meets : SameOriginalTerminalStatement)
    {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u) :
    let Y := A.val.summand u v
    pairMeet Y.history.original (Y.original 0, Y.original 1) = p := by
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  change pairMeet V.after.original (V.keep.spin (U.keep.spin 0), V.keep.spin (U.keep.spin 1)) = p
  rw [appendMeet meets, appendMeet meets]
  obtain ⟨hs, eq⟩ := A.property.1
  rw [eq]
  rfl

end SKUpper
