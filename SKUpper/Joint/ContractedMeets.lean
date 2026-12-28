module
public import SKUpper.Marked.ClusterExitGeometry
public import SKUpper.Marked.GenealogyAttach

@[expose] public section
noncomputable section

open FourPapersCommon Set

namespace SKUpper

private theorem prependCommonPrefix (s : FieldStep) {p xs ys : List FieldStep}
    (hx : p <+: xs) (hy : p <+: ys)
    (hmax : ∀ q, q <+: xs → q <+: ys → q <+: p) :
    s :: p <+: s :: xs ∧ s :: p <+: s :: ys ∧
    ∀ q, q <+: s :: xs → q <+: s :: ys → q <+: s :: p := by
  refine ⟨List.cons_prefix_cons.mpr ⟨rfl, hx⟩,
    List.cons_prefix_cons.mpr ⟨rfl, hy⟩, ?_⟩
  intro q hqx hqy
  cases q with
  | nil => exact List.nil_prefix
  | cons head rest =>
    obtain ⟨rfl, hrest⟩ := List.cons_prefix_cons.mp hqx
    exact List.cons_prefix_cons.mpr ⟨rfl, hmax rest hrest (List.cons_prefix_cons.mp hqy).2⟩

private theorem commonNativePath {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) :
    ∃ p : List FieldStep,
      fieldNodeDepth T p = some (observationCommonLevel T a b) ∧
      p <+: terminalNode T a ∧ p <+: terminalNode T b ∧
      ∀ q, q <+: terminalNode T a → q <+: terminalNode T b → q <+: p := by
  induction T with
  | leaf =>
    exact ⟨[], rfl, List.nil_prefix, List.nil_prefix, fun _ h _ => h⟩
  | advance U ih =>
    obtain ⟨p, hp, hpa, hpb, hmax⟩ := ih a b
    exact ⟨.advance :: p, hp, prependCommonPrefix .advance hpa hpb hmax⟩
  | fork U V ihU ihV =>
    have different {s t : FieldStep} (hst : s ≠ t) {xs ys q : List FieldStep}
        (hx : q <+: s :: xs) (hy : q <+: t :: ys) : q <+: [] := by
      cases q with
      | nil => exact List.nil_prefix
      | cons head rest =>
        exact (hst ((List.cons_prefix_cons.mp hx).1.symm.trans (List.cons_prefix_cons.mp hy).1)).elim
    rcases a with a | a <;> rcases b with b | b
    · obtain ⟨p, hp, ha, hb, hmax⟩ := ihU a b
      exact ⟨.left :: p, hp, prependCommonPrefix .left ha hb hmax⟩
    · exact ⟨[], rfl, List.nil_prefix, List.nil_prefix, fun _ ha hb => different (by decide) ha hb⟩
    · exact ⟨[], rfl, List.nil_prefix, List.nil_prefix, fun _ ha hb => different (by decide) ha hb⟩
    · obtain ⟨p, hp, ha, hb, hmax⟩ := ihV a b
      exact ⟨.right :: p, hp, prependCommonPrefix .right ha hb hmax⟩

private theorem ascentFromParent {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (n : ℕ) :
    ascend T (T.parent i) n = ascend T i (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ascend, ih]

private theorem contractionIndexStep {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) (s : FieldStep) {a b : ℕ}
    (hp : fieldNodeDepth G.tree p = some a) (hq : fieldNodeDepth G.tree (p ++ [s]) = some b)
    (hne : (C.point (p ++ [s])).1 ≠ (C.point p).1) :
    (C.point p).2 = T.level (C.point p).1 ∧ T.parent (C.point (p ++ [s])).1 = (C.point p).1 := by
  have h := C.edge p s a b hp hq
  split_ifs at h
  · exact (hne (congrArg Prod.fst h)).elim
  · rcases h.2 with same | ⟨htop, _, hparent⟩
    · exact (hne same.symm).elim
    · exact ⟨htop, hparent⟩

private theorem contractionAncestry {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) (suffix : List FieldStep) {d : ℕ}
    (hvalid : fieldNodeDepth G.tree (p ++ suffix) = some d) :
    onAncestry T (C.point p).1 (C.point (p ++ suffix)).1 := by
  have climb : ∃ h, ascend T (C.point (p ++ suffix)).1 h = (C.point p).1 := by
    induction suffix using List.reverseRecOn generalizing d with
    | nil => exact ⟨0, by simp only [List.append_nil, ascend]⟩
    | append_singleton suffix s ih =>
      rw [← List.append_assoc] at hvalid ⊢
      obtain ⟨a, ha, _⟩ := Marked.fieldNodeDepth_prefix G.tree (p ++ suffix) [s] hvalid
      obtain ⟨h, hh⟩ := ih ha
      by_cases heq : (C.point ((p ++ suffix) ++ [s])).1 = (C.point (p ++ suffix)).1
      · exact ⟨h, heq.symm ▸ hh⟩
      · have hpar := (contractionIndexStep C (p ++ suffix) s ha hvalid heq).2
        exact ⟨h+1, (ascentFromParent T _ h).symm.trans (hpar.symm ▸ hh)⟩
  obtain ⟨h, hh⟩ := climb
  by_cases hv : h ≤ v
  · exact ⟨h, hv, hh⟩
  have hi : (C.point (p ++ suffix)).1.val ≤ v := Nat.le_of_lt_succ (C.point _).1.isLt
  exact ⟨v, le_rfl, (MarkedSkeleton.ascend_eq_root T _ _ hi).trans
    ((MarkedSkeleton.ascend_eq_root T _ _ (hi.trans (Nat.le_of_lt (Nat.lt_of_not_ge hv)))).symm.trans hh)⟩

private theorem contractionParentPrefix {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) {d : ℕ}
    (hp : fieldNodeDepth G.tree p = some d) :
    ∃ q j, q <+: p ∧ fieldNodeDepth G.tree q = some j ∧
      C.point q = (T.parent (C.point p).1, T.level (T.parent (C.point p).1)) := by
  induction p using List.reverseRecOn generalizing d with
  | nil =>
    have depthAtRoot {n : ℕ} (tree : FiniteTerminalGenealogy n) :
        fieldNodeDepth tree [] = some n := by cases tree <;> rfl
    exact ⟨[], G.depth, List.nil_prefix, depthAtRoot G.tree, by rw [C.root, T.rootParent, T.rootLevel]⟩
  | append_singleton p s ih =>
    obtain ⟨a, ha, _⟩ := Marked.fieldNodeDepth_prefix G.tree p [s] hp
    by_cases heq : (C.point (p ++ [s])).1 = (C.point p).1
    · obtain ⟨q, j, hpre, hq, hpoint⟩ := ih ha
      exact ⟨q, j, hpre.trans (List.prefix_append _ _), hq, by rw [heq]; exact hpoint⟩
    · obtain ⟨htop, hpar⟩ := contractionIndexStep C p s ha hp heq
      exact ⟨p, a, List.prefix_append _ _, ha, by rw [hpar]; exact Prod.ext rfl htop⟩

private theorem contractedVertexPrefix {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (i : Fin k) (a : Fin (v+1)) (ha : onAncestry T a (T.terminal i)) :
    ∃ p j, p <+: terminalNode G.tree (G.labels i) ∧ fieldNodeDepth G.tree p = some j ∧
      C.point p = (a, T.level a) := by
  obtain ⟨h, hv, rh⟩ := ha
  rw [← rh]
  clear rh a hv
  induction h with
  | zero =>
    refine ⟨_, 0, List.prefix_refl _, Marked.fieldNodeDepth_terminalNode _ _, ?_⟩
    rw [C.terminals, ascend, T.ends]
  | succ h ih =>
    obtain ⟨p, j, hpre, hp, hpoint⟩ := ih
    obtain ⟨q, d, hqpre, hq, hqpoint⟩ := contractionParentPrefix C p hp
    exact ⟨q, d, hqpre.trans hpre, hq, by simpa only [hpoint, ascend] using hqpoint⟩

private theorem nativePrefixLevel {k : ℕ} (G : OriginalTree k) {p q : List FieldStep} {a b : ℕ}
    (hp : fieldNodeDepth G.tree p = some a) (hq : fieldNodeDepth G.tree q = some b)
    (hpre : p <+: q) : G.level a ≤ G.level b := by
  obtain ⟨suffix, rfl⟩ := hpre
  obtain ⟨d, hd, hba⟩ := Marked.fieldNodeDepth_prefix G.tree p suffix hq
  have hda := Option.some.inj (hd.symm.trans hp)
  exact G.schedule.1 (hda ▸ hba)

theorem sameOriginalTerminal_of_contraction : SameOriginalTerminalStatement := by
  intro v k T G hOriginal i j
  obtain ⟨C⟩ := hOriginal
  let d := observationCommonLevel G.tree (G.labels i) (G.labels j)
  obtain ⟨p, hp, hpi, hpj, hLast⟩ := commonNativePath G.tree (G.labels i) (G.labels j)
  change fieldNodeDepth G.tree p = some d at hp
  have ancestorLevel_le_nativeMeet (a : Fin (v+1)) (hi : onAncestry T a (T.terminal i))
      (hj : onAncestry T a (T.terminal j)) : T.level a ≤ G.level d := by
    obtain ⟨u, du, hui, hu, huC⟩ := contractedVertexPrefix C i a hi
    obtain ⟨w, dw, hwj, hw, hwC⟩ := contractedVertexPrefix C j a hj
    obtain ⟨q, s, t, e, hqu, hqw, hq, hEqual, _⟩ := C.zeroOnly u w du dw hu hw (huC.trans hwC.symm)
    have hlevel : G.level e = T.level a :=
      hEqual.trans ((C.location u du hu).2.symm.trans (congrArg Prod.snd huC))
    rw [← hlevel]
    exact nativePrefixLevel G hq hp (hLast q (List.IsPrefix.trans ⟨s, hqu.symm⟩ hui)
      (List.IsPrefix.trans ⟨t, hqw.symm⟩ hwj))
  have ascendSelf (a : Fin (v+1)) : onAncestry T a a := ⟨0, Nat.zero_le _, rfl⟩
  have meetPoint_ancestor (l : Fin k) (hl : p <+: terminalNode G.tree (G.labels l)) :
      onAncestry T (C.point p).1 (T.terminal l) := by
    obtain ⟨s, hs⟩ := hl
    have hvalid := Marked.fieldNodeDepth_terminalNode G.tree (G.labels l)
    have hancestry := contractionAncestry C p s (hs.symm ▸ hvalid)
    rwa [hs, C.terminals] at hancestry
  have levelBound : G.level d ≤ T.level (C.point p).1 := by
    rw [← (C.location p d hp).2]
    exact (C.location p d hp).1.elim Eq.le (fun h => h.2.le)
  have terminalLevel (a : Fin k) (hi : onAncestry T (T.terminal a) (T.terminal i))
      (hj : onAncestry T (T.terminal a) (T.terminal j)) : G.level d = 1 := by
    have h := ancestorLevel_le_nativeMeet (T.terminal a) hi hj
    rw [T.ends] at h
    exact le_antisymm (G.level d).property.2 h
  change G.level d = addressMeet T (T.terminal i, 1) (T.terminal j, 1)
  by_cases heq : T.terminal i = T.terminal j
  · simpa only [addressMeet, heq, ite_true, min_self] using
      terminalLevel i (ascendSelf _) (heq.symm ▸ ascendSelf (T.terminal j))
  by_cases hij : onAncestry T (T.terminal i) (T.terminal j)
  · simpa only [addressMeet, heq, hij, ite_false, ite_true] using
      terminalLevel i (ascendSelf _) hij
  by_cases hji : onAncestry T (T.terminal j) (T.terminal i)
  · simpa only [addressMeet, heq, hij, hji, ite_false, ite_true] using
      terminalLevel j hji (ascendSelf _)
  let levels : Set ℝ := {r | ∃ a, onAncestry T a (T.terminal i) ∧ onAncestry T a (T.terminal j) ∧
    r = (T.level a : ℝ)}
  have hwitness : (T.level (C.point p).1 : ℝ) ∈ levels := ⟨_, meetPoint_ancestor i hpi, meetPoint_ancestor j hpj, rfl⟩
  have hub : ∀ r ∈ levels, r ≤ (G.level d : ℝ) := by
    rintro r ⟨a, hi, hj, rfl⟩
    exact ancestorLevel_le_nativeMeet a hi hj
  have hBounds : BddAbove levels := ⟨(G.level d : ℝ), hub⟩
  have hsup : sSup levels = (G.level d : ℝ) :=
    le_antisymm (csSup_le ⟨_, hwitness⟩ hub)
      ((show (G.level d : ℝ) ≤ T.level (C.point p).1 from levelBound).trans
        (le_csSup hBounds hwitness))
  simp only [addressMeet, heq, hij, hji, ite_false]
  change G.level d = projIcc 0 1 _ (sSup levels)
  rw [hsup, projIcc_of_mem _ (G.level d).property]

end SKUpper
