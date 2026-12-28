module
public import SKUpper.Definitions.Addresses
public import SKUpper.Definitions.Grafts
public import SKUpper.Statements.III.TaggedCumulantSumsParts
public import SKUpper.Statements.I.HardTrialGeometry
public import SKUpper.Statements.I.MiddleTrialConstruction

noncomputable section
open MeasureTheory Set Filter FourPapersCommon
open scoped BigOperators ENNReal Classical
namespace SKUpper

private theorem tagged_trial_freeLawDensity
    (hhard : HardTrialGeometryStatement)
    (hmiddle : MiddleTrialConstructionStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (htag : tag ≠ TrialClass.ordinary) (hsec : SectionFive D K tag) :
    FreeLawDensity D (2 * (1 - D.s) / rampWeight D.N) := by
  rcases hsec with ⟨hβ, hN, hcase⟩
  cases tag with
  | ordinary => exact False.elim (htag rfl)
  | hard =>
      rcases hcase with ⟨hstanding, hρ, ⟨μ, hagainst⟩⟩
      have hwindow : HardWindow D K := ⟨hstanding, hagainst.1, hρ⟩
      exact hhard.1 D K μ hβ hwindow hagainst
  | middle =>
      rcases hcase with ⟨hstanding, hρ, ⟨hs, μ, hordinary, hpenalized⟩⟩
      have hwindow : MiddleWindow D K := ⟨hstanding, hs, hρ⟩
      rcases hmiddle.1.2.2 D K μ hβ hwindow hordinary hpenalized with
        ⟨_, hdensity, _⟩
      exact hdensity

private theorem tagged_trial_free_atom_zero
    (hhard : HardTrialGeometryStatement)
    (hmiddle : MiddleTrialConstructionStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (htag : tag ≠ TrialClass.ordinary) (hsec : SectionFive D K tag)
    (r : Level) : (freeMeasure D).real {r} = 0 := by
  have hdensity := tagged_trial_freeLawDensity hhard hmiddle D K tag htag hsec
  change ENNReal.toReal ((freeMeasure D) {r}) = 0
  rw [hdensity.2.1 r]
  simp

section Skeleton

variable {v k : ℕ} (T : MarkedSkeleton v k)

private theorem asc_root (i : Fin (v + 1)) (n : ℕ) (hn : i.val ≤ n) :
    ascend T i n = 0 := by
  suffices h : ∀ n : ℕ, (ascend T i n).val ≤ i.val - n by
    exact Fin.ext (Nat.eq_zero_of_le_zero ((h n).trans (by omega)))
  intro n
  induction n with
  | zero => simp [ascend]
  | succ n ih =>
    rw [ascend]
    by_cases hi : ascend T i n = 0
    · rw [hi, T.rootParent]
      exact Nat.zero_le _
    · have := (T.parentEarlier _ hi).1
      change (T.parent (ascend T i n)).val < (ascend T i n).val at this
      omega

private theorem ancestry_iff (a i : Fin (v + 1)) :
    onAncestry T a i ↔ ∃ n, ascend T i n = a := by
  refine ⟨fun ⟨n, _, h⟩ => ⟨n,h⟩, ?_⟩
  rintro ⟨n, hn⟩
  by_cases h : n ≤ v
  · exact ⟨n, h, hn⟩
  · have hi := i.isLt
    exact ⟨v, le_rfl, (asc_root T i v (by omega)).trans
      ((asc_root T i n (by omega)).symm.trans hn)⟩

private theorem asc_add (i : Fin (v + 1)) (m n : ℕ) :
    ascend T i (m + n) = ascend T (ascend T i m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T.parent (ascend T i (m + n)) = T.parent (ascend T (ascend T i m) n)
    exact congrArg T.parent ih

private theorem anc_refl (i : Fin (v + 1)) : onAncestry T i i :=
  ⟨0, Nat.zero_le _, rfl⟩

private theorem anc_root (i : Fin (v + 1)) : onAncestry T 0 i :=
  ⟨v, le_rfl, asc_root T i v (by have := i.isLt; omega)⟩

private theorem anc_parent (i : Fin (v + 1)) : onAncestry T (T.parent i) i :=
  (ancestry_iff T _ _).2 ⟨1, rfl⟩

private theorem anc_trans {a b c : Fin (v + 1)} (hab : onAncestry T a b)
    (hbc : onAncestry T b c) : onAncestry T a c := by
  obtain ⟨m, hm⟩ := (ancestry_iff T _ _).1 hbc
  obtain ⟨n, hn⟩ := (ancestry_iff T _ _).1 hab
  exact (ancestry_iff T _ _).2 ⟨m + n, by rw [asc_add, hm, hn]⟩

private theorem anc_step {a b : Fin (v + 1)} (hab : onAncestry T a b) :
    a = b ∨ onAncestry T a (T.parent b) := by
  obtain ⟨n, hn⟩ := (ancestry_iff T _ _).1 hab
  cases n with
  | zero => exact Or.inl hn.symm
  | succ n =>
    right
    apply (ancestry_iff T _ _).2
    exact ⟨n, (asc_add T b 1 n).symm.trans
      ((congrArg (ascend T b) (Nat.add_comm 1 n)).trans hn)⟩

private theorem anc_levels {a b : Fin (v + 1)} (hab : onAncestry T a b) :
    T.level a ≤ T.level b := by
  obtain ⟨n, he⟩ := (ancestry_iff T _ _).1 hab
  subst a
  clear hab
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [ascend]
    by_cases h : ascend T b n = 0
    · simpa only [h, T.rootParent] using ih
    · exact (T.parentEarlier _ h).2.le.trans ih

private theorem anc_lt {a b : Fin (v + 1)} (hab : onAncestry T a b) (hne : a ≠ b) :
    T.level a < T.level b := by
  have hbp : b ≠ 0 := by
    intro hb
    subst b
    obtain ⟨n, hn⟩ := (ancestry_iff T _ _).1 hab
    exact hne (hn.symm.trans (asc_root T 0 n (Nat.zero_le n)))
  exact (anc_levels T ((anc_step T hab).resolve_left hne)).trans_lt
    (T.parentEarlier _ hbp).2

private theorem anc_linear {a b t : Fin (v + 1)} (ha : onAncestry T a t)
    (hb : onAncestry T b t) : onAncestry T a b ∨ onAncestry T b a := by
  obtain ⟨m, rfl⟩ := (ancestry_iff T _ _).1 ha
  obtain ⟨n, rfl⟩ := (ancestry_iff T _ _).1 hb
  rcases le_total m n with h | h
  · right
    exact (ancestry_iff T _ _).2 ⟨n - m, by rw [← asc_add, Nat.add_sub_of_le h]⟩
  · left
    exact (ancestry_iff T _ _).2 ⟨m - n, by rw [← asc_add, Nat.add_sub_of_le h]⟩

private def children (q : Fin (v + 1)) : Finset (Fin (v + 1)) :=
  Finset.univ.filter fun j => j ≠ 0 ∧ T.parent j = q

private theorem child_spec {q j : Fin (v + 1)} :
    j ∈ children T q ↔ j ≠ 0 ∧ T.parent j = q := by
  simp [children]

private theorem child_anc {q j : Fin (v + 1)} (hj : j ∈ children T q) :
    onAncestry T q j := by
  rw [← ((child_spec T).1 hj).2]
  exact anc_parent T j

private theorem child_lt {q j : Fin (v + 1)} (hj : j ∈ children T q) :
    T.level q < T.level j := by
  obtain ⟨hj0,hp⟩ := (child_spec T).1 hj
  simpa only [hp] using (T.parentEarlier j hj0).2

private theorem child_unique {q i j a : Fin (v + 1)} (hi : i ∈ children T q)
    (hj : j ∈ children T q) (hia : onAncestry T i a) (hja : onAncestry T j a) :
    i = j := by
  by_contra h
  rcases anc_linear T hia hja with h₁ | h₂
  · have hle := anc_levels T ((anc_step T h₁).resolve_left h)
    rw [((child_spec T).1 hj).2] at hle
    exact (child_lt T hi).not_ge hle
  · have hle := anc_levels T ((anc_step T h₂).resolve_left (Ne.symm h))
    rw [((child_spec T).1 hi).2] at hle
    exact (child_lt T hj).not_ge hle

private theorem anc_child {q a : Fin (v + 1)} (hqa : onAncestry T q a) (hne : q ≠ a) :
    ∃ j ∈ children T q, onAncestry T j a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have ha0 : a ≠ 0 := by
      rintro rfl
      have h := anc_lt T hqa hne
      rw [T.rootLevel] at h
      exact (not_lt_of_ge (T.level q).property.1) h
    by_cases hpa : T.parent a = q
    · exact ⟨a, (child_spec T).2 ⟨ha0, hpa⟩, anc_refl T a⟩
    · obtain ⟨j, hj, hja⟩ := ih _ (T.parentEarlier a ha0).1
        ((anc_step T hqa).resolve_left hne) (Ne.symm hpa)
      exact ⟨j, hj, anc_trans T hja (anc_parent T a)⟩

private def atVertex (q : Fin (v + 1)) : TreeAddress v := (q, T.level q)

private def through (q : Fin (v + 1)) (a : TreeAddress v) : Prop :=
  onAncestry T q a.1 ∧ T.level q ≤ a.2

private theorem vertex_legal (q : Fin (v + 1)) : legalAddress T (atVertex T q) :=
  Or.inl rfl

private theorem addr_le {a : TreeAddress v} (ha : legalAddress T a) : a.2 ≤ T.level a.1 :=
  ha.elim le_of_eq (fun h => h.2.le)

private theorem proper_ancestor_lt_addr {q : Fin (v + 1)} {a : TreeAddress v}
    (ha : legalAddress T a) (hq : onAncestry T q a.1) (hne : q ≠ a.1) :
    T.level q < a.2 := by
  rcases ha with h | h
  · rw [h]
    exact anc_lt T hq hne
  · exact (anc_levels T ((anc_step T hq).resolve_left hne)).trans_lt h.1

private theorem through_vertex {q i : Fin (v + 1)} :
    through T q (atVertex T i) ↔ onAncestry T q i :=
  ⟨And.left, fun h => ⟨h, anc_levels T h⟩⟩

private theorem through_eq {q : Fin (v + 1)} {a : TreeAddress v}
    (ha : legalAddress T a) (hq : through T q a) (he : a.2 = T.level q) :
    a = atVertex T q := by
  have h : q = a.1 := by
    by_contra h
    exact (proper_ancestor_lt_addr T ha hq.1 h).ne he.symm
  exact Prod.ext h.symm he

private theorem through_child {q j : Fin (v + 1)} {a : TreeAddress v}
    (ha : legalAddress T a) (hj : j ∈ children T q) (hja : onAncestry T j a.1) :
    through T q a ∧ T.level q < a.2 := by
  have h := anc_trans T (child_anc T hj) hja
  have hn : q ≠ a.1 := ((child_lt T hj).trans_le (anc_levels T hja)).ne ∘ congrArg T.level
  have hlt := proper_ancestor_lt_addr T ha h hn
  exact ⟨⟨h, hlt.le⟩, hlt⟩

private theorem through_split {q : Fin (v + 1)} {a : TreeAddress v}
    (ha : legalAddress T a) (hq : through T q a) :
    a = atVertex T q ∨ ∃ j ∈ children T q, onAncestry T j a.1 := by
  by_cases h : q = a.1
  · left
    exact through_eq T ha hq (le_antisymm (h ▸ addr_le T ha) hq.2)
  · exact Or.inr (anc_child T hq.1 h)

private theorem through_step {q : Fin (v + 1)} {a b : TreeAddress v}
    (ha : legalAddress T a) (hb : legalAddress T b)
    (h : samePositiveSegment T a b) :
    (through T q a → through T q b) ∧
      (through T q b → through T q a ∨ b = atVertex T q) := by
  obtain ⟨hab, he | ⟨hat, hb0, hp⟩⟩ := h
  · constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨he ▸ h₁, h₂.trans hab.le⟩
    · intro hq
      by_cases h : q = b.1
      · exact Or.inr (through_eq T hb hq (le_antisymm (h ▸ addr_le T hb) hq.2))
      · have hh := he.symm ▸ hq.1
        exact Or.inl ⟨hh, (proper_ancestor_lt_addr T ha hh (he.symm ▸ h)).le⟩
  · constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨anc_trans T (hp.symm ▸ h₁) (anc_parent T _), h₂.trans hab.le⟩
    · intro hq
      rcases anc_step T hq.1 with h | h
      · exact Or.inr (through_eq T hb hq (le_antisymm (h ▸ addr_le T hb) hq.2))
      · have hh := hp ▸ h
        exact Or.inl ⟨hh, hat ▸ anc_levels T hh⟩

private def commonLevels (i j : Fin (v + 1)) : Set ℝ :=
  {r | ∃ q, onAncestry T q i ∧ onAncestry T q j ∧ r = (T.level q : ℝ)}

private theorem common_nonempty (i j : Fin (v + 1)) : (commonLevels T i j).Nonempty :=
  ⟨0, 0, anc_root T i, anc_root T j, by simp [T.rootLevel]⟩

private theorem common_bdd (i j : Fin (v + 1)) : BddAbove (commonLevels T i j) := by
  refine ⟨1, ?_⟩
  rintro r ⟨q, _, _, rfl⟩
  exact (T.level q).property.2

private theorem meet_incomparable (a b : TreeAddress v)
    (hab : ¬onAncestry T a.1 b.1) (hba : ¬onAncestry T b.1 a.1) :
    (addressMeet T a b : ℝ) = sSup (commonLevels T a.1 b.1) := by
  have he : a.1 ≠ b.1 := fun e => hab (e ▸ anc_refl T a.1)
  simp only [addressMeet, he, hab, hba, ite_false]
  change (projIcc (0 : ℝ) 1 (by norm_num) (sSup (commonLevels T a.1 b.1)) : ℝ) = _
  have h0 : (0 : ℝ) ∈ commonLevels T a.1 b.1 :=
    ⟨0, anc_root T _, anc_root T _, by simp [T.rootLevel]⟩
  exact congrArg Subtype.val (projIcc_of_mem (h := by norm_num)
    ⟨le_csSup (common_bdd T _ _) h0, csSup_le (common_nonempty T _ _)
      (by rintro r ⟨i, _, _, rfl⟩; exact (T.level i).property.2)⟩)

private theorem meet_vertex (q : Fin (v + 1)) {a : TreeAddress v} (ha : legalAddress T a) :
    addressMeet T (atVertex T q) a = T.level q ↔ through T q a := by
  by_cases he : q = a.1
  · change (if q = a.1 then min (T.level q) a.2 else _) = _ ↔ _
    simp only [he, ite_true, min_eq_right (addr_le T ha), through, anc_refl, true_and]
    exact ⟨fun h => h.ge, fun h => le_antisymm (addr_le T ha) h⟩
  by_cases hab : onAncestry T q a.1
  · exact iff_of_true (by simp [addressMeet, atVertex, he, hab])
      ⟨hab, (proper_ancestor_lt_addr T ha hab he).le⟩
  have nh : ¬ through T q a := fun h => hab h.1
  by_cases hba : onAncestry T a.1 q
  · have hlt := (addr_le T ha).trans_lt (anc_lt T hba (Ne.symm he))
    exact iff_of_false (by simpa [addressMeet, atVertex, he, hab, hba] using hlt.ne) nh
  apply iff_of_false _ nh
  have hq0 : q ≠ 0 := fun h => hab (h ▸ anc_root T a.1)
  have hlt : (T.level (T.parent q) : ℝ) < T.level q := (T.parentEarlier q hq0).2
  have hl : (addressMeet T (atVertex T q) a : ℝ) ≤ T.level (T.parent q) := by
    rw [meet_incomparable T _ _ hab hba]
    apply csSup_le (common_nonempty T _ _)
    rintro r ⟨u, huq, hua, rfl⟩
    have hu : u ≠ q := fun h => hab (h ▸ hua)
    exact anc_levels T ((anc_step T huq).resolve_left hu)
  exact fun h => ((hl.trans_lt hlt).ne (congrArg Subtype.val h))

private theorem meet_gt (q : Fin (v + 1)) {a b : TreeAddress v}
    (ha : legalAddress T a) (hb : legalAddress T b)
    (hqa : through T q a) (hqb : through T q b) :
    T.level q < addressMeet T a b ↔
      ∃ j ∈ children T q, onAncestry T j a.1 ∧ onAncestry T j b.1 := by
  constructor
  · intro hm
    by_cases he : a.1 = b.1
    · have hh : T.level q < a.2 := by
        simp [addressMeet, he, lt_min_iff] at hm
        exact hm.1
      obtain ⟨j, hj, hja⟩ := anc_child T hqa.1
        (fun e => hh.not_ge (e ▸ addr_le T ha))
      exact ⟨j, hj, hja, he ▸ hja⟩
    by_cases hab : onAncestry T a.1 b.1
    · have hh : T.level q < a.2 := by simpa [addressMeet, he, hab] using hm
      obtain ⟨j, hj, hja⟩ := anc_child T hqa.1
        (fun e => hh.not_ge (e ▸ addr_le T ha))
      exact ⟨j, hj, hja, anc_trans T hja hab⟩
    by_cases hba : onAncestry T b.1 a.1
    · have hh : T.level q < b.2 := by simpa [addressMeet, he, hab, hba] using hm
      obtain ⟨j, hj, hjb⟩ := anc_child T hqb.1
        (fun e => hh.not_ge (e ▸ addr_le T hb))
      exact ⟨j, hj, anc_trans T hjb hba, hjb⟩
    by_contra hn
    change (T.level q : ℝ) < (addressMeet T a b : ℝ) at hm
    rw [meet_incomparable T _ _ hab hba] at hm
    apply hm.not_ge
    apply csSup_le (common_nonempty T _ _)
    rintro r ⟨u, hua, hub, rfl⟩
    rcases anc_linear T hqa.1 hua with hqu | huq
    · by_cases h : q = u
      · exact le_of_eq (congrArg (fun i => (T.level i : ℝ)) h.symm)
      · obtain ⟨j, hj, hju⟩ := anc_child T hqu h
        exact (hn ⟨j, hj, anc_trans T hju hua, anc_trans T hju hub⟩).elim
    · exact anc_levels T huq
  · rintro ⟨j, hj, hja, hjb⟩
    by_cases he : a.1 = b.1
    · simp [addressMeet, he, (through_child T ha hj hja).2, (through_child T hb hj hjb).2]
    by_cases hab : onAncestry T a.1 b.1
    · simpa [addressMeet, he, hab] using (through_child T ha hj hja).2
    by_cases hba : onAncestry T b.1 a.1
    · simpa [addressMeet, he, hab, hba] using (through_child T hb hj hjb).2
    change (T.level q : ℝ) < (addressMeet T a b : ℝ)
    rw [meet_incomparable T _ _ hab hba]
    have hmem : (T.level j : ℝ) ∈ commonLevels T a.1 b.1 := ⟨j, hja, hjb, rfl⟩
    exact lt_of_lt_of_le (child_lt T hj) (le_csSup (common_bdd T _ _) hmem)

end Skeleton

section Native

private theorem valid_prefix {n : ℕ} (U : FiniteTerminalGenealogy n) (p s : List FieldStep)
    {d : ℕ} (h : fieldNodeDepth U (p ++ s) = some d) :
    ∃ j, fieldNodeDepth U p = some j := by
  induction U generalizing p with
  | leaf =>
    cases p with
    | nil => exact ⟨0, rfl⟩
    | cons x p => cases x <;> simp [fieldNodeDepth] at h
  | @advance j U ih =>
    cases p with
    | nil => exact ⟨j + 1, rfl⟩
    | cons x p =>
      cases x <;> simp only [List.cons_append, fieldNodeDepth, reduceCtorEq] at h ⊢
      exact ih p h
  | @fork j U V ihU ihV =>
    cases p with
    | nil => exact ⟨j, rfl⟩
    | cons x p =>
      cases x <;> simp only [List.cons_append, fieldNodeDepth, reduceCtorEq] at h ⊢
      · exact ihU p h
      · exact ihV p h

private theorem valid_terminal {n : ℕ} (U : FiniteTerminalGenealogy n) (a : SpinAddress U) :
    fieldNodeDepth U (terminalNode U a) = some 0 := by
  induction U with
  | leaf => rfl
  | advance U ih => simpa [terminalNode, fieldNodeDepth] using ih a
  | fork U V ihU ihV =>
    rcases a with a | a
    · simpa [terminalNode, fieldNodeDepth] using ihU a
    · simpa [terminalNode, fieldNodeDepth] using ihV a

private theorem native_common {n : ℕ} (U : FiniteTerminalGenealogy n) (a b : SpinAddress U) :
    fieldNodeDepth U (commonFieldPath U a b) = some (observationCommonLevel U a b) ∧
      ∀ p : List FieldStep, p <+: commonFieldPath U a b ↔
        p <+: terminalNode U a ∧ p <+: terminalNode U b := by
  induction U with
  | leaf => simp [commonFieldPath, terminalNode, fieldNodeDepth, observationCommonLevel]
  | advance U ih =>
    obtain ⟨hd, hp⟩ := ih a b
    refine ⟨by simpa [commonFieldPath, fieldNodeDepth, observationCommonLevel] using hd, ?_⟩
    rintro (_ | ⟨x, p⟩)
    · simp
    · simp [commonFieldPath, terminalNode, List.cons_prefix_cons, hp, and_assoc, and_left_comm]
  | fork U V ihU ihV =>
    rcases a with a | a <;> rcases b with b | b
    · obtain ⟨hd, hp⟩ := ihU a b
      refine ⟨by simpa [commonFieldPath, fieldNodeDepth, observationCommonLevel] using hd, ?_⟩
      rintro (_ | ⟨x, p⟩)
      · simp
      · simp [commonFieldPath, terminalNode, List.cons_prefix_cons, hp, and_assoc, and_left_comm]
    · refine ⟨rfl, ?_⟩
      rintro (_ | ⟨x, p⟩)
      · simp
      · cases x <;> simp [commonFieldPath, terminalNode, List.cons_prefix_cons]
    · refine ⟨rfl, ?_⟩
      rintro (_ | ⟨x, p⟩)
      · simp
      · cases x <;> simp [commonFieldPath, terminalNode, List.cons_prefix_cons]
    · obtain ⟨hd, hp⟩ := ihV a b
      refine ⟨by simpa [commonFieldPath, fieldNodeDepth, observationCommonLevel] using hd, ?_⟩
      rintro (_ | ⟨x, p⟩)
      · simp
      · simp [commonFieldPath, terminalNode, List.cons_prefix_cons, hp, and_assoc, and_left_comm]

variable {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k} (C : FieldContraction T G)

private theorem contraction_edge {p : List FieldStep} {x : FieldStep} {d e : ℕ}
    (hd : fieldNodeDepth G.tree p = some d)
    (he : fieldNodeDepth G.tree (p ++ [x]) = some e) :
    C.point (p ++ [x]) = C.point p ∨ samePositiveSegment T (C.point p) (C.point (p ++ [x])) := by
  have h := C.edge p x d e hd he
  split at h
  · exact Or.inl h
  · exact Or.inr h

private theorem prefix_walk {p p' : List FieldStep} {e : ℕ} (hp : p <+: p')
    (he : fieldNodeDepth G.tree p' = some e) :
    onAncestry T (C.point p).1 (C.point p').1 ∧ (C.point p).2 ≤ (C.point p').2 := by
  obtain ⟨s,rfl⟩ := hp
  induction s using List.reverseRecOn generalizing e with
  | nil =>
    simp only [List.append_nil]
    exact ⟨anc_refl T _, le_rfl⟩
  | append_singleton s x ih =>
    rw [← List.append_assoc] at he ⊢
    obtain ⟨d, hd⟩ := valid_prefix G.tree (p ++ s) [x] he
    obtain ⟨ha, ht⟩ := ih hd
    rcases contraction_edge C hd he with h | ⟨h, heq | ⟨_, _, hpar⟩⟩
    · simpa only [h] using And.intro ha ht
    · exact ⟨by rwa [← heq], ht.trans h.le⟩
    · exact ⟨anc_trans T ha (by rw [← hpar]; exact anc_parent T _), ht.trans h.le⟩

private theorem prefix_visits {p : List FieldStep} {d : ℕ} {q : Fin (v + 1)}
    (hd : fieldNodeDepth G.tree p = some d) (hq : through T q (C.point p)) :
    ∃ s : List FieldStep, s <+: p ∧ C.point s = atVertex T q := by
  induction p using List.reverseRecOn generalizing d with
  | nil =>
    refine ⟨[], List.prefix_rfl, through_eq T (C.location _ _ hd).1 hq ?_⟩
    exact le_antisymm (by rw [C.root]; exact (T.level q).property.1) hq.2
  | append_singleton p x ih =>
    obtain ⟨e, he⟩ := valid_prefix G.tree p [x] hd
    have hpre : p <+: p ++ [x] := List.prefix_append _ _
    rcases contraction_edge C he hd with h | h
    · rw [h] at hq
      obtain ⟨s, hs, hs'⟩ := ih he hq
      exact ⟨s, hs.trans hpre, hs'⟩
    · rcases (through_step T (C.location _ _ he).1 (C.location _ _ hd).1 h).2 hq with h | h
      · obtain ⟨s, hs, hs'⟩ := ih he h
        exact ⟨s, hs.trans hpre, hs'⟩
      · exact ⟨_, List.prefix_rfl, h⟩

variable (H : HistoryTree k)

private def commonPoint (a b : Fin k) : TreeAddress H.vertices :=
  H.contraction.point (commonFieldPath H.original.tree (H.original.labels a) (H.original.labels b))

private theorem commonPoint_time (a b : Fin k) : (commonPoint H a b).2 = pairMeet H.original (a,b) :=
  (H.contraction.location _ _ (native_common _ _ _).1).2

private theorem commonPoint_ancestry (a b : Fin k) :
    onAncestry H.skeleton (commonPoint H a b).1 (H.skeleton.terminal a) ∧
      onAncestry H.skeleton (commonPoint H a b).1 (H.skeleton.terminal b) := by
  obtain ⟨ha, hb⟩ :=
    ((native_common H.original.tree (H.original.labels a) (H.original.labels b)).2 _).1 List.prefix_rfl
  refine ⟨?_, ?_⟩
  · have h := (prefix_walk H.contraction ha (valid_terminal _ (H.original.labels a))).1
    rwa [H.contraction.terminals a] at h
  · have h := (prefix_walk H.contraction hb (valid_terminal _ (H.original.labels b))).1
    rwa [H.contraction.terminals b] at h

private theorem commonPoint_max {a b : Fin k} {q : Fin (H.vertices + 1)}
    (ha : onAncestry H.skeleton q (H.skeleton.terminal a))
    (hb : onAncestry H.skeleton q (H.skeleton.terminal b)) :
    H.skeleton.level q ≤ (commonPoint H a b).2 := by
  let C := H.contraction
  let pa := terminalNode H.original.tree (H.original.labels a)
  let pb := terminalNode H.original.tree (H.original.labels b)
  have ta : fieldNodeDepth H.original.tree pa = some 0 := valid_terminal _ _
  have tb : fieldNodeDepth H.original.tree pb = some 0 := valid_terminal _ _
  have wa : through H.skeleton q (C.point pa) := by
    rw [H.contraction.terminals a]
    exact ⟨ha, (H.skeleton.level q).property.2⟩
  have wb : through H.skeleton q (C.point pb) := by
    rw [H.contraction.terminals b]
    exact ⟨hb, (H.skeleton.level q).property.2⟩
  obtain ⟨u, ⟨s, hsa⟩, hu⟩ := prefix_visits C ta wa
  obtain ⟨w, ⟨t, htb⟩, hw⟩ := prefix_visits C tb wb
  obtain ⟨du, hdu⟩ := valid_prefix H.original.tree u s (hsa ▸ ta)
  obtain ⟨dw, hdw⟩ := valid_prefix H.original.tree w t (htb ▸ tb)
  obtain ⟨p, pu, pw, d, hpu, hpw, hd, hdu', _⟩ :=
    C.zeroOnly u w du dw hdu hdw (hu.trans hw.symm)
  have hp : p <+: commonFieldPath H.original.tree (H.original.labels a) (H.original.labels b) :=
    ((native_common _ _ _).2 _).2
      ⟨(show p <+: u from ⟨pu, hpu.symm⟩).trans ⟨s, hsa⟩,
        (show p <+: w from ⟨pw, hpw.symm⟩).trans ⟨t, htb⟩⟩
  have htime := (prefix_walk C hp (native_common _ _ _).1).2
  have he := (C.location _ _ hdu).2
  rw [hu] at he
  rw [(C.location _ _ hd).2, hdu', ← he] at htime
  exact htime

private theorem commonPoint_endpoint (a b : Fin k) :
    commonPoint H a b = atVertex H.skeleton (commonPoint H a b).1 := by
  refine Prod.ext rfl ?_
  exact le_antisymm (addr_le _ (H.contraction.location _ _ (native_common _ _ _).1).1)
    (commonPoint_max H (commonPoint_ancestry H a b).1 (commonPoint_ancestry H a b).2)

private def splitAt (q a b : Fin (v + 1)) : Prop :=
  onAncestry T q a ∧ onAncestry T q b ∧
    ¬∃ j ∈ children T q, onAncestry T j a ∧ onAncestry T j b

private theorem commonPoint_split {a b : Fin k} {q : Fin (H.vertices + 1)} :
    commonPoint H a b = atVertex H.skeleton q ↔
      splitAt (T := H.skeleton) q (H.skeleton.terminal a) (H.skeleton.terminal b) := by
  obtain ⟨ha, hb⟩ := commonPoint_ancestry H a b
  constructor
  · intro he
    rw [he] at ha hb
    refine ⟨ha, hb, ?_⟩
    rintro ⟨j, hj, hja, hjb⟩
    have h := commonPoint_max H hja hjb
    rw [he] at h
    exact (child_lt _ hj).not_ge h
  · rintro ⟨hqa, hqb, hs⟩
    have he := commonPoint_endpoint H a b
    let i := (commonPoint H a b).1
    suffices i = q by
      rw [he]
      exact congrArg (atVertex H.skeleton) this
    by_contra hn
    have htime := commonPoint_max H hqa hqb
    rw [he] at htime
    rcases anc_linear _ ha hqa with hiq | hqi
    · exact (anc_lt _ hiq hn).not_ge htime
    · obtain ⟨j, hj, hji⟩ := anc_child _ hqi (Ne.symm hn)
      exact hs ⟨j, hj, anc_trans _ hji ha, anc_trans _ hji hb⟩

end Native

section Append

variable {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)

private theorem keep_vertex_inj : Function.Injective B.keep.vertex := by
  intro u v h
  apply H.vertexKeyInjective
  rw [← B.keep.vertex_key u, ← B.keep.vertex_key v, h]

private theorem keep_level (q : Fin (H.vertices + 1)) :
    B.after.skeleton.level (B.keep.vertex q) = H.skeleton.level q := by
  have h := B.keep.same_time _ (vertex_legal H.skeleton q)
  change (B.keep.point (q, H.skeleton.level q)).2 = H.skeleton.level q at h
  rwa [B.keep.keep_vertex q] at h

private theorem outside_ne_kept {u : Fin (B.after.vertices + 1)}
    (hu : OutsideOld B u) (q : Fin (H.vertices + 1)) : B.keep.vertex q ≠ u := by
  rintro rfl
  exact hu (atVertex H.skeleton q) (vertex_legal H.skeleton q) (B.keep.keep_vertex q)

private theorem located_ancestry {a : TreeAddress H.vertices} {u : Fin (B.after.vertices + 1)}
    (ha : legalAddress H.skeleton a) (hu : Located B a u) (q : Fin (H.vertices + 1)) :
    onAncestry B.after.skeleton (B.keep.vertex q) u ↔ through H.skeleton q a := by
  have hv : B.keep.point (atVertex H.skeleton q) =
      atVertex B.after.skeleton (B.keep.vertex q) := B.keep.keep_vertex q
  rw [← meet_vertex H.skeleton q ha, ← B.keep.ancestry _ _ (vertex_legal H.skeleton q) ha,
    hv, hu, ← keep_level B q]
  exact (through_vertex B.after.skeleton).symm.trans
    (meet_vertex B.after.skeleton _ (vertex_legal B.after.skeleton u)).symm

private def ExitAt (u : Fin (B.after.vertices + 1)) (a : Fin B.arity) : Prop :=
  let t := B.after.skeleton.terminal a
  t = u ∨ t ≠ 0 ∧ B.after.skeleton.parent t = u ∧ OutsideOld B t

private theorem fresh_exit_at {u : Fin (B.after.vertices + 1)} {a : Fin B.arity}
    (h : FreshExit B u a) : ExitAt B u a := by
  change _ ∧ (if _ then _ else _) at h
  rcases h with ⟨_, h⟩
  split at h
  · exact Or.inl h
  · exact Or.inr h

private theorem old_located (a : Fin k) :
    Located B (atVertex H.skeleton (H.skeleton.terminal a))
      (B.after.skeleton.terminal (B.keep.spin a)) := by
  rw [← B.keep.terminals]
  exact B.keep.keep_vertex _

private theorem exit_ancestry {a : Fin B.arity} {u : Fin (B.after.vertices + 1)}
    (h : ExitAt B u a) (q : Fin (H.vertices + 1)) :
    onAncestry B.after.skeleton (B.keep.vertex q) (B.after.skeleton.terminal a) ↔
      onAncestry B.after.skeleton (B.keep.vertex q) u := by
  let S := B.after.skeleton
  rcases h with h | ⟨h0, hp, ho⟩
  · rw [h]
  · constructor
    · intro ha
      have hs := (anc_step S ha).resolve_left (outside_ne_kept B ho q)
      change onAncestry B.after.skeleton _ (B.after.skeleton.parent _) at hs
      rwa [hp] at hs
    · intro hu
      exact anc_trans S hu (hp ▸ anc_parent S _)

private theorem terminal_ancestor_eq {v l : ℕ} (S : MarkedSkeleton v l) {a b : Fin l}
    (h : onAncestry S (S.terminal a) (S.terminal b)) : S.terminal a = S.terminal b := by
  by_contra he
  have hlt := anc_lt S h he
  simp only [S.ends] at hlt
  exact (lt_irrefl _ hlt)

private theorem shared_child_left {a b : Fin B.arity}
    {u w j q : Fin (B.after.vertices + 1)} {x : TreeAddress H.vertices}
    (hx : legalAddress H.skeleton x) (hw : Located B x w)
    (ha : ExitAt B u a) (hb : ExitAt B w b)
    (hd : u = q → w = q → B.after.skeleton.terminal a ≠ B.after.skeleton.terminal b)
    (hj : j ∈ children B.after.skeleton q)
    (hja : onAncestry B.after.skeleton j (B.after.skeleton.terminal a))
    (hjb : onAncestry B.after.skeleton j (B.after.skeleton.terminal b)) :
    onAncestry B.after.skeleton j u := by
  let S := B.after.skeleton
  rcases ha with ha | ⟨_, hpa, hoa⟩
  · simpa only [← ha] using hja
  · rcases anc_step S hja with h | h
    · have ht := terminal_ancestor_eq S (h ▸ hjb)
      have hu : u = q := hpa.symm.trans (h ▸ ((child_spec S).1 hj).2)
      rcases hb with hb | ⟨_, hpb, _⟩
      · exact (hoa x hx (by rw [ht, hb]; exact hw)).elim
      · have hwq : w = q := hpb.symm.trans ((congrArg S.parent ht).symm.trans (hpa.trans hu))
        exact (hd hu hwq ht).elim
    · change onAncestry B.after.skeleton j (B.after.skeleton.parent _) at h
      rwa [hpa] at h

private theorem exit_parent_ancestry {a : Fin B.arity} {u j : Fin (B.after.vertices + 1)}
    (h : ExitAt B u a) (hj : onAncestry B.after.skeleton j u) :
    onAncestry B.after.skeleton j (B.after.skeleton.terminal a) := by
  rcases h with h | ⟨_, hp, _⟩
  · simpa only [h] using hj
  · exact anc_trans _ (hp.symm ▸ hj) (anc_parent _ _)

private def addressSplit {v l : ℕ} (T : MarkedSkeleton v l) (q : Fin (v + 1))
    (a b : TreeAddress v) : Prop :=
  through T q a ∧ through T q b ∧
    ¬∃ j ∈ children T q, onAncestry T j a.1 ∧ onAncestry T j b.1

private theorem append_split {i j : Fin B.arity} {u w : Fin (B.after.vertices + 1)}
    {a b : TreeAddress H.vertices}
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (hu : Located B a u) (hw : Located B b w)
    (hi : ExitAt B u i) (hj : ExitAt B w j)
    (q : Fin (H.vertices + 1))
    (hd : u = B.keep.vertex q → w = B.keep.vertex q →
      B.after.skeleton.terminal i ≠ B.after.skeleton.terminal j) :
    splitAt (T := B.after.skeleton) (B.keep.vertex q) (B.after.skeleton.terminal i) (B.after.skeleton.terminal j) ↔
      addressSplit H.skeleton q a b := by
  let S := B.after.skeleton
  let p := B.keep.vertex q
  rw [splitAt, exit_ancestry B hi, exit_ancestry B hj]
  have he : (∃ l ∈ children S p, onAncestry S l (S.terminal i) ∧ onAncestry S l (S.terminal j)) ↔
      ∃ l ∈ children S p, onAncestry S l u ∧ onAncestry S l w := by
    constructor
    · rintro ⟨l, hl, hli, hlj⟩
      exact ⟨l, hl, shared_child_left B hb hw hi hj hd hl hli hlj,
        shared_child_left B ha hu hj hi (fun h₁ h₂ => Ne.symm (hd h₂ h₁)) hl hlj hli⟩
    · rintro ⟨l, hl, hli, hlj⟩
      exact ⟨l, hl, exit_parent_ancestry B hi hli, exit_parent_ancestry B hj hlj⟩
  rw [he]
  constructor
  · rintro ⟨hpu, hpw, hn⟩
    have hqa := (located_ancestry B ha hu q).1 hpu
    have hqb := (located_ancestry B hb hw q).1 hpw
    refine ⟨hqa, hqb, ?_⟩
    have hm := (meet_gt S p (vertex_legal S u) (vertex_legal S w)
      ((through_vertex S).2 hpu) ((through_vertex S).2 hpw))
    change B.after.skeleton.level (B.keep.vertex q) < addressMeet S (atVertex S u) (atVertex S w) ↔
      ∃ l ∈ children S p, onAncestry S l u ∧ onAncestry S l w at hm
    rw [← (show B.keep.point a = atVertex S u from hu),
      ← (show B.keep.point b = atVertex S w from hw),
      B.keep.ancestry _ _ ha hb, keep_level B q] at hm
    exact hn ∘ hm.1 ∘ (meet_gt H.skeleton q ha hb hqa hqb).2
  · rintro ⟨hqa, hqb, hn⟩
    have hpu := (located_ancestry B ha hu q).2 hqa
    have hpw := (located_ancestry B hb hw q).2 hqb
    refine ⟨hpu, hpw, ?_⟩
    have hm := (meet_gt S p (vertex_legal S u) (vertex_legal S w)
      ((through_vertex S).2 hpu) ((through_vertex S).2 hpw))
    change B.after.skeleton.level (B.keep.vertex q) < addressMeet S (atVertex S u) (atVertex S w) ↔
      ∃ l ∈ children S p, onAncestry S l u ∧ onAncestry S l w at hm
    rw [← (show B.keep.point a = atVertex S u from hu),
      ← (show B.keep.point b = atVertex S w from hw),
      B.keep.ancestry _ _ ha hb, keep_level B q] at hm
    exact hn ∘ (meet_gt H.skeleton q ha hb hqa hqb).1 ∘ hm.2

private theorem branch_not_split {i j : Fin B.arity} {z : Fin (B.after.vertices + 1)}
    (hz : OutsideOld B z) (hi : ExitAt B z i) (hj : ExitAt B z j)
    (q : Fin (H.vertices + 1)) :
    ¬ splitAt (T := B.after.skeleton) (B.keep.vertex q) (B.after.skeleton.terminal i) (B.after.skeleton.terminal j) := by
  rintro ⟨hqi, _, hf⟩
  obtain ⟨l, hl, hla⟩ := anc_child B.after.skeleton ((exit_ancestry B hi q).1 hqi)
    (outside_ne_kept B hz q)
  exact hf ⟨l, hl, exit_parent_ancestry B hi hla, exit_parent_ancestry B hj hla⟩

end Append

section Marks

private def originalMark {k : ℕ} (H : HistoryTree k) (q : Fin (H.vertices + 1)) : Prop :=
  ∃ m, H.marks.find? (fun m => decide (m.vertex = q)) = some m ∧ m.rank = none

private theorem isOriginal_iff {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    (H.testedOrigin (i,j) = .earlier ∨ H.testedOrigin (i,j) = .later) ↔
      originalMark H (commonPoint H i j).1 := by
  unfold HistoryTree.testedOrigin originalMark
  change (let O := (match H.marks.find? (fun m => decide (m.vertex = (commonPoint H i j).1)) with
    | none => TestedOrigin.unmarked
    | some m => match m.rank with
      | some w => .drawn m.name w
      | none => if m.name = 0 then .earlier else .later)
    O = .earlier ∨ O = .later) ↔ _
  split <;> rename_i h
  · simp [h]
  · rename_i m
    cases hm : m.rank with
    | none => by_cases hn : m.name = 0 <;> simp [h, hm, hn]
    | some w => simp [h, hm]

private theorem mark_transport {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {extra : List (HistoryMark B.after.vertices)} (h : AppendMarks B extra)
    (hr : ∀ m ∈ extra, m.rank ≠ none) (q : Fin (B.after.vertices + 1)) :
    originalMark B.after q ↔ ∃ p, B.keep.vertex p = q ∧ originalMark H p := by
  let lift : HistoryMark H.vertices → HistoryMark B.after.vertices :=
    fun m => ⟨m.name,m.rank,B.keep.vertex m.vertex⟩
  let find := fun m : HistoryMark B.after.vertices => decide (m.vertex = q)
  have hx : ∀ m, extra.find? find = some m → m.rank ≠ none :=
    fun m hm => hr m (List.mem_of_find?_eq_some hm)
  have hl : B.after.marks.find? find =
      ((H.marks.find? (find ∘ lift)).map lift).or (extra.find? find) := by
    rw [h.2, List.find?_append, List.find?_map]
  classical
  by_cases hk : ∃ p, B.keep.vertex p = q
  · obtain ⟨p, hp⟩ := hk
    have hf : find ∘ lift = (fun m => decide (m.vertex = p)) := by
      funext m
      simp [find, lift, ← hp, (keep_vertex_inj B).eq_iff]
    have hrhs : (∃ p', B.keep.vertex p' = q ∧ originalMark H p') ↔ originalMark H p := by
      refine ⟨?_, fun h => ⟨p,hp,h⟩⟩
      rintro ⟨p',hp',hp''⟩
      exact (keep_vertex_inj B (hp'.trans hp.symm)) ▸ hp''
    rw [hrhs, originalMark, originalMark, show (fun m => decide (m.vertex = q)) = find from rfl,
      hl, hf]
    cases hfind : H.marks.find? (fun m => decide (m.vertex = p)) with
    | none =>
      simp only [Option.map_none, Option.none_or, reduceCtorEq, false_and, exists_false, iff_false]
      rintro ⟨m,hm,hr'⟩
      exact hx m hm hr'
    | some m => simp [lift]
  · have hf : H.marks.find? (find ∘ lift) = none := by
      apply List.find?_eq_none.2
      intro m _
      simpa [find, lift] using (fun hm => hk ⟨m.vertex,hm⟩)
    refine iff_of_false ?_ (fun ⟨p,hp,_⟩ => hk ⟨p,hp⟩)
    rintro ⟨m,hm,h'⟩
    change B.after.marks.find? find = some m at hm
    rw [hl, hf] at hm
    exact hx m hm h'

private theorem newChoiceMark_rank {v v' : ℕ} (n : ℕ) (u : Fin (v' + 1))
    (b : AddressChoice v) :
    ∀ m ∈ newChoiceMark n u b, m.rank ≠ none := by
  cases b with
  | inl b => simp [newChoiceMark]
  | inr b => rcases b with ⟨i,w⟩; simp [newChoiceMark]

private def markedAt {k : ℕ} (H : HistoryTree k) (r : Level) (q : Fin (H.vertices+1)) : Prop :=
  H.skeleton.level q = r ∧ originalMark H q

private theorem tag_iff {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {extra : List (HistoryMark B.after.vertices)} (h : AppendMarks B extra)
    (hr : ∀ m ∈ extra, m.rank ≠ none) (r : Level) :
    atOriginalTag B.after (B.first,B.second) r ↔ ∃ q, markedAt H r q ∧
      splitAt (T := B.after.skeleton) (B.keep.vertex q) (B.after.skeleton.terminal B.first)
        (B.after.skeleton.terminal B.second) := by
  let a := B.first
  let b := B.second
  rw [atOriginalTag, isOriginal_iff, mark_transport B h hr, ← commonPoint_time]
  constructor
  · rintro ⟨ht, q, hq, hm⟩
    have he := (commonPoint_endpoint B.after a b).trans
      (congrArg (atVertex B.after.skeleton) hq.symm)
    have hv := congrArg Prod.snd he
    exact ⟨q, ⟨(keep_level B q).symm.trans (hv.symm.trans ht), hm⟩,
      (commonPoint_split B.after).1 he⟩
  · rintro ⟨q, ⟨ht, hm⟩, hs⟩
    have he := (commonPoint_split B.after).2 hs
    exact ⟨(congrArg Prod.snd he).trans ((keep_level B q).trans ht),
      q, (congrArg Prod.fst he).symm, hm⟩

private theorem tag_indicator {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {extra : List (HistoryMark B.after.vertices)} (h : AppendMarks B extra)
    (hr : ∀ m ∈ extra, m.rank ≠ none) (r : Level) :
    (if atOriginalTag B.after (B.first,B.second) r then (1:ℝ) else 0) =
      ∑ q : Fin (H.vertices+1), if markedAt H r q ∧
        splitAt (T := B.after.skeleton) (B.keep.vertex q) (B.after.skeleton.terminal B.first)
          (B.after.skeleton.terminal B.second) then 1 else 0 := by
  let P := fun q => markedAt H r q ∧ splitAt (T := B.after.skeleton) (B.keep.vertex q)
    (B.after.skeleton.terminal B.first) (B.after.skeleton.terminal B.second)
  have ht : atOriginalTag B.after (B.first, B.second) r ↔ ∃ q, P q := tag_iff B h hr r
  have hu (q u) (hq : P q) (hu : P u) : q = u := by
    apply keep_vertex_inj B
    exact congrArg Prod.fst (((commonPoint_split B.after).2 hq.2).symm.trans
      ((commonPoint_split B.after).2 hu.2))
  by_cases hExists : ∃ q, P q
  · obtain ⟨q,hq⟩ := hExists
    rw [ite_eq_left (ht.2 ⟨q,hq⟩), Finset.sum_eq_single q]
    · exact (ite_eq_left hq).symm
    · intro u _ hne
      exact ite_eq_right (fun hq' => hne (hu u q hq' hq))
    · simp
  · rw [ite_eq_right (mt ht.1 hExists)]
    exact (Finset.sum_eq_zero (fun q _ => ite_eq_right (fun hq => hExists ⟨q,hq⟩))).symm

end Marks

section CutWeights

variable {v k : ℕ} (T : MarkedSkeleton v k)

private def oneOn {α : Type} (s : Set α) : α → ℝ :=
  s.indicator (fun _ => 1)

private def armSet (j : Fin (v + 1)) : Set (TreeAddress v) :=
  {a | onAncestry T j a.1}

private def vertexWeight (q : Fin (v + 1)) : TreeAddress v → ℝ :=
  oneOn {atVertex T q}

private def cutWeight (q : Fin (v + 1)) (a : TreeAddress v) : ℝ :=
  vertexWeight T q a + ∑ j ∈ children T q, oneOn (armSet T j) a

private def cutProduct (q : Fin (v + 1)) (a b : TreeAddress v) : ℝ :=
  cutWeight T q a * cutWeight T q b -
    ∑ j ∈ children T q, oneOn (armSet T j) a * oneOn (armSet T j) b

private theorem restricted_indicator_sum {ι : Type} (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] [Decidable (∃ i ∈ s, P i)]
    (h : ∀ i ∈ s, ∀ j ∈ s, P i → P j → i = j) :
    (∑ i ∈ s, if P i then (1 : ℝ) else 0) = if ∃ i ∈ s, P i then 1 else 0 := by
  classical
  by_cases he : ∃ i ∈ s, P i
  · obtain ⟨i,his,hi⟩ := he
    rw [ite_eq_left ⟨i,his,hi⟩, Finset.sum_eq_single i]
    · simp [hi]
    · intro j hj hj'
      exact ite_eq_right (fun hj₁ => hj' (h j hj i his hj₁ hi))
    · simp [his]
  · rw [ite_eq_right he]
    exact Finset.sum_eq_zero (fun i hi => ite_eq_right fun hp => he ⟨i,hi,hp⟩)

private theorem cutWeight_iff {q : Fin (v + 1)} {a : TreeAddress v}
    (ha : legalAddress T a) :
    cutWeight T q a = if through T q a then 1 else 0 := by
  unfold cutWeight
  have arm : (∑ j ∈ children T q, oneOn (armSet T j) a) =
      if ∃ j ∈ children T q, onAncestry T j a.1 then 1 else 0 := by
    apply restricted_indicator_sum
    intro i hi j hj hia hja
    exact child_unique T hi hj hia hja
  rw [arm]
  by_cases h : through T q a
  · rw [ite_eq_left h]
    rcases through_split T ha h with hq | ⟨j,hj,hja⟩
    · have hno : ¬∃ j ∈ children T q, onAncestry T j a.1 := by
        rintro ⟨i,hi,hia⟩
        have hh := (through_child T ha hi hia).2
        rw [hq] at hh
        exact lt_irrefl _ hh
      rw [ite_eq_right hno]
      simp [vertexWeight, oneOn, hq]
    · have hne : a ≠ atVertex T q := by
        intro he
        have hlt := (through_child T ha hj hja).2
        rw [he] at hlt
        exact lt_irrefl _ hlt
      simp [vertexWeight, oneOn, hne, show ∃ j ∈ children T q,
        onAncestry T j a.1 from ⟨j,hj,hja⟩]
  · have hne : a ≠ atVertex T q := fun he => h (he ▸ ⟨anc_refl T q, le_rfl⟩)
    have hno : ¬∃ j ∈ children T q, onAncestry T j a.1 :=
      fun ⟨j,hj,hja⟩ => h (through_child T ha hj hja).1
    simp [vertexWeight, oneOn, h, hne, hno]

private theorem cutProduct_iff {q : Fin (v + 1)} {a b : TreeAddress v}
    (ha : legalAddress T a) (hb : legalAddress T b) :
    cutProduct T q a b = if addressSplit T q a b then 1 else 0 := by
  unfold cutProduct
  rw [cutWeight_iff T ha, cutWeight_iff T hb]
  have arm : (∑ j ∈ children T q, oneOn (armSet T j) a * oneOn (armSet T j) b) =
      if ∃ j ∈ children T q, onAncestry T j a.1 ∧ onAncestry T j b.1 then 1 else 0 := by
    calc
      _ = ∑ j ∈ children T q, if onAncestry T j a.1 ∧ onAncestry T j b.1 then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hja : onAncestry T j a.1 <;> by_cases hjb : onAncestry T j b.1 <;>
          simp [oneOn, armSet, hja, hjb]
      _ = _ := restricted_indicator_sum _ _
        (fun i hi j hj hia hja => child_unique T hi hj hia.1 hja.1)
  rw [arm]
  by_cases hex : ∃ j ∈ children T q, onAncestry T j a.1 ∧ onAncestry T j b.1
  · obtain ⟨j,hj,hja,hjb⟩ := hex
    have he : ∃ j ∈ children T q, onAncestry T j a.1 ∧ onAncestry T j b.1 := ⟨j,hj,hja,hjb⟩
    simp [addressSplit, (through_child T ha hj hja).1, (through_child T hb hj hjb).1, he]
  · by_cases hqa : through T q a <;> by_cases hqb : through T q b <;>
      simp [addressSplit, hqa, hqb, hex]

private theorem cutProduct_diag {q : Fin (v + 1)} {a : TreeAddress v}
    (ha : legalAddress T a) : cutProduct T q a a = vertexWeight T q a := by
  rw [cutProduct_iff T ha ha]
  have he : addressSplit T q a a ↔ a = atVertex T q := by
    constructor
    · rintro ⟨h, _, hn⟩
      rcases through_split T ha h with he | ⟨j,hj,hja⟩
      · exact he
      · exact (hn ⟨j,hj,hja,hja⟩).elim
    · rintro rfl
      refine ⟨⟨anc_refl T q,le_rfl⟩, ⟨anc_refl T q,le_rfl⟩, ?_⟩
      exact fun ⟨j,hj,hja,_⟩ => (child_lt T hj).not_ge (anc_levels T hja)
  simp only [he, vertexWeight, oneOn, Set.indicator_apply, Set.mem_singleton_iff]

end CutWeights

section Rows

variable {k : ℕ} {H : HistoryTree k} {D : Trial}

private def tagVertices (H : HistoryTree k) (r : Level) : Finset (Fin (H.vertices+1)) :=
  Finset.univ.filter (markedAt H r)

private def tagProduct (H : HistoryTree k) (r : Level) (a b : TreeAddress H.vertices) : ℝ :=
  ∑ q ∈ tagVertices H r, cutProduct H.skeleton q a b

private def tagVertexWeight (H : HistoryTree k) (r : Level) (a : TreeAddress H.vertices) : ℝ :=
  ∑ q ∈ tagVertices H r, vertexWeight H.skeleton q a

private def tagValue (r : Level) (B : AddressedAppend H) : ℝ :=
  if atOriginalTag B.after (B.first,B.second) r then 1 else 0

private def terminalAddr (H : HistoryTree k) (i : Fin k) : TreeAddress H.vertices :=
  atVertex H.skeleton (H.skeleton.terminal i)

private theorem endpoint_row (B : AddressedAppend H) (r : Level)
    {a b : TreeAddress H.vertices} {u w : Fin (B.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (hu : Located B a u) (hw : Located B b w)
    (hi : ExitAt B u B.first) (hj : ExitAt B w B.second)
    (hd : ∀ q ∈ tagVertices H r, u = B.keep.vertex q → w = B.keep.vertex q →
      B.after.skeleton.terminal B.first ≠ B.after.skeleton.terminal B.second)
    {extra : List (HistoryMark B.after.vertices)}
    (hm : AppendMarks B extra) (he : ∀ m ∈ extra, m.rank ≠ none) :
    tagValue r B = tagProduct H r a b := by
  rw [tagValue, tag_indicator B hm he r, tagProduct, tagVertices, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : markedAt H r q
  · simp only [hq, true_and, ite_true,
      append_split B ha hb hu hw hi hj q (hd q (Finset.mem_filter.mpr ⟨Finset.mem_univ q,hq⟩)),
      cutProduct_iff H.skeleton ha hb]
  · simp [hq]

private theorem tag_kept_lt (B : AddressedAppend H) {r : Level}
    (hr : r ∈ physicalInterior) {q : Fin (H.vertices+1)} (hq : q ∈ tagVertices H r) :
    B.after.skeleton.level (B.keep.vertex q) < 1 := by
  rw [keep_level B q, (Finset.mem_filter.mp hq).2.1]
  exact hr.2

private theorem legal_choice_addr {b : AddressChoice H.vertices}
    (h : legalChoice D H.skeleton b) : legalAddress H.skeleton (choiceAddress D H.skeleton b) := by
  cases b with
  | inl i => exact vertex_legal H.skeleton i
  | inr p => rcases p with ⟨i,w⟩; exact h.2

private theorem tag_old {A : AddressedSource D H} (h : CanonicalAppendGeometry A)
    {r : Level} (hr : r ∈ physicalInterior) (i j : Fin k) (hne : i ≠ j) :
    tagValue r (A.oldPair i j hne) = tagProduct H r (terminalAddr H i) (terminalAddr H j) := by
  let B := A.oldPair i j hne
  obtain ⟨hi,hj,_,hm⟩ := h.1 i j hne
  apply endpoint_row B r (vertex_legal _ _) (vertex_legal _ _)
    (u := B.after.skeleton.terminal B.first) (w := B.after.skeleton.terminal B.second)
    (by rw [(show B.first = B.keep.spin i from hi)]; exact old_located B i)
    (by rw [(show B.second = B.keep.spin j from hj)]; exact old_located B j)
    (Or.inl rfl) (Or.inl rfl) _ hm (by simp)
  intro q hq he _
  have hh := tag_kept_lt B hr hq
  rw [← he, B.after.skeleton.ends] at hh
  exact (lt_irrefl _ hh).elim

private theorem tag_fresh {A : AddressedSource D H} (h : CanonicalAppendGeometry A)
    {r : Level} (hr : r ∈ physicalInterior) (i : Fin k)
    {b : AddressChoice H.vertices} (hb : legalChoice D H.skeleton b) :
    tagValue r (A.oldFresh i b) =
      tagProduct H r (terminalAddr H i) (choiceAddress D H.skeleton b) := by
  let B := A.oldFresh i b
  obtain ⟨w,hw,hi,hj,_,hm⟩ := h.2.1 i b hb
  apply endpoint_row B r (vertex_legal _ _) (legal_choice_addr hb)
    (u := B.after.skeleton.terminal B.first) (w := w)
    (by rw [(show B.first = B.keep.spin i from hi)]; exact old_located B i) hw
    (Or.inl rfl) (fresh_exit_at B hj) _ hm (newChoiceMark_rank _ _ _)
  intro q hq he _
  have hh := tag_kept_lt B hr hq
  rw [← he, B.after.skeleton.ends] at hh
  exact (lt_irrefl _ hh).elim

private theorem tag_separate {A : AddressedSource D H} (h : CanonicalAppendGeometry A)
    {r : Level} (hr : r ∈ physicalInterior)
    {a b : AddressChoice H.vertices}
    (ha : legalChoice D H.skeleton a) (hb : legalChoice D H.skeleton b) :
    tagValue r (A.separate a b) = tagProduct H r
      (choiceAddress D H.skeleton a) (choiceAddress D H.skeleton b) := by
  let B := A.separate a b
  obtain ⟨u,w,hu,hw,hi,hj,hd,_,hm⟩ := h.2.2.1 a b ha hb
  refine endpoint_row B r (legal_choice_addr ha) (legal_choice_addr hb) hu hw
    (fresh_exit_at B hi) (fresh_exit_at B hj) ?_ hm ?_
  · intro q hq he _ hs
    have ht : B.after.skeleton.level u = 1 := (hd hs).2
    rw [he] at ht
    exact (tag_kept_lt B hr hq).ne ht
  · intro m hmem
    rcases List.mem_append.1 hmem with hh | hh
    · exact newChoiceMark_rank _ _ _ m hh
    · exact newChoiceMark_rank _ _ _ m hh

private theorem tag_same {A : AddressedSource D H} (h : CanonicalAppendGeometry A)
    {r : Level} (hr : r ∈ physicalInterior)
    {a : AddressChoice H.vertices} (ha : legalChoice D H.skeleton a) :
    tagValue r (A.same a) = tagVertexWeight H r (choiceAddress D H.skeleton a) := by
  let B := A.same a
  obtain ⟨u,hu,hi,hj,hd,_,hm⟩ := h.2.2.2.1 a ha
  rw [endpoint_row B r (legal_choice_addr ha) (legal_choice_addr ha) hu hu
    (fresh_exit_at B hi) (fresh_exit_at B hj) (fun q hq he _ hEq => by
      have ht : B.after.skeleton.level u = 1 := (hd hEq).2
      rw [he] at ht
      exact (tag_kept_lt B hr hq).ne ht) hm (newChoiceMark_rank _ _ _)]
  simp only [tagProduct, tagVertexWeight, cutProduct_diag _ (legal_choice_addr ha)]

private theorem tag_branch {A : AddressedSource D H} (h : CanonicalAppendGeometry A)
    (r : Level) {a : AddressChoice H.vertices} {w : ℝ}
    (ha : legalChoice D H.skeleton a) (hw : w ∈ Ioo 0 (1-D.s))
    (hz : (choiceAddress D H.skeleton a).2 < freeQuantile D w) :
    tagValue r (A.branch a w) = 0 := by
  let B := A.branch a w
  obtain ⟨u,z,_,ho,_,_,_,hi,hj,_,_,hm⟩ := h.2.2.2.2.1 a w ha hw hz
  have he : ∀ m ∈ newChoiceMark H.nextMark u a ++ [⟨H.nextMark+1, some w, z⟩], m.rank ≠ none := by
    intro m hmem
    rcases List.mem_append.1 hmem with hh | hh
    · exact newChoiceMark_rank _ _ _ m hh
    · simpa using (List.mem_singleton.1 hh ▸ (show (some w : Option ℝ) ≠ none from by simp))
  rw [tagValue, ite_eq_right]
  rw [tag_iff B hm he r]
  exact fun ⟨q,_,hs⟩ => branch_not_split B ho (fresh_exit_at B hi) (fresh_exit_at B hj) q hs

private theorem vertex_old_zero (H : HistoryTree k) (q : Fin (H.vertices+1)) (hq : H.skeleton.level q < 1)
    (i : Fin k) : vertexWeight H.skeleton q (terminalAddr H i) = 0 := by
  have hn : terminalAddr H i ≠ atVertex H.skeleton q := by
    intro he
    exact hq.ne ((congrArg Prod.snd he).symm.trans (H.skeleton.ends i))
  simp only [vertexWeight, oneOn, Set.indicator_apply, Set.mem_singleton_iff, hn, ite_false]

private theorem tag_diagonal (H : HistoryTree k) {r : Level} (hr : r ∈ physicalInterior)
    (i : Fin k) : tagProduct H r (terminalAddr H i) (terminalAddr H i) = 0 := by
  unfold tagProduct
  apply Finset.sum_eq_zero
  intro q hq
  have hlt : H.skeleton.level q < 1 := by
    rw [(Finset.mem_filter.mp hq).2.1]
    exact hr.2
  have ha : legalAddress H.skeleton (terminalAddr H i) := vertex_legal _ _
  rw [cutProduct_diag H.skeleton ha]
  exact vertex_old_zero H q hlt i

end Rows

section RankMeasure

variable {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)

private local instance : IsFiniteMeasure (freeRanks D.s) := by
  unfold freeRanks
  infer_instance

private local instance : IsFiniteMeasure (freeMeasure D) := by
  change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
  infer_instance

private theorem freeQuantile_meas : Measurable (freeQuantile D) :=
  QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s

private theorem choiceAddress_meas : Measurable (choiceAddress D T) := by
  apply measurable_fun_sum
  · exact measurable_of_countable _
  · exact measurable_fst.prodMk ((freeQuantile_meas D).comp measurable_snd)

private theorem addr_fiber (i : Fin (v+1)) :
    {z | legalAddress T (i,z)} = {T.level i} ∪ Ioo (T.level (T.parent i)) (T.level i) := by
  ext z
  rfl

private theorem addr_fiber_meas (i : Fin (v+1)) : MeasurableSet {z | legalAddress T (i,z)} := by
  rw [addr_fiber T]
  exact (measurableSet_singleton _).union measurableSet_Ioo

private theorem legal_meas : MeasurableSet {b | legalChoice D T b} := by
  rw [measurableSet_sum_iff]
  constructor
  · exact MeasurableSet.univ
  · change MeasurableSet {z : Fin (v+1) × ℝ | z.2 ∈ Ioo 0 (1-D.s) ∧
      (freeQuantile D z.2 = T.level z.1 ∨
        T.level (T.parent z.1) < freeQuantile D z.2 ∧ freeQuantile D z.2 < T.level z.1)}
    have hq : Measurable (fun z : Fin (v+1) × ℝ => freeQuantile D z.2) :=
      (freeQuantile_meas D).comp measurable_snd
    have hl : Measurable (fun z : Fin (v+1) × ℝ => T.level z.1) :=
      (measurable_of_countable T.level).comp measurable_fst
    have hp : Measurable (fun z : Fin (v+1) × ℝ => T.level (T.parent z.1)) :=
      (measurable_of_countable (T.level ∘ T.parent)).comp measurable_fst
    exact (measurable_snd measurableSet_Ioo).inter
      ((measurableSet_eq_fun hq hl).union
        ((measurableSet_lt (measurable_subtype_coe.comp hp) (measurable_subtype_coe.comp hq)).inter
          (measurableSet_lt (measurable_subtype_coe.comp hq) (measurable_subtype_coe.comp hl))))

private theorem rank_ae_legal : ∀ᵐ b ∂addressRankMeasure D T, legalChoice D T b := by
  unfold addressRankMeasure
  rw [ae_finsetSum_measure_iff]
  intro i _
  rw [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff (legal_meas D T)).mpr trivial
  · have hi : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice v)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    rw [ae_map_iff hi.aemeasurable (legal_meas D T)]
    have hm : MeasurableSet {w | legalAddress T (i, freeQuantile D w)} :=
      freeQuantile_meas D (addr_fiber_meas T i)
    have hr : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
    filter_upwards [ae_restrict_of_ae (s := {w | legalAddress T (i, freeQuantile D w)}) hr,
      ae_restrict_mem (μ := freeRanks D.s) hm] with w hw hz
    exact ⟨hw, hz⟩

private theorem rank_fiber_map (i : Fin (v+1)) :
    (((freeRanks D.s).restrict {w | legalAddress T (i, freeQuantile D w)}).map
        (fun w => (Sum.inr (i,w) : AddressChoice v))).map (choiceAddress D T) =
      freeMeasure D {T.level i} • Measure.dirac (i, T.level i) +
        ((freeMeasure D).restrict (Ioo (T.level (T.parent i)) (T.level i))).map (fun q => (i,q)) := by
  have hi : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice v)) :=
    measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun q : Level => (i,q)) := measurable_const.prodMk measurable_id
  rw [Measure.map_map (choiceAddress_meas D T) hi]
  change ((freeRanks D.s).restrict ((freeQuantile D) ⁻¹' {z | legalAddress T (i,z)})).map
    ((fun q => (i,q)) ∘ freeQuantile D) = _
  rw [← Measure.map_map hm (freeQuantile_meas D),
    ← Measure.restrict_map (freeQuantile_meas D) (addr_fiber_meas T i)]
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hd : Disjoint ({T.level i} : Set Level) (Ioo (T.level (T.parent i)) (T.level i)) :=
    by simp [disjoint_singleton_left]
  rw [hmap, addr_fiber T, Measure.restrict_union hd measurableSet_Ioo,
    Measure.map_add _ _ hm, Measure.restrict_singleton, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm]

private theorem nat_degree_pos (i : Fin (v+1)) : 0 < outgoingCount T i := by
  unfold outgoingCount
  by_cases hi : T.level i < 1
  · obtain ⟨j, hj, hp⟩ := T.continues i hi
    have h : 0 < (children T i).card :=
      Finset.card_pos.mpr ⟨j, (child_spec T).2 ⟨hj,hp⟩⟩
    change 0 < (children T i).card + _
    omega
  · have ht : T.level i = 1 := le_antisymm (T.level i).property.2 (le_of_not_gt hi)
    obtain ⟨a, ha⟩ := T.occupied i ht
    have h : 0 < (Finset.univ.filter (fun a => T.terminal a = i)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    omega

private theorem rank_push : (addressRankMeasure D T).map (choiceAddress D T) = addressMeasure D T := by
  have hf := choiceAddress_meas D T
  unfold addressRankMeasure addressMeasure
  rw [Measure.map_finset_sum' hf.aemeasurable]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, rank_fiber_map]
  have hs : 0 ≤ ((outgoingCount T i : ℝ)-1) * cdf D (T.level i) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast nat_degree_pos T i)) (Paper.parisiCDF_nonneg _ _)
  rw [vertexCharge, ENNReal.ofReal_add measureReal_nonneg hs, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _), add_smul]
  change _ • Measure.dirac (i,T.level i) + (_ • Measure.dirac (i,T.level i) + _) =
    (_ • Measure.dirac (i,T.level i) + _ • Measure.dirac (i,T.level i)) + _
  ac_rfl

private theorem rank_finite : IsFiniteMeasure (addressRankMeasure D T) := by
  unfold addressRankMeasure
  let _ (i : Fin (v+1)) :
      IsFiniteMeasure (ENNReal.ofReal (((outgoingCount T i : ℝ)-1) * cdf D (T.level i)) •
        Measure.dirac (.inl i : AddressChoice v)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

private theorem vertex_mass (hM : 0 ≤ vertexCharge D T) (q : Fin (v+1)) :
    (addressMeasure D T).real {atVertex T q} = vertexCharge D T q := by
  change ENNReal.toReal (addressMeasure D T {atVertex T q}) = _
  have hpiece (i : Fin (v + 1)) :
      (ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i,T.level i) +
        ((freeMeasure D).restrict (Ioo (T.level (T.parent i)) (T.level i))).map
          (fun z => (i,z))) {atVertex T q} =
      if i = q then ENNReal.ofReal (vertexCharge D T q) else 0 := by
    have hm : Measurable (fun z : Level => (i,z)) := measurable_const.prodMk measurable_id
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hm (measurableSet_singleton _),
      Measure.restrict_apply (hm (measurableSet_singleton _))]
    by_cases h : i = q
    · subst i
      have he : ((fun z : Level => (q,z)) ⁻¹' {atVertex T q}) ∩ Ioo
          (T.level (T.parent q)) (T.level q) = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hz, hi⟩
        exact hi.2.ne (congrArg Prod.snd hz)
      rw [he]
      simp [atVertex]
    · have he : (fun z : Level => (i,z)) ⁻¹' {atVertex T q} = ∅ := by
        ext z
        simp [atVertex,h]
      rw [he]
      simp [atVertex,h, Measure.dirac_apply' _ (measurableSet_singleton _)]
  unfold addressMeasure
  rw [Measure.finsetSum_apply]
  simp_rw [hpiece]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ q), ENNReal.toReal_ofReal (hM q)]

end RankMeasure

section Quadratic

variable {X Y ι : Type} [MeasurableSpace Y] {k : ℕ}

private def pairEvaluation (old : Fin k → X) (addr : Y → X) (μ : Measure Y)
    (F : X → X → ℝ) : ℝ :=
  (∑ i, ∑ j, F (old i) (old j)) - 2 * (∑ i, ∫ a, F (old i) (addr a) ∂μ) +
    ∫ a, ∫ b, F (addr a) (addr b) ∂μ ∂μ

private theorem evaluate_squares (old : Fin k → X) (addr : Y → X) (μ : Measure Y)
    (s : Finset ι) (c : ι → ℝ) (f : ι → X → ℝ)
    (hf : ∀ j ∈ s, Integrable (fun a => f j (addr a)) μ) :
    pairEvaluation old addr μ (fun a b => ∑ j ∈ s, c j * f j a * f j b) =
      ∑ j ∈ s, c j * ((∑ i, f j (old i)) - ∫ a, f j (addr a) ∂μ)^2 := by
  let L := fun j => ∑ i, f j (old i)
  let M := fun j => ∫ a, f j (addr a) ∂μ
  have hinner (a : X) :
      (∫ b, (∑ j ∈ s, c j * f j a * f j (addr b)) ∂μ) =
      ∑ j ∈ s, c j * f j a * M j := by
    rw [integral_finsetSum s (fun j hj => (hf j hj).const_mul (c j * f j a))]
    simp only [integral_const_mul, M]
  have hdouble :
      (∫ a, (∑ j ∈ s, c j * f j (addr a) * M j) ∂μ) = ∑ j ∈ s, c j * M j * M j := by
    rw [integral_finsetSum s (fun j hj => ((hf j hj).const_mul (c j)).mul_const (M j))]
    simp only [integral_mul_const, integral_const_mul, M]
  have hold :
      (∑ i, ∑ b, ∑ j ∈ s, c j * f j (old i) * f j (old b)) =
      ∑ j ∈ s, c j * L j * L j := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k))) (t := s)]
    simp only [L, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  have hmix :
      (∑ i, ∑ j ∈ s, c j * f j (old i) * M j) = ∑ j ∈ s, c j * L j * M j := by
    rw [Finset.sum_comm]
    simp only [L, Finset.mul_sum, Finset.sum_mul]
  simp only [pairEvaluation, hinner, hdouble, hold, hmix]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Quadratic

section Mass

variable {k : ℕ} (D : Trial) (H : HistoryTree k)

private theorem arm_measurable {v l : ℕ} (T : MarkedSkeleton v l) (j : Fin (v+1)) :
    MeasurableSet (armSet T j) := by
  exact measurable_fst (show MeasurableSet {i : Fin (v+1) | onAncestry T j i} from
    (Set.to_countable _).measurableSet)

private theorem oneOn_rank_integrable {s : Set (TreeAddress H.vertices)} (hs : MeasurableSet s) :
    Integrable (fun a => oneOn s (choiceAddress D H.skeleton a)) (addressRankMeasure D H.skeleton) := by
  have _ := rank_finite D H.skeleton
  have ht : (fun a => oneOn s (choiceAddress D H.skeleton a)) =
      (choiceAddress D H.skeleton ⁻¹' s).indicator (fun _ => 1) := by
    funext a
    by_cases h : choiceAddress D H.skeleton a ∈ s <;> simp [oneOn, h]
  rw [ht]
  exact (integrable_const _).indicator (choiceAddress_meas D H.skeleton hs)

private theorem oneOn_rank_integral {s : Set (TreeAddress H.vertices)} (hs : MeasurableSet s) :
    (∫ a, oneOn s (choiceAddress D H.skeleton a) ∂addressRankMeasure D H.skeleton) =
      (addressMeasure D H.skeleton).real s := by
  have ht := integral_map (μ := addressRankMeasure D H.skeleton)
    (choiceAddress_meas D H.skeleton).aemeasurable (f := oneOn s)
    (measurable_const.indicator hs).aestronglyMeasurable
  rw [rank_push] at ht
  exact ht.symm.trans (integral_indicator_one hs)

private theorem cut_rank_integrable (q : Fin (H.vertices+1)) :
    Integrable (fun a => cutWeight H.skeleton q (choiceAddress D H.skeleton a))
      (addressRankMeasure D H.skeleton) := by
  exact (oneOn_rank_integrable D H (measurableSet_singleton _)).add
    (integrable_finsetSum _ (fun j _ => oneOn_rank_integrable D H (arm_measurable _ j)))

private def massDifference (f : TreeAddress H.vertices → ℝ) : ℝ :=
  (∑ i, f (terminalAddr H i)) -
    ∫ a, f (choiceAddress D H.skeleton a) ∂addressRankMeasure D H.skeleton

private theorem arm_difference (hSub : TaggedCumulantSumsOutsidePartnerCancellationStatement)
    {q j : Fin (H.vertices+1)} (hj : j ∈ children H.skeleton q) :
    massDifference D H (oneOn (armSet H.skeleton j)) = cdf D (H.skeleton.level q) := by
  unfold massDifference
  rw [oneOn_rank_integral D H (arm_measurable _ j)]
  have hOld : (∑ i, oneOn (armSet H.skeleton j) (terminalAddr H i)) =
      (subtreeLabelCount H.skeleton j : ℝ) := by
    unfold subtreeLabelCount
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : onAncestry H.skeleton j (H.skeleton.terminal i) <;>
      simp [oneOn, armSet, terminalAddr, atVertex, hi]
  rw [hOld]
  change _ - strictSubtreeCharge D H.skeleton j = _
  obtain ⟨hj0,hp⟩ := (child_spec H.skeleton).1 hj
  rw [hSub.1 D H.vertices k H.skeleton j hj0, hp]
  ring

private theorem cut_difference (hMass : ∀ j, 0 ≤ vertexCharge D H.skeleton j)
    (hSub : TaggedCumulantSumsOutsidePartnerCancellationStatement)
    (q : Fin (H.vertices+1)) (hq : H.skeleton.level q < 1) :
    massDifference D H (cutWeight H.skeleton q) =
      (children H.skeleton q).card * cdf D (H.skeleton.level q) - vertexCharge D H.skeleton q := by
  unfold massDifference cutWeight
  have hv : Integrable (fun a => vertexWeight H.skeleton q (choiceAddress D H.skeleton a))
      (addressRankMeasure D H.skeleton) := oneOn_rank_integrable D H (measurableSet_singleton _)
  have ha (j : Fin (H.vertices+1)) :
      Integrable (fun a => oneOn (armSet H.skeleton j) (choiceAddress D H.skeleton a))
        (addressRankMeasure D H.skeleton) := oneOn_rank_integrable D H (arm_measurable _ j)
  have hsum := integrable_finsetSum (children H.skeleton q) (fun j _ => ha j)
  rw [integral_add hv hsum, integral_finsetSum (children H.skeleton q) (fun j _ => ha j)]
  simp only [vertex_old_zero H q hq, zero_add]
  rw [show (∫ a, vertexWeight H.skeleton q (choiceAddress D H.skeleton a)
        ∂addressRankMeasure D H.skeleton) = vertexCharge D H.skeleton q from
      (oneOn_rank_integral D H (measurableSet_singleton _)).trans (vertex_mass D _ hMass q),
    Finset.sum_comm, sub_add_eq_sub_sub, sub_right_comm, ← Finset.sum_sub_distrib]
  change (∑ j ∈ children H.skeleton q, massDifference D H (oneOn (armSet H.skeleton j))) - _ = _
  congr 1
  rw [Finset.sum_congr rfl (fun j hj => arm_difference D H hSub hj)]
  simp

private theorem degree_eq_card (q : Fin (H.vertices+1)) (hq : H.skeleton.level q < 1) :
    outgoingCount H.skeleton q = (children H.skeleton q).card := by
  have he : Finset.univ.filter (fun i => H.skeleton.terminal i = q) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hi
    exact hq.ne (hi ▸ H.skeleton.ends i)
  simp [outgoingCount, children, he]

private def partOptions {v l : ℕ} (T : MarkedSkeleton v l) (q : Fin (v+1)) :
    Finset (Option (Fin (v+1))) :=
  insert none ((children T q).image some)

private theorem sum_partOptions {v l : ℕ} (T : MarkedSkeleton v l) (q : Fin (v+1))
    (f : Option (Fin (v+1)) → ℝ) :
    (∑ p ∈ partOptions T q, f p) = f none + ∑ j ∈ children T q, f (some j) := by
  rw [partOptions, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]

private def partWeight {v : ℕ} (p : Option (Fin (v+1))) : ℝ :=
  p.elim 1 (fun _ => -1)

private def partTest (q : Fin (H.vertices+1)) (p : Option (Fin (H.vertices+1))) :
    TreeAddress H.vertices → ℝ :=
  p.elim (cutWeight H.skeleton q) (fun j => oneOn (armSet H.skeleton j))

private theorem evaluate_tags (r : Level) :
    pairEvaluation (terminalAddr H) (choiceAddress D H.skeleton) (addressRankMeasure D H.skeleton)
      (tagProduct H r) =
      ∑ q ∈ tagVertices H r, ((massDifference D H (cutWeight H.skeleton q))^2 -
        ∑ j ∈ children H.skeleton q, (massDifference D H (oneOn (armSet H.skeleton j)))^2) := by
  let s := (tagVertices H r).sigma (partOptions H.skeleton)
  have hf : tagProduct H r = fun a b => ∑ p ∈ s, partWeight p.2 *
      partTest H p.1 p.2 a * partTest H p.1 p.2 b := by
    funext a b
    simp only [tagProduct, s, Finset.sum_sigma, sum_partOptions, partWeight, partTest,
      Option.elim_none, Option.elim_some, one_mul, neg_mul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg, cutProduct]
  rw [hf, evaluate_squares _ _ _ s (fun p => partWeight p.2) (fun p => partTest H p.1 p.2)]
  · simp only [s, Finset.sum_sigma, sum_partOptions, partWeight, partTest, Option.elim_none,
      Option.elim_some, one_mul, neg_one_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, massDifference]
  · rintro ⟨q, p⟩ _
    cases p with
    | none => exact cut_rank_integrable D H q
    | some j => exact oneOn_rank_integrable D H (arm_measurable _ j)

private theorem weighted_vertex_integral (hMass : ∀ j, 0 ≤ vertexCharge D H.skeleton j)
    (q : Fin (H.vertices+1)) :
    (∫ a, cdf D (choiceAddress D H.skeleton a).2 *
      vertexWeight H.skeleton q (choiceAddress D H.skeleton a) ∂addressRankMeasure D H.skeleton) =
      cdf D (H.skeleton.level q) * vertexCharge D H.skeleton q := by
  have hf (a : TreeAddress H.vertices) :
      cdf D a.2 * vertexWeight H.skeleton q a =
      cdf D (H.skeleton.level q) * vertexWeight H.skeleton q a := by
    by_cases h : a = atVertex H.skeleton q
    · subst a
      rfl
    · simp only [vertexWeight, oneOn, Set.indicator_apply, Set.mem_singleton_iff, h, ite_false, mul_zero]
  simp_rw [hf, integral_const_mul]
  rw [show (∫ a, vertexWeight H.skeleton q (choiceAddress D H.skeleton a)
        ∂addressRankMeasure D H.skeleton) = vertexCharge D H.skeleton q from
      (oneOn_rank_integral D H (measurableSet_singleton _)).trans (vertex_mass D _ hMass q)]

private theorem evaluate_same (hMass : ∀ j, 0 ≤ vertexCharge D H.skeleton j) (r : Level) :
    (∫ a, cdf D (choiceAddress D H.skeleton a).2 *
      tagVertexWeight H r (choiceAddress D H.skeleton a) ∂addressRankMeasure D H.skeleton) =
      ∑ q ∈ tagVertices H r, cdf D (H.skeleton.level q) * vertexCharge D H.skeleton q := by
  have hf (q : Fin (H.vertices+1)) (a : TreeAddress H.vertices) :
      cdf D a.2 * vertexWeight H.skeleton q a =
      cdf D (H.skeleton.level q) * vertexWeight H.skeleton q a := by
    by_cases h : a = atVertex H.skeleton q
    · subst a
      rfl
    · simp only [vertexWeight, oneOn, Set.indicator_apply, Set.mem_singleton_iff, h, ite_false, mul_zero]
  simp only [tagVertexWeight, Finset.mul_sum]
  rw [integral_finsetSum _]
  · exact Finset.sum_congr rfl fun q _ => weighted_vertex_integral D H hMass q
  · intro q _
    simp_rw [hf]
    exact (oneOn_rank_integrable D H (measurableSet_singleton _)).const_mul _

end Mass

private theorem restricted_mass
    (hM : AddressMassStatement)
    (hSub : TaggedCumulantSumsOutsidePartnerCancellationStatement)
    {D : Trial} {k : ℕ} {H : HistoryTree k} {A : AddressedSource D H}
    (hk : 0 < k) (h : CanonicalAppendGeometry A)
    {r : Level} (hr : r ∈ physicalInterior) (hAtom : ∀ q : Level, (freeMeasure D).real {q} = 0) :
    withinMoveIntegral (D := D) H (fun i => tagValue r (i.apply A)) = 0 := by
  let T := H.skeleton
  let μ := addressRankMeasure D T
  let addr := choiceAddress D T
  let F := tagProduct H r
  have hm := (hM D H.vertices k T hk).1
  have legal : ∀ᵐ a ∂μ, legalChoice D T a := rank_ae_legal D T
  have hold :
      (∑ i : Fin k, ∑ j : Fin k, if i = j then 0
        else if hij : i ≠ j then tagValue r (A.oldPair i j hij) else 0) =
      ∑ i : Fin k, ∑ j : Fin k, F (terminalAddr H i) (terminalAddr H j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : i = j
    · subst j
      simp only [ite_true, F, tag_diagonal H hr]
    · simpa only [he, ite_false, dite_eq_left he] using tag_old h hr i j he
  have hfresh (i : Fin k) :
      (∫ a, tagValue r (A.oldFresh i a) ∂μ) = ∫ a, F (terminalAddr H i) (addr a) ∂μ := by
    apply integral_congr_ae
    filter_upwards [legal] with a ha
    exact tag_fresh h hr i ha
  have hsep :
      (∫ a, ∫ b, tagValue r (A.separate a b) ∂μ ∂μ) = ∫ a, ∫ b, F (addr a) (addr b) ∂μ ∂μ := by
    apply integral_congr_ae
    filter_upwards [legal] with a ha
    apply integral_congr_ae
    filter_upwards [legal] with b hb
    exact tag_separate h hr ha hb
  have hsame :
      (∫ a, cdf D (addr a).2 * tagValue r (A.same a) ∂μ) =
      ∫ a, cdf D (addr a).2 * tagVertexWeight H r (addr a) ∂μ := by
    apply integral_congr_ae
    filter_upwards [legal] with a ha
    rw [tag_same h hr ha]
  have hbranch :
      (∫ a, (∫ w in {w | (addr a).2 < freeQuantile D w},
        tagValue r (A.branch a w) ∂freeRanks D.s) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [legal] with a ha
    apply integral_eq_zero_of_ae
    have hs : MeasurableSet {w | (addr a).2 < freeQuantile D w} :=
      freeQuantile_meas D (measurableSet_Ioi : MeasurableSet (Ioi (addr a).2))
    have hw : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
    filter_upwards [ae_restrict_of_ae (s := {w | (addr a).2 < freeQuantile D w}) hw,
      ae_restrict_mem (μ := freeRanks D.s) hs] with w hw hz
    exact tag_branch h r ha hw hz
  change
    (∑ i : Fin k, ∑ j : Fin k, if i = j then 0
      else if hij : i ≠ j then tagValue r (A.oldPair i j hij) else 0) -
    2 * (∑ i, ∫ a, tagValue r (A.oldFresh i a) ∂μ) +
    (∫ a, ∫ b, tagValue r (A.separate a b) ∂μ ∂μ) +
    (∫ a, cdf D (addr a).2 * tagValue r (A.same a) ∂μ) +
    (∫ a, (∫ w in {w | (addr a).2 < freeQuantile D w}, tagValue r (A.branch a w)
      ∂freeRanks D.s) ∂μ) + D.s * (∫ _ : ℝ, (0 : ℝ) ∂freeRanks D.s) = 0
  rw [hold, hsep, hsame, hbranch]
  simp only [hfresh, integral_zero, mul_zero, add_zero]
  change pairEvaluation (terminalAddr H) addr μ F + _ = _
  rw [evaluate_tags D H r, evaluate_same D H hm r, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro q hq
  have hlt : T.level q < 1 := by
    change H.skeleton.level q < 1
    rw [(Finset.mem_filter.mp hq).2.1]
    exact hr.2
  rw [cut_difference D H hm hSub q hlt]
  rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℝ => x^2) (arm_difference D H hSub hj))]
  have hv : vertexCharge D H.skeleton q =
      ((children H.skeleton q).card - 1 : ℝ) * cdf D (H.skeleton.level q) := by
    rw [vertexCharge, hAtom, zero_add, degree_eq_card H q hlt]
  rw [hv]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

end SKUpper

public theorem SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.main :
    SKUpper.AddressMassStatement → SKUpper.SourceRealizationStatement →
    SKUpper.TaggedCumulantSumsOutsidePartnerCancellationStatement →
    SKUpper.HardTrialGeometryStatement → SKUpper.MiddleTrialConstructionStatement →
    SKUpper.TaggedRestrictedMassStatement := by
  intro hMass _ hSub hHard hMiddle D K tag hTag hSec k H A hk hA r hr
  exact SKUpper.restricted_mass hMass hSub hk hA hr
    (SKUpper.tagged_trial_free_atom_zero hHard hMiddle D K tag hTag hSec)
