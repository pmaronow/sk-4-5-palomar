module
public import SKUpper.Statements.III.CompensatedSourceParts

noncomputable section
namespace SKUpper
open FourPapersCommon

private def nativePaths : {d : ℕ} → FiniteTerminalGenealogy d → List (List FieldStep)
  | _, .leaf => [[]]
  | _, .advance T => [] :: (nativePaths T).map (FieldStep.advance :: ·)
  | _, .fork T U => [] :: ((nativePaths T).map (FieldStep.left :: ·) ++
      (nativePaths U).map (FieldStep.right :: ·))

private theorem mem_nativePaths {d : ℕ} (T : FiniteTerminalGenealogy d) (p : List FieldStep) :
    p ∈ nativePaths T ↔ ∃ j, fieldNodeDepth T p = some j := by
  induction T generalizing p with
  | leaf =>
    cases p <;> simp [nativePaths, fieldNodeDepth]
  | advance T ih =>
    cases p with
    | nil => simp [nativePaths, fieldNodeDepth]
    | cons s p =>
      cases s <;> simp [nativePaths, fieldNodeDepth, ih]
  | fork T U ihT ihU =>
    cases p with
    | nil => simp [nativePaths, fieldNodeDepth]
    | cons s p =>
      cases s <;> simp [nativePaths, fieldNodeDepth, ihT, ihU]

private theorem native_depth_nil {d : ℕ} (T : FiniteTerminalGenealogy d) :
    fieldNodeDepth T [] = some d := by
  cases T <;> rfl

private theorem native_prefix {d j : ℕ} (T : FiniteTerminalGenealogy d)
    {p q : List FieldStep} (hpq : p <+: q) (hq : fieldNodeDepth T q = some j) :
    ∃ i, fieldNodeDepth T p = some i ∧ j ≤ i ∧ i ≤ d := by
  induction T generalizing p q j with
  | leaf =>
    cases q with
    | nil =>
      have ep := List.prefix_nil.mp hpq
      subst p
      simp_all [fieldNodeDepth]
    | cons s q => simp [fieldNodeDepth] at hq
  | @advance d T ih =>
    cases q with
    | nil =>
      have ep := List.prefix_nil.mp hpq
      subst p
      simp_all [fieldNodeDepth]
    | cons s q =>
      cases s <;> simp only [fieldNodeDepth] at hq
      case advance =>
        cases p with
        | nil =>
          obtain ⟨i, _, hji, hid⟩ := ih (show q <+: q from ⟨[], by simp⟩) hq
          exact ⟨d + 1, rfl, by omega, le_rfl⟩
        | cons s p =>
          obtain ⟨he, h⟩ := List.cons_prefix_cons.mp hpq
          subst s
          obtain ⟨i, hi, hji, hid⟩ := ih h hq
          exact ⟨i, hi, hji, by omega⟩
      all_goals contradiction
  | @fork d T U ihT ihU =>
    cases q with
    | nil =>
      have ep := List.prefix_nil.mp hpq
      subst p
      simp_all [fieldNodeDepth]
    | cons s q =>
      cases s <;> simp only [fieldNodeDepth] at hq
      case left =>
        cases p with
        | nil =>
          obtain ⟨i, _, hji, hid⟩ := ihT (show q <+: q from ⟨[], by simp⟩) hq
          exact ⟨d, rfl, hji.trans hid, le_rfl⟩
        | cons s p =>
          obtain ⟨he, h⟩ := List.cons_prefix_cons.mp hpq
          subst s
          exact ihT h hq
      case right =>
        cases p with
        | nil =>
          obtain ⟨i, _, hji, hid⟩ := ihU (show q <+: q from ⟨[], by simp⟩) hq
          exact ⟨d, rfl, hji.trans hid, le_rfl⟩
        | cons s p =>
          obtain ⟨he, h⟩ := List.cons_prefix_cons.mp hpq
          subst s
          exact ihU h hq
      all_goals contradiction

private theorem native_terminal {d j : ℕ} (T : FiniteTerminalGenealogy d)
    {p : List FieldStep} (hp : fieldNodeDepth T p = some j) :
    ∃ a : SpinAddress T, p <+: terminalNode T a ∧
      fieldNodeDepth T (terminalNode T a) = some 0 := by
  induction T generalizing p j with
  | leaf =>
    cases p with
    | nil => exact ⟨(), List.nil_prefix, rfl⟩
    | cons s p => simp [fieldNodeDepth] at hp
  | advance T ih =>
    cases p with
    | nil =>
      obtain ⟨a, _, ha⟩ := ih (native_depth_nil _)
      exact ⟨a, List.nil_prefix, ha⟩
    | cons s p =>
      cases s <;> simp only [fieldNodeDepth] at hp
      case advance =>
        obtain ⟨a, ha, hz⟩ := ih hp
        exact ⟨a, List.cons_prefix_cons.mpr ⟨rfl, ha⟩, hz⟩
      all_goals contradiction
  | fork T U ihT ihU =>
    cases p with
    | nil =>
      obtain ⟨a, _, ha⟩ := ihT (native_depth_nil _)
      exact ⟨Sum.inl a, List.nil_prefix, ha⟩
    | cons s p =>
      cases s <;> simp only [fieldNodeDepth] at hp
      case left =>
        obtain ⟨a, ha, hz⟩ := ihT hp
        exact ⟨Sum.inl a, List.cons_prefix_cons.mpr ⟨rfl, ha⟩, hz⟩
      case right =>
        obtain ⟨a, ha, hz⟩ := ihU hp
        exact ⟨Sum.inr a, List.cons_prefix_cons.mpr ⟨rfl, ha⟩, hz⟩
      all_goals contradiction

private theorem native_terminal_depth {d : ℕ} (T : FiniteTerminalGenealogy d) (a : SpinAddress T) :
    fieldNodeDepth T (terminalNode T a) = some 0 := by
  induction T with
  | leaf => rfl
  | advance T ih => exact ih a
  | fork T U ihT ihU =>
    cases a with
    | inl a => exact ihT a
    | inr a => exact ihU a

private def pathLevel {k : ℕ} (G : OriginalTree k) (p : List FieldStep) : Level :=
  G.level ((fieldNodeDepth G.tree p).getD 0)

private theorem pathLevel_of_depth {k j : ℕ} (G : OriginalTree k) {p : List FieldStep}
    (h : fieldNodeDepth G.tree p = some j) : pathLevel G p = G.level j := by
  simp [pathLevel, h]

private theorem pathLevel_mono {k j : ℕ} (G : OriginalTree k) {p q : List FieldStep}
    (hpq : p <+: q) (hq : fieldNodeDepth G.tree q = some j) :
    pathLevel G p ≤ pathLevel G q := by
  obtain ⟨i, hi, hji, _⟩ := native_prefix G.tree hpq hq
  rw [pathLevel_of_depth G hi, pathLevel_of_depth G hq]
  exact G.schedule.1 hji

private theorem shortestPrefix_exists (f : List FieldStep → Level) (p : List FieldStep) :
    ∃ r, r <+: p ∧ f r = f p ∧ ∀ s, s <+: p → f s = f p → r.length ≤ s.length := by
  classical
  have h : ∃ n, n ≤ p.length ∧ f (p.take n) = f p :=
    ⟨p.length, le_rfl, by simp⟩
  obtain ⟨hle, he⟩ := Nat.find_spec h
  refine ⟨p.take (Nat.find h), List.take_prefix _ _, he, ?_⟩
  intro s hs ht
  have hn := Nat.find_min' h ⟨hs.length_le, (List.prefix_iff_eq_take.mp hs) ▸ ht⟩
  simpa [List.length_take, min_eq_left hle] using hn

private def representative {k : ℕ} (G : OriginalTree k) (p : List FieldStep) : List FieldStep :=
  (shortestPrefix_exists (pathLevel G) p).choose

private theorem representative_prefix {k : ℕ} (G : OriginalTree k) (p : List FieldStep) :
    representative G p <+: p :=
  (shortestPrefix_exists (pathLevel G) p).choose_spec.1

private theorem representative_level {k : ℕ} (G : OriginalTree k) (p : List FieldStep) :
    pathLevel G (representative G p) = pathLevel G p :=
  (shortestPrefix_exists (pathLevel G) p).choose_spec.2.1

private theorem representative_min {k : ℕ} (G : OriginalTree k) {p s : List FieldStep}
    (hs : s <+: p) (ht : pathLevel G s = pathLevel G p) :
    (representative G p).length ≤ s.length :=
  (shortestPrefix_exists (pathLevel G) p).choose_spec.2.2 s hs ht

private theorem prefix_length_compare {p q s : List FieldStep} (hp : p <+: s) (hq : q <+: s)
    (h : p.length ≤ q.length) : p <+: q := by
  rw [List.prefix_iff_eq_take.mp hp, List.prefix_iff_eq_take.mp hq]
  exact List.take_prefix_take_left h

private theorem representative_eq_of_prefix {k : ℕ} (G : OriginalTree k) {p q : List FieldStep}
    (hpq : p <+: q) (he : pathLevel G p = pathLevel G q) :
    representative G p = representative G q := by
  have h₁ := (representative_prefix G p).trans hpq
  have h₂ := representative_prefix G q
  have h₃ := representative_min G h₁ ((representative_level G p).trans he)
  have h₄ := prefix_length_compare h₂ hpq (h₃.trans (representative_prefix G p).length_le)
  symm
  apply (prefix_length_compare h₂ h₁ h₃).eq_of_length_le
  exact representative_min G h₄ ((representative_level G q).trans he.symm)

private theorem representative_idem {k : ℕ} (G : OriginalTree k) (p : List FieldStep) :
    representative G (representative G p) = representative G p :=
  representative_eq_of_prefix G (representative_prefix G p) (representative_level G p)

private theorem representative_nil {k : ℕ} (G : OriginalTree k) :
    representative G [] = [] :=
  List.prefix_nil.mp (representative_prefix G [])

private theorem representative_strict {k j : ℕ} (G : OriginalTree k) {p : List FieldStep}
    (s : FieldStep) (hp : fieldNodeDepth G.tree p = some j)
    (hlt : pathLevel G p < pathLevel G (p ++ [s])) :
    representative G (p ++ [s]) = p ++ [s] := by
  have h₁ := representative_prefix G (p ++ [s])
  apply h₁.eq_of_length_le
  by_contra! h
  have h₂ : (representative G (p ++ [s])).length ≤ p.length := by simpa using h
  have hm := pathLevel_mono G (prefix_length_compare h₁
    (show p <+: p ++ [s] from ⟨[s], rfl⟩) h₂) hp
  rw [representative_level] at hm
  exact (not_le_of_gt hlt) hm

private def stepDigit : FieldStep → ℕ
  | .advance => 1
  | .left => 2
  | .right => 3

private def pathCode : List FieldStep → ℕ
  | [] => 0
  | s :: p => stepDigit s + 4 * pathCode p

private theorem pathCode_inj : Function.Injective pathCode := by
  intro p
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => rfl
    | cons s q =>
      cases s <;> simp only [pathCode, stepDigit] at h <;> omega
  | cons s p ih =>
    intro q h
    cases q with
    | nil =>
      cases s <;> simp only [pathCode, stepDigit] at h <;> omega
    | cons t q =>
      cases s <;> cases t <;> simp only [pathCode, stepDigit] at h <;>
        first | omega | exact congrArg _ (ih (by omega))

private theorem pathCode_le {p q : List FieldStep} (h : p <+: q) :
    pathCode p ≤ pathCode q := by
  induction p generalizing q with
  | nil => exact Nat.zero_le _
  | cons s p ih =>
    cases q with
    | nil => simp at h
    | cons t q =>
      obtain ⟨he, hp⟩ := List.cons_prefix_cons.mp h
      subst t
      have := ih hp
      simp only [pathCode]
      omega

private def vertexCodes {k : ℕ} (G : OriginalTree k) : Finset ℕ := by
  classical
  exact ((nativePaths G.tree).filter (fun p => representative G p = p)).toFinset.image pathCode

private theorem mem_vertexCodes {k : ℕ} (G : OriginalTree k) (n : ℕ) :
    n ∈ vertexCodes G ↔ ∃ p, (∃ j, fieldNodeDepth G.tree p = some j) ∧
      representative G p = p ∧ pathCode p = n := by
  classical
  simp only [vertexCodes, Finset.mem_image, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq, mem_nativePaths, and_assoc]

private theorem first_strict_edge {k j : ℕ} (G : OriginalTree k) {p : List FieldStep}
    (suffix : List FieldStep) (hq : fieldNodeDepth G.tree (p ++ suffix) = some j)
    (hlt : pathLevel G p < pathLevel G (p ++ suffix)) :
    ∃ r s, p <+: r ∧ (∃ i, fieldNodeDepth G.tree (r ++ [s]) = some i) ∧
      pathLevel G r = pathLevel G p ∧ pathLevel G r < pathLevel G (r ++ [s]) := by
  induction suffix using List.reverseRecOn generalizing j with
  | nil => simp at hlt
  | append_singleton suffix s ih =>
    rw [← List.append_assoc] at hq hlt
    obtain ⟨i, hi, _, _⟩ := native_prefix G.tree (show p ++ suffix <+: _ from ⟨[s], rfl⟩) hq
    by_cases he : pathLevel G p < pathLevel G (p ++ suffix)
    · exact ih hi he
    · have he' : pathLevel G (p ++ suffix) = pathLevel G p :=
        le_antisymm (le_of_not_gt he) (pathLevel_mono G ⟨suffix, rfl⟩ hi)
      exact ⟨p ++ suffix, s, ⟨suffix, rfl⟩, ⟨j, hq⟩, he', he' ▸ hlt⟩

private theorem vertexContraction {k : ℕ} (G : OriginalTree k) :
    ∃ (v : ℕ) (T : MarkedSkeleton v k) (C : FieldContraction T G),
      ∀ p, (∃ j, fieldNodeDepth G.tree p = some j) →
        C.point p = ((C.point p).1, T.level (C.point p).1) := by
  classical
  have hzero : 0 ∈ vertexCodes G :=
    (mem_vertexCodes G 0).mpr ⟨[], ⟨_, native_depth_nil _⟩, representative_nil G, rfl⟩
  let v := (vertexCodes G).card - 1
  have hc : (vertexCodes G).card = v + 1 := by
    have := Finset.card_pos.mpr ⟨0, hzero⟩
    dsimp [v]
    omega
  let e := (vertexCodes G).orderIsoOfFin hc
  let path (i : Fin (v + 1)) : List FieldStep := ((mem_vertexCodes G _).mp (e i).property).choose
  have hpath (i : Fin (v + 1)) :
      (∃ j, fieldNodeDepth G.tree (path i) = some j) ∧ representative G (path i) = path i ∧
        pathCode (path i) = (e i).val :=
    ((mem_vertexCodes G _).mp (e i).property).choose_spec
  let idx (p : List FieldStep) : Fin (v + 1) :=
    if h : pathCode (representative G p) ∈ vertexCodes G then
      e.symm ⟨_, h⟩
    else 0
  have hidx (p : List FieldStep) (hp : ∃ j, fieldNodeDepth G.tree p = some j) :
      path (idx p) = representative G p := by
    obtain ⟨j, hj⟩ := hp
    obtain ⟨i, hi, _, _⟩ := native_prefix G.tree (representative_prefix G p) hj
    have h : pathCode (representative G p) ∈ vertexCodes G :=
      (mem_vertexCodes G _).mpr ⟨_, ⟨i, hi⟩, representative_idem G p, rfl⟩
    apply pathCode_inj
    rw [(hpath (idx p)).2.2]
    simp [idx, h]
  have hcode (p : List FieldStep) (i : Fin (v + 1)) (hp : path i = representative G p) :
      idx p = i := by
    have he := (hpath i).2.2
    rw [hp] at he
    have h : pathCode (representative G p) ∈ vertexCodes G := he ▸ (e i).property
    have hs : (⟨pathCode (representative G p), h⟩ : vertexCodes G) = e i :=
      Subtype.ext he
    simp [idx, h, hs]
  have hpath_zero : path 0 = [] := by
    apply pathCode_inj
    change pathCode (path 0) = 0
    rw [(hpath 0).2.2]
    have hle : e 0 ≤ ⟨0, hzero⟩ := by
      have hk : 0 ≤ e.symm ⟨0, hzero⟩ := Fin.zero_le _
      simpa only [OrderIso.apply_symm_apply] using e.monotone hk
    exact Nat.eq_zero_of_le_zero hle
  have hidx_zero : idx [] = 0 := hcode _ _ (hpath_zero.trans (representative_nil G).symm)
  have hidx_path (i : Fin (v + 1)) : idx (path i) = i :=
    hcode _ _ (hpath i).2.1.symm
  have hidx_level (p : List FieldStep) (hp : ∃ j, fieldNodeDepth G.tree p = some j) :
      pathLevel G (path (idx p)) = pathLevel G p := by
    rw [hidx p hp, representative_level]
  have hpath_level_zero : pathLevel G (path 0) = 0 := by
    rw [hpath_zero, pathLevel_of_depth G (native_depth_nil _), G.schedule.2.2]
  have hterm (a : Fin k) : pathLevel G (terminalNode G.tree (G.labels a)) = 1 := by
    rw [pathLevel_of_depth G (native_terminal_depth _ _), G.schedule.2.1]
  let T : MarkedSkeleton v k :=
    { level := fun i => pathLevel G (path i)
      parent := fun i => idx (path i).dropLast
      terminal := fun a => idx (terminalNode G.tree (G.labels a))
      rootLevel := hpath_level_zero
      rootParent := by rw [hpath_zero, List.dropLast_nil, hidx_zero]
      parentEarlier := by
        intro i hne
        have hpne : path i ≠ [] := by
          intro he
          apply hne
          rw [← hidx_path i, he, hidx_zero]
        let p := path i
        let q := p.dropLast
        have hqp : q <+: p := List.dropLast_prefix _
        obtain ⟨j, hj⟩ := (hpath i).1
        obtain ⟨d, hd, _, _⟩ := native_prefix G.tree hqp hj
        have hshort : q.length < p.length := by
          simp only [q, List.length_dropLast]
          have : p.length ≠ 0 := by simpa using hpne
          omega
        have hlt : pathLevel G q < pathLevel G p := by
          refine lt_of_le_of_ne (pathLevel_mono G hqp hj) ?_
          intro he
          have hm := representative_min G hqp he
          rw [show p = path i from rfl, (hpath i).2.1] at hm
          exact (not_le_of_gt hshort) hm
        refine ⟨?_, (hidx_level _ ⟨d, hd⟩).trans_lt hlt⟩
        have hpp : path (idx q) <+: p := by
          rw [hidx _ ⟨d, hd⟩]
          exact (representative_prefix G q).trans hqp
        have hsub : idx q ≠ i := by
          intro he
          exact hlt.ne ((hidx_level _ ⟨d, hd⟩).symm.trans (congrArg (pathLevel G ∘ path) he))
        apply lt_of_le_of_ne _ hsub
        apply e.le_iff_le.mp
        change (e (idx q)).val ≤ (e i).val
        rw [← (hpath (idx q)).2.2, ← (hpath i).2.2]
        exact pathCode_le hpp
      ends := by
        intro a
        exact (hidx_level _ ⟨0, native_terminal_depth _ _⟩).trans (hterm a)
      continues := by
        intro i hlt
        obtain ⟨j, hj⟩ := (hpath i).1
        obtain ⟨a, ⟨suffix, hsuffix⟩, hz⟩ := native_terminal _ hj
        rw [← hsuffix] at hz
        have htop : pathLevel G (path i ++ suffix) = 1 :=
          (pathLevel_of_depth G hz).trans G.schedule.2.1
        obtain ⟨r, s, hp, ⟨d, hd⟩, he, hlt'⟩ :=
          first_strict_edge G suffix hz (htop.symm ▸ hlt)
        obtain ⟨b, hb, _, _⟩ := native_prefix G.tree (show r <+: r ++ [s] from ⟨[s], rfl⟩) hd
        let child := idx (r ++ [s])
        have hchild : path child = r ++ [s] :=
          (hidx _ ⟨d, hd⟩).trans (representative_strict G s hb hlt')
        refine ⟨child, ?_, ?_⟩
        · intro hc
          rw [hc, hpath_zero] at hchild
          simp at hchild
        · rw [hchild, List.dropLast_concat]
          apply hcode
          rw [← representative_eq_of_prefix G hp he.symm, (hpath i).2.1]
      occupied := by
        intro i hi
        obtain ⟨d, hd⟩ := (hpath i).1
        obtain ⟨a, ha, hz⟩ := native_terminal _ hd
        let b := G.labels.symm a
        have hab : G.labels b = a := G.labels.apply_symm_apply a
        refine ⟨b, ?_⟩
        rw [hab]
        apply hcode
        have ht := (pathLevel_of_depth G hz).trans G.schedule.2.1
        rw [← representative_eq_of_prefix G ha (hi.trans ht.symm), (hpath i).2.1] }
  let C : FieldContraction T G :=
    { point := fun p => (idx p, T.level (idx p))
      root := by rw [hidx_zero, T.rootLevel]
      location := by
        intro p j hp
        exact ⟨Or.inl rfl, (hidx_level p ⟨j, hp⟩).trans (pathLevel_of_depth G hp)⟩
      onto := by
        intro i
        obtain ⟨j, hj⟩ := (hpath i).1
        exact ⟨path i, j, hj, by rw [hidx_path]⟩
      edge := by
        intro p s j j' hp hq
        have hpq : p <+: p ++ [s] := ⟨[s], rfl⟩
        rw [← pathLevel_of_depth G hp, ← pathLevel_of_depth G hq]
        split
        next he =>
          have h := hcode (p ++ [s]) (idx p)
            ((hidx p ⟨j, hp⟩).trans (representative_eq_of_prefix G hpq he))
          rw [h]
        next he =>
          have hlt := lt_of_le_of_ne (pathLevel_mono G hpq hq) he
          have hqpath : path (idx (p ++ [s])) = p ++ [s] :=
            (hidx _ ⟨j', hq⟩).trans (representative_strict G s hp hlt)
          refine ⟨?_, Or.inr ⟨rfl, ?_, ?_⟩⟩
          · exact (hidx_level _ ⟨j, hp⟩).trans_lt (hlt.trans_le (hidx_level _ ⟨j', hq⟩).ge)
          · intro heq
            change idx (p ++ [s]) = 0 at heq
            rw [heq, hpath_zero] at hqpath
            simp at hqpath
          · change idx (path (idx (p ++ [s]))).dropLast = idx p
            rw [hqpath, List.dropLast_concat]
      zeroOnly := by
        intro p q j j' hp hq he
        have he' : idx p = idx q := congrArg Prod.fst he
        have hrep : representative G p = representative G q :=
          (hidx _ ⟨j, hp⟩).symm.trans ((congrArg path he').trans (hidx _ ⟨j', hq⟩))
        obtain ⟨a, ha⟩ := representative_prefix G p
        obtain ⟨b, hb⟩ := representative_prefix G q
        obtain ⟨d, hd, _, _⟩ := native_prefix G.tree (representative_prefix G p) hp
        refine ⟨representative G p, a, b, d, ha.symm, (hrep ▸ hb).symm, hd, ?_, ?_⟩
        · rw [← pathLevel_of_depth G hd, representative_level, pathLevel_of_depth G hp]
        · rw [← pathLevel_of_depth G hd, hrep, representative_level, pathLevel_of_depth G hq]
      terminals := by
        intro a
        exact congrArg (idx (terminalNode G.tree (G.labels a)), ·) (T.ends a) }
  exact ⟨v, T, C, fun _ _ => rfl⟩

private theorem prescribedHistoryExistence_of_contraction : PrescribedHistoryExistenceStatement := by
  intro k t G paths _ valid
  obtain ⟨v, T, C, hvertex⟩ := vertexContraction G
  let mark (h : Fin t) : HistoryMark v := ⟨h.val, none, (C.point (paths h)).1⟩
  let H : HistoryTree k :=
    { original := G
      vertices := v
      skeleton := T
      contraction := C
      vertexKey := Fin.val
      vertexKeyInjective := fun _ _ => Fin.ext
      nextMark := t
      marks := List.ofFn mark
      marksNodup := List.nodup_ofFn_ofInjective (fun _ _ e =>
        Fin.ext (congrArg HistoryMark.name e))
      marksBelow := by
        intro M hM
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
        exact i.isLt
      marksNamed := by
        intro M hM N hN hname
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hN
        exact congrArg mark (Fin.ext hname) }
  refine ⟨H, rfl, rfl, ?_, ?_⟩
  · intro h
    exact ⟨mark h, List.mem_ofFn.mpr ⟨h, rfl⟩, rfl, rfl, hvertex (paths h) (valid h)⟩
  · intro M hM
    obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hM
    exact ⟨h, rfl, rfl, hvertex (paths h) (valid h)⟩

end SKUpper

namespace SKUpper

private theorem history_arity_pos {k : ℕ} (H : HistoryTree k) : 0 < k := by
  obtain ⟨a, _, _⟩ := native_terminal H.original.tree (native_depth_nil _)
  exact Nat.zero_lt_of_lt (H.original.labels.symm a).isLt

private def oldPairAppend {k : ℕ} (H : HistoryTree k) (i j : Fin k) (hne : i ≠ j) :
    AddressedAppend H where
  arity := k
  after := { H with
    nextMark := H.nextMark + 2
    marksBelow := fun M hM => by
      have := H.marksBelow M hM
      omega }
  keep :=
    { spin := id
      spin_injective := Function.injective_id
      vertex := id
      vertex_key := fun _ => rfl
      point := id
      point_injective := fun _ _ _ _ h => h
      keep_vertex := fun _ => rfl
      same_time := fun _ _ => rfl
      legality := fun _ h => h
      ancestry := fun _ _ _ _ => rfl
      terminals := fun _ => rfl }
  first := i
  second := j
  distinct := hne
  exhaustive := fun a => Or.inl ⟨a, rfl⟩

private theorem oldPairAppend_geometry {k : ℕ} (H : HistoryTree k) (i j : Fin k)
    (hne : i ≠ j) :
    let B := oldPairAppend H i j hne
    B.first = B.keep.spin i ∧ B.second = B.keep.spin j ∧
      OnlyAppendVertices B [] [] ∧ AppendMarks B [] := by
  refine ⟨rfl, rfl, fun a => Or.inl ⟨a, rfl⟩, rfl, ?_⟩
  change H.marks = (H.marks.map fun m => ⟨m.name, m.rank, m.vertex⟩) ++ []
  have h : (fun m : HistoryMark H.vertices => (⟨m.name, m.rank, m.vertex⟩ : HistoryMark H.vertices)) = id := by
    funext m
    cases m
    rfl
  rw [h, List.map_id, List.append_nil]

end SKUpper

namespace SKUpper
open MeasureTheory Set
open scoped BigOperators ENNReal

private theorem finiteAddressRanks {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    IsFiniteMeasure (addressRankMeasure D T) := by
  classical
  let _ : IsFiniteMeasure (freeRanks D.s) := Real.isFiniteMeasure_restrict_Ioo _ _
  constructor
  rw [addressRankMeasure, Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (measure_lt_top (Measure.dirac _) _), measure_lt_top _ _⟩

private theorem measurableChoiceAddress {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    Measurable (choiceAddress D T) := by
  apply Measurable.sumElim
  · exact measurable_of_finite _
  · exact measurable_fst.prodMk
      ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp measurable_snd)

private theorem integrable_of_measurable_bounded
    {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (h : ∃ c, ∀ x, |f x| ≤ c) : Integrable f μ := by
  obtain ⟨c, hc⟩ := h
  exact (integrable_const c).mono' hf.aestronglyMeasurable
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hc x)

private theorem rankedSourceIntegrable_of_measurable_bounded {v k : ℕ} (D : Trial)
    (T : MarkedSkeleton v k) (F : RankedSourceTests v k)
    (ho : ∀ i, Measurable (F.oldFresh i) ∧ ∃ c, ∀ x, |F.oldFresh i x| ≤ c)
    (hs : Measurable (Function.uncurry F.separate) ∧
      ∃ c, ∀ x, |Function.uncurry F.separate x| ≤ c)
    (hm : Measurable F.same ∧ ∃ c, ∀ x, |F.same x| ≤ c)
    (hb : Measurable (Function.uncurry F.branch) ∧
      ∃ c, ∀ x, |Function.uncurry F.branch x| ≤ c)
    (hi : Measurable F.independent ∧ ∃ c, ∀ x, |F.independent x| ≤ c) :
    RankedSourceIntegrable D T F := by
  classical
  let ω := addressRankMeasure D T
  let _ : IsFiniteMeasure ω := finiteAddressRanks D T
  let _ : IsFiniteMeasure (freeRanks D.s) := Real.isFiniteMeasure_restrict_Ioo _ _
  refine ⟨fun i => integrable_of_measurable_bounded ω (ho i).1 (ho i).2,
    integrable_of_measurable_bounded (ω.prod ω) hs.1 hs.2, ?_, ?_,
    integrable_of_measurable_bounded _ hi.1 hi.2⟩
  · have hcm : Measurable (fun x => cdf D (choiceAddress D T x).2) :=
      (Paper.parisiCDF_measurable D.profile.val).comp
        (measurable_subtype_coe.comp (measurable_snd.comp (measurableChoiceAddress D T)))
    apply integrable_of_measurable_bounded ω (hcm.mul hm.1)
    obtain ⟨c, hc⟩ := hm.2
    refine ⟨c, fun x => ?_⟩
    have hnonneg : 0 ≤ cdf D (choiceAddress D T x).2 := Paper.parisiCDF_nonneg D.profile.val _
    rw [Pi.mul_apply, abs_mul, abs_of_nonneg hnonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one D.profile.val _)).trans (hc x)
  · have hlt : MeasurableSet {p : AddressChoice v × ℝ |
        (choiceAddress D T p.1).2 < freeQuantile D p.2} :=
      measurableSet_lt ((measurable_snd.comp (measurableChoiceAddress D T)).comp measurable_fst)
        ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp measurable_snd)
    apply integrable_of_measurable_bounded (ω.prod (freeRanks D.s))
      (hb.1.piecewise hlt measurable_const)
    obtain ⟨c, hc⟩ := hb.2
    refine ⟨max c 0, fun x => ?_⟩
    by_cases h : (choiceAddress D T x.1).2 < freeQuantile D x.2
    · simpa [Set.piecewise, h] using (hc x).trans (le_max_left c 0)
    · simp [Set.piecewise, h]

end SKUpper

namespace SKUpper
open FourPapersCommon Set

private theorem contract_strict_child {v k j j' : ℕ} {G : OriginalTree k}
    {T : MarkedSkeleton v k} (C : FieldContraction T G)
    (hv : ∀ p, (∃ d, fieldNodeDepth G.tree p = some d) →
      C.point p = ((C.point p).1, T.level (C.point p).1))
    {p : List FieldStep} (s : FieldStep)
    (hp : fieldNodeDepth G.tree p = some j)
    (hq : fieldNodeDepth G.tree (p ++ [s]) = some j') (hlt : G.level j < G.level j') :
    (C.point (p ++ [s])).1 ≠ 0 ∧ T.parent (C.point (p ++ [s])).1 = (C.point p).1 := by
  have he := C.edge p s j j' hp hq
  rw [ite_eq_right hlt.ne] at he
  rcases he.2 with hsame | ⟨_, hne, hpar⟩
  · have h₁ := (C.location p j hp).2
    have h₂ := (C.location (p ++ [s]) j' hq).2
    have h₃ := congrArg Prod.snd (hv p ⟨_, hp⟩)
    have h₄ := congrArg Prod.snd (hv (p ++ [s]) ⟨_, hq⟩)
    exact (hlt.ne (h₁.symm.trans (h₃.trans ((congrArg T.level hsame).trans
      (h₄.symm.trans h₂))))).elim
  · exact ⟨hne, hpar⟩

private theorem ascend_parent {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v + 1)) (n : ℕ) :
    ascend T i (n + 1) = ascend T (T.parent i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T.parent (ascend T i (n + 1)) = T.parent (ascend T (T.parent i) n)
    rw [ih]

private theorem ascend_level_le {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v + 1)) (n : ℕ) :
    T.level (ascend T i n) ≤ T.level i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    let j := ascend T i n
    change T.level (T.parent j) ≤ T.level i
    change T.level j ≤ T.level i at ih
    by_cases h : j = 0
    · simpa only [h, T.rootParent] using ih
    · exact (T.parentEarlier j h).2.le.trans ih

private theorem siblingMeet {v k : ℕ} (T : MarkedSkeleton v k) {i j z : Fin (v + 1)}
    (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) (hpi : T.parent i = z) (hpj : T.parent j = z)
    (hli : T.level i = 1) (hlj : T.level j = 1) (hlz : T.level z < 1) :
    addressMeet T (i, 1) (j, 1) = T.level z := by
  classical
  have notAncestry {a b : Fin (v + 1)} (hne : a ≠ b) (ha : T.level a = 1)
      (hb : T.parent b = z) : ¬ onAncestry T a b := by
    rintro ⟨n, _, hn⟩
    cases n with
    | zero => exact hne hn.symm
    | succ n =>
      rw [ascend_parent, hb] at hn
      have h := ascend_level_le T z n
      rw [hn, ha] at h
      exact (not_le_of_gt hlz) h
  have hzi : onAncestry T z i := ⟨1, by
    have hn := i.isLt
    have hp : i.val ≠ 0 := fun e => hi (Fin.ext e)
    omega, hpi⟩
  have hzj : onAncestry T z j := ⟨1, by
    have hn := j.isLt
    have hp : j.val ≠ 0 := fun e => hj (Fin.ext e)
    omega, hpj⟩
  unfold addressMeet
  simp only [ite_eq_right hij, ite_eq_right (notAncestry hij hli hpj), ite_eq_right (notAncestry hij.symm hlj hpi)]
  let S : Set ℝ := {r | ∃ a, onAncestry T a i ∧ onAncestry T a j ∧ r = (T.level a : ℝ)}
  have hmem : (T.level z : ℝ) ∈ S := ⟨z, hzi, hzj, rfl⟩
  have hbound : ∀ r ∈ S, r ≤ (T.level z : ℝ) := by
    rintro r ⟨a, ⟨n, _, hn⟩, haj, rfl⟩
    cases n with
    | zero =>
      change i = a at hn
      subst a
      exact (notAncestry hij hli hpj haj).elim
    | succ n =>
      rw [ascend_parent, hpi] at hn
      change T.level a ≤ T.level z
      simpa only [hn] using ascend_level_le T z n
  have hsup : sSup S = (T.level z : ℝ) :=
    le_antisymm (csSup_le ⟨_, hmem⟩ hbound) (le_csSup ⟨_, hbound⟩ hmem)
  change projIcc 0 1 _ (sSup S) = T.level z
  rw [hsup, projIcc_of_mem _ (T.level z).property]

private def pairNative : FiniteTerminalGenealogy 2 :=
  .advance (.fork (.advance .leaf) (.advance .leaf))

private def pairLevels (q : Level) : ℕ → Level
  | 0 => 1
  | 1 => q
  | _ + 2 => 0

private def pairOriginal (q : Level) : OriginalTree 2 where
  depth := 2
  tree := pairNative
  level := pairLevels q
  schedule := by
    refine ⟨antitone_nat_of_succ_le fun n => ?_, rfl, rfl⟩
    rcases n with _ | _ | n
    · exact q.property.2
    · exact q.property.1
    · exact le_rfl
  labels :=
    { toFun := Fin.cases (Sum.inl ()) (fun _ => Sum.inr ())
      invFun := Sum.elim (fun _ => 0) (fun _ => 1)
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        intro a
        change Unit ⊕ Unit at a
        rcases a with ⟨⟩ | ⟨⟩ <;> rfl }

private theorem pairPath_cases {p : List FieldStep} {j : ℕ}
    (h : fieldNodeDepth pairNative p = some j) :
    p = [] ∨ p = [.advance] ∨ p = [.advance, .left] ∨ p = [.advance, .right] ∨
      p = [.advance, .left, .advance] ∨ p = [.advance, .right, .advance] := by
  have hp := (mem_nativePaths pairNative p).mpr ⟨j, h⟩
  simpa [pairNative, nativePaths, or_comm, or_left_comm, or_assoc] using hp

private theorem pairCommon_prefix {p : List FieldStep} {j : ℕ}
    (h : fieldNodeDepth pairNative p = some j)
    (hL : p <+: [.advance, .left, .advance]) (hR : p <+: [.advance, .right, .advance]) :
    j = 2 ∨ j = 1 := by
  rcases pairPath_cases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Option.some.inj h).symm
  · exact Or.inr (Option.some.inj h).symm
  · simp at hR
  · simp at hL
  · simp at hR
  · simp at hL

private theorem independentPairHistory_exists (q : Level) (rank : ℝ) :
    ∃ (J : HistoryTree 2) (z : Fin (J.vertices + 1)), J.original = pairOriginal q ∧
      J.skeleton.level z = q ∧
      addressMeet J.skeleton (J.skeleton.terminal 0, 1) (J.skeleton.terminal 1, 1) = q ∧
      (∀ i, i = 0 ∨ i = z ∨ i = J.skeleton.terminal 0 ∨ i = J.skeleton.terminal 1) ∧
      J.nextMark = 1 ∧ J.marks = [⟨0, some rank, z⟩] := by
  let G := pairOriginal q
  obtain ⟨v, T, C, hv⟩ := vertexContraction G
  let z := (C.point [.advance]).1
  let a := T.terminal 0
  let b := T.terminal 1
  have hL : C.point [.advance, .left, .advance] = (a, 1) := C.terminals 0
  have hR : C.point [.advance, .right, .advance] = (b, 1) := C.terminals 1
  have hz : T.level z = q := by
    exact (congrArg Prod.snd (hv [.advance] ⟨1, rfl⟩)).symm.trans
      ((C.location [.advance] 1 rfl).2)
  have hL' : C.point [.advance, .left] = C.point [.advance] := by
    simpa only [ite_true, List.cons_append, List.nil_append] using C.edge [.advance] .left 1 1 rfl rfl
  have hR' : C.point [.advance, .right] = C.point [.advance] := by
    simpa only [ite_true, List.cons_append, List.nil_append] using C.edge [.advance] .right 1 1 rfl rfl
  have hmeet : addressMeet T (a, 1) (b, 1) = q := by
    by_cases he : q = 1
    · have ht : G.level 1 = G.level 0 := he
      have h₁ := C.edge [.advance, .left] .advance 1 0 rfl rfl
      have h₂ := C.edge [.advance, .right] .advance 1 0 rfl rfl
      rw [ite_eq_left ht] at h₁ h₂
      change C.point [.advance, .left, .advance] = _ at h₁
      change C.point [.advance, .right, .advance] = _ at h₂
      rw [hL, hL'] at h₁
      rw [hR, hR'] at h₂
      have hab : a = b := congrArg Prod.fst (h₁.trans h₂.symm)
      simp [addressMeet, hab, he]
    · have hlt : q < 1 := lt_of_le_of_ne q.property.2 he
      have hstrict : G.level 1 < G.level 0 := hlt
      obtain ⟨ha, hpa⟩ := contract_strict_child C hv .advance
        (p := [.advance, .left]) (j := 1) (j' := 0) rfl rfl hstrict
      obtain ⟨hb, hpb⟩ := contract_strict_child C hv .advance
        (p := [.advance, .right]) (j := 1) (j' := 0) rfl rfl hstrict
      change (C.point [.advance, .left, .advance]).1 ≠ 0 at ha
      change (C.point [.advance, .right, .advance]).1 ≠ 0 at hb
      change T.parent (C.point [.advance, .left, .advance]).1 =
        (C.point [.advance, .left]).1 at hpa
      change T.parent (C.point [.advance, .right, .advance]).1 =
        (C.point [.advance, .right]).1 at hpb
      rw [hL] at ha hpa
      rw [hR] at hb hpb
      rw [hL'] at hpa
      rw [hR'] at hpb
      have hab : a ≠ b := by
        intro hab
        have hs : C.point [.advance, .left, .advance] = C.point [.advance, .right, .advance] := by
          rw [hL, hR, hab]
        obtain ⟨p, u, w, d, hp, hp', hd, hd₀, _⟩ :=
          C.zeroOnly _ _ 0 0 rfl rfl hs
        rcases pairCommon_prefix hd ⟨u, hp.symm⟩ ⟨w, hp'.symm⟩ with rfl | rfl
        · have he : (0 : Level) = 1 := hd₀
          exact zero_ne_one he
        · exact he hd₀
      exact (siblingMeet T hab ha hb hpa hpb (T.ends 0) (T.ends 1) (hz.symm ▸ hlt)).trans hz
  let J : HistoryTree 2 :=
    { original := G
      vertices := v
      skeleton := T
      contraction := C
      vertexKey := Fin.val
      vertexKeyInjective := fun _ _ => Fin.ext
      nextMark := 1
      marks := [⟨0, some rank, z⟩]
      marksNodup := by simp
      marksBelow := by intro M hM; simp at hM; subst M; exact Nat.zero_lt_one
      marksNamed := by simp }
  refine ⟨J, z, rfl, hz, hmeet, ?_, rfl, rfl⟩
  intro i
  obtain ⟨p, j, hp, hpt⟩ := C.onto i
  have hi : (C.point p).1 = i := congrArg Prod.fst hpt
  rcases pairPath_cases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [C.root] at hi
    exact Or.inl hi.symm
  · exact Or.inr (Or.inl hi.symm)
  · rw [hL'] at hi
    exact Or.inr (Or.inl hi.symm)
  · rw [hR'] at hi
    exact Or.inr (Or.inl hi.symm)
  · rw [hL] at hi
    exact Or.inr (Or.inr (Or.inl hi.symm))
  · rw [hR] at hi
    exact Or.inr (Or.inr (Or.inr hi.symm))

end SKUpper

namespace SKUpper
open MeasureTheory Set Filter QuantitativePaper
open scoped Topology BigOperators ENNReal NNReal

private theorem anchorMean_measurable (D : Trial) : Measurable (anchorMean D) := by
  have h : Measurable (expectedSelfOverlap D) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).measurable
  unfold anchorMean
  exact measurable_const.ite (measurableSet_eq_fun measurable_id measurable_const)
    (measurable_const.ite (measurableSet_eq_fun measurable_id measurable_const)
      (h.comp continuous_projIcc.measurable))

private theorem clockAnchors_subset (D : Trial) : clockAnchors D ⊆ Icc (0 : ℝ) 1 := by
  rintro x (⟨q, hq, rfl⟩ | h)
  · exact q.property
  · simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl <;> norm_num

private theorem clockAnchors_measurable (D : Trial) : MeasurableSet (clockAnchors D) := by
  have hc : IsCompact (freeSupport D) := (freeMeasure D).isClosed_support.isCompact
  exact (hc.image continuous_subtype_val).isClosed.measurableSet.union
    ((measurableSet_singleton _).insert _)

private theorem extendedMean_measurable (D : Trial) : Measurable (extendedMean D) := by
  classical
  let l (q : Level) := sSup (clockAnchors D ∩ Iic (q : ℝ))
  let r (q : Level) := sInf (clockAnchors D ∩ Ici (q : ℝ))
  have hl : Monotone l := by
    intro a b hab
    apply csSup_le_csSup
    · exact ⟨1, fun x hx => (clockAnchors_subset D hx.1).2⟩
    · exact ⟨0, Or.inr (by simp), a.property.1⟩
    · exact fun x hx => ⟨hx.1, hx.2.trans hab⟩
  have hr : Monotone r := by
    intro a b hab
    apply csInf_le_csInf
    · exact ⟨0, fun x hx => (clockAnchors_subset D hx.1).1⟩
    · exact ⟨1, Or.inr (by simp), b.property.2⟩
    · exact fun x hx => ⟨hx.1, (show (a : ℝ) ≤ (b : ℝ) from hab).trans hx.2⟩
  have h := anchorMean_measurable D
  change Measurable (fun q : Level => if (q : ℝ) ∈ clockAnchors D then anchorMean D q
    else anchorMean D (l q) + ((q : ℝ) - l q) / (r q - l q) * (anchorMean D (r q) - anchorMean D (l q)))
  exact (h.comp measurable_subtype_coe).ite (measurable_subtype_coe (clockAnchors_measurable D))
    ((h.comp hl.measurable).add (((measurable_subtype_coe.sub hl.measurable).div
      (hr.measurable.sub hl.measurable)).mul ((h.comp hr.measurable).sub (h.comp hl.measurable))))

private theorem twoProbeClock_measurable (D : Trial) (ζ : Fin 2 → Level) (i) :
    Measurable ((twoProbeRow D ζ).clock i) := by
  dsimp only [twoProbeRow]
  by_cases h : i.val < D.N - 1
  · simp only [ite_eq_left h]
    exact (measurable_subtype_coe.const_mul _).add measurable_const
  · simp only [ite_eq_right h]
    exact (measurable_subtype_coe.const_mul _).add ((extendedMean_measurable D).const_mul _)

private theorem brownianEval_measurable :
    Measurable (Function.uncurry Paper.canonicalBrownian) :=
  measurable_uncurry_of_continuous_of_measurable Paper.continuous_canonicalBrownian
    Paper.measurable_canonicalBrownian

private theorem edgeField_measurable {α : Type} [MeasurableSpace α] {m : ℕ}
    (R : CascadeRow m) (hR : ∀ i, Measurable (R.clock i))
    {a b : α → Level} {x : α → Fin m → ℝ} {w : α → VectorBrownianSample m}
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun y => edgeField R (a y) (x y) (w y) (b y)) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp hx).add
    (brownianEval_measurable.comp
      ((((hR i).comp hb).sub ((hR i).comp ha)).real_toNNReal.prodMk
        ((measurable_pi_apply i).comp hw)))

private theorem rowEnergy_measurable {m : ℕ} (R : CascadeRow m) (σ : Configuration m) :
    Measurable (fun z : Couplings m × (Fin m → ℝ) => rowEnergy R z.1 z.2 σ) := by
  unfold rowEnergy
  exact (Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_snd).mul_const _).add
    (Finset.measurable_fun_sum _ fun e _ =>
      (((((measurable_pi_apply e).comp measurable_fst).const_mul _).add_const _).mul_const _).mul_const _)

private abbrev PotentialInput (m : ℕ) := Couplings m × Level × (Fin m → ℝ)

private theorem gridPotential_measurable {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Measurable (R.clock i)) (k j : ℕ) :
    Measurable (fun z : PotentialInput m => gridPotential R z.1 z.2.1 k j z.2.2) := by
  induction j with
  | zero =>
    rw [show (fun z : PotentialInput m => gridPotential R z.1 z.2.1 k 0 z.2.2) =
      (fun z : PotentialInput m => Real.log (∑ σ : Configuration m, Real.exp (rowEnergy R z.1 z.2.2 σ)))
      from rfl]
    exact (Finset.measurable_fun_sum _ fun σ _ =>
      ((rowEnergy_measurable R σ).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).exp).log
  | succ j ih =>
    let grid (n : ℕ) (z : PotentialInput m) :=
      projIcc 0 1 (by norm_num) (1 - (1 - (z.2.1 : ℝ)) * (n : ℝ) / (k : ℝ))
    have hg (n : ℕ) : Measurable (grid n) := by
      apply continuous_projIcc.measurable.comp
      fun_prop
    let mass (z : PotentialInput m) := Paper.parisiCDF R.μ (grid (j + 1) z)
    have hm : Measurable mass := (Paper.parisiCDF_measurable R.μ).comp
      (measurable_subtype_coe.comp (hg _))
    let u (p : PotentialInput m × VectorBrownianSample m) :=
      gridPotential R p.1.1 p.1.2.1 k j
        (edgeField R (grid (j+1) p.1) p.1.2.2 p.2 (grid j p.1))
    have hu : Measurable u := ih.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          (edgeField_measurable R hR ((hg _).comp measurable_fst) ((hg _).comp measurable_fst)
            (measurable_snd.comp (measurable_snd.comp measurable_fst)) measurable_snd)))
    have hint : Measurable (fun z => ∫ w, u (z, w) ∂vectorBrownianMeasure m) :=
      (hu.stronglyMeasurable.integral_prod_right' (ν := vectorBrownianMeasure m)).measurable
    have hexp : Measurable (fun z => ∫ w, Real.exp (mass z * u (z, w)) ∂vectorBrownianMeasure m) :=
      (((hm.comp measurable_fst).mul hu).exp.stronglyMeasurable.integral_prod_right'
        (ν := vectorBrownianMeasure m)).measurable
    change Measurable (fun z => if mass z = 0 then ∫ w, u (z, w) ∂vectorBrownianMeasure m
      else Real.log (∫ w, Real.exp (mass z * u (z, w)) ∂vectorBrownianMeasure m) / mass z)
    exact hint.ite (measurableSet_eq_fun hm measurable_const) (hexp.log.div hm)

private theorem measurable_rowPotential {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Measurable (R.clock i)) :
    Measurable (fun z : PotentialInput m => rowPotential R z.1 z.2.1 z.2.2) :=
  (StronglyMeasurable.limUnder (l := atTop) fun k : ℕ =>
    (gridPotential_measurable R hR (2^k) (2^k)).stronglyMeasurable).measurable

end SKUpper

namespace SKUpper
open FourPapersCommon QuantitativePaper MeasureTheory Set
open scoped BigOperators ENNReal

private def freshWeight {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R g b (edgeField R a x w b) -
    Paper.parisiCDF R.μ a * rowPotential R g a x -
    ∫ q in Ioo a b, rowPotential R g q (edgeField R a x w q)
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s))

set_option maxHeartbeats 450000 in
private theorem freshWeight_measurable {α : Type} [MeasurableSpace α] {m : ℕ}
    (R : CascadeRow m) (hR : ∀ i, Measurable (R.clock i))
    {g : α → Couplings m} {a b : α → Level} {x : α → Fin m → ℝ} {w : α → VectorBrownianSample m}
    (hg : Measurable g) (ha : Measurable a) (hb : Measurable b) (hx : Measurable x)
    (hw : Measurable w) : Measurable (fun z => freshWeight R (g z) (a z) (b z) (x z) (w z)) := by
  let U := measurable_rowPotential R hR
  have hm : Monotone (fun z : Level => (R.μ : Measure Level).real (Iio z)) :=
    fun _ _ h => measureReal_mono (Iio_subset_Iio h)
  have hbU := U.comp (hg.prodMk (hb.prodMk (edgeField_measurable R hR ha hb hx hw)))
  have haU := U.comp (hg.prodMk (ha.prodMk hx))
  have hcdf := (Paper.parisiCDF_measurable R.μ).comp (measurable_subtype_coe.comp ha)
  let S : Set (α × Level) := {p | a p.1 < p.2 ∧ p.2 < b p.1}
  let V (p : α × Level) := rowPotential R (g p.1) p.2 (edgeField R (a p.1) (x p.1) (w p.1) p.2)
  have hS : MeasurableSet S := by
    have ha' : Measurable (fun p : α × Level => (a p.1 : ℝ)) :=
      measurable_subtype_coe.comp (ha.comp measurable_fst)
    have hb' : Measurable (fun p : α × Level => (b p.1 : ℝ)) :=
      measurable_subtype_coe.comp (hb.comp measurable_fst)
    have hp : Measurable (fun p : α × Level => (p.2 : ℝ)) :=
      measurable_subtype_coe.comp measurable_snd
    exact (measurableSet_lt ha' hp).inter (measurableSet_lt hp hb')
  have hV : Measurable V := U.comp ((hg.comp measurable_fst).prodMk (measurable_snd.prodMk
    (edgeField_measurable R hR (ha.comp measurable_fst) measurable_snd
      (hx.comp measurable_fst) (hw.comp measurable_fst))))
  have hI := ((hV.indicator hS).stronglyMeasurable.integral_prod_right'
    (ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s)).measurable
  have hI' (y : α) : (∫ q, S.indicator V (y, q) ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
      ∫ q in Ioo (a y) (b y), V (y, q) ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s := by
    rw [← integral_indicator measurableSet_Ioo]
    rfl
  simp_rw [hI'] at hI
  unfold freshWeight
  exact (measurable_const.ite (measurableSet_eq_fun ha hb)
    ((((hm.measurable.comp hb).mul hbU).sub (hcdf.mul haU)).sub hI)).exp.ennreal_ofReal

end SKUpper

namespace SKUpper
open FourPapersCommon QuantitativePaper MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

private theorem compProd_eq_bind_map {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) (η : Kernel (α × β) γ)
    [IsSFiniteKernel κ] [IsSFiniteKernel η] (a : α) :
    (κ ⊗ₖ η) a = (κ a).bind (fun b => (η (a, b)).map (Prod.mk b)) := by
  let attach := (Kernel.deterministic (Prod.snd : α × β → β) measurable_snd) ×ₖ η
  have ha (b : β) : attach (a, b) = (η (a, b)).map (Prod.mk b) := by
    rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
  have hm : Measurable fun b => (η (a, b)).map (Prod.mk b) := by
    have h : Measurable (fun b : β => attach (a, b)) :=
      attach.measurable.comp measurable_prodMk_left
    simpa only [ha] using h
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.bind_apply hs hm.aemeasurable]
  congr with b
  exact (Measure.map_apply measurable_prodMk_left hs).symm

private theorem densityKernel_exists {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure β) [SFinite μ] (f : α → β → ℝ≥0∞)
    (hm : Measurable (Function.uncurry f)) (hf : ∀ a b, f a b ≠ ∞) :
    ∃ κ : Kernel α β, IsSFiniteKernel κ ∧ ∀ a, κ a = μ.withDensity (f a) :=
  ⟨_, Kernel.IsSFiniteKernel.withDensity (Kernel.const α μ) hf,
    fun a => Kernel.withDensity_apply _ hm a⟩

private theorem continuationKernel_exists {m j : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Measurable (R.clock i)) (T : FiniteTerminalGenealogy j)
    {α : Type} [MeasurableSpace α] (g : α → Couplings m) (q : α → ℕ → Level)
    (x : α → Fin m → ℝ) (hg : Measurable g) (hq : ∀ t, Measurable (q · t))
    (hx : Measurable x) :
    ∃ κ : Kernel α (FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T),
      IsSFiniteKernel κ ∧ ∀ a, κ a = treeContinuation R (g a) (q a) T (x a) := by
  induction T generalizing α with
  | leaf =>
    apply densityKernel_exists Measure.count
    · apply Measurable.ennreal_ofReal
      have hE (σ : Configuration m) := (rowEnergy_measurable R σ).comp (hg.prodMk hx)
      have hPhi : Measurable (fun p : α × Configuration m => rowEnergy R (g p.1) (x p.1) p.2) :=
        measurable_from_prod_countable_left fun σ => hE σ
      exact hPhi.exp.div ((Finset.measurable_fun_sum _ fun σ _ => (hE σ).exp).comp measurable_fst)
    · exact fun _ _ => ENNReal.ofReal_ne_top
  | fork T U ihT ihU =>
    obtain ⟨κ, hκ, hT⟩ := ihT g q x hg hq hx
    obtain ⟨η, hη, hU⟩ := ihU g q x hg hq hx
    refine ⟨κ ×ₖ η, inferInstance, fun a => ?_⟩
    rw [Kernel.prod_apply, hT, hU, treeContinuation]
  | @advance j T ih =>
    let a := fun z => q z (j + 1)
    let b := fun z => q z j
    let w := fun z => freshWeight R (g z) (a z) (b z) (x z)
    have hw : Measurable (Function.uncurry w) := freshWeight_measurable R hR
      (hg.comp measurable_fst) ((hq _).comp measurable_fst) ((hq _).comp measurable_fst)
      (hx.comp measurable_fst) measurable_snd
    obtain ⟨κ, hκ, hW⟩ := densityKernel_exists (vectorBrownianMeasure m) w hw
      (fun _ _ => ENNReal.ofReal_ne_top)
    obtain ⟨η, hη, hT⟩ := ih (fun p : α × VectorBrownianSample m => g p.1)
      (fun p => q p.1) (fun p => edgeField R (a p.1) (x p.1) p.2 (b p.1))
      (hg.comp measurable_fst) (fun t => (hq t).comp measurable_fst)
      (edgeField_measurable R hR ((hq _).comp measurable_fst) ((hq _).comp measurable_fst)
        (hx.comp measurable_fst) measurable_snd)
    refine ⟨κ ⊗ₖ η, inferInstance, fun z => ?_⟩
    rw [compProd_eq_bind_map, hW, treeContinuation]
    simp only [hT]
    rfl

set_option maxHeartbeats 650000 in

private theorem rawLaw_schedule_kernel {m j : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Measurable (R.clock i)) (T : FiniteTerminalGenealogy j)
    {α : Type} [MeasurableSpace α] (q : α → ℕ → Level) (hq : ∀ t, Measurable (q · t)) :
    ∃ κ : Kernel α (Couplings m × FiniteTerminalGenealogy.Records
        (VectorBrownianSample m) (Configuration m) T),
      IsSFiniteKernel κ ∧ ∀ a, κ a = rawLaw R (q a) T := by
  let _ : SFinite (rowRoot R) := by unfold rowRoot; infer_instance
  let κ := Kernel.const α (rowRoot R)
  obtain ⟨η, hη, hT⟩ := continuationKernel_exists R hR T (Prod.snd : α × Couplings m → _)
    (fun p => q p.1) (fun _ => 0) measurable_snd (fun t => (hq t).comp measurable_fst) measurable_const
  refine ⟨κ ⊗ₖ η, inferInstance, fun a => ?_⟩
  rw [compProd_eq_bind_map, rawLaw]
  simp only [hT]
  rfl

end SKUpper

namespace SKUpper
open MeasureTheory ProbabilityTheory QuantitativePaper Set Filter
open scoped ENNReal NNReal BigOperators Topology

private def spinPartition {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) : ℝ :=
  ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)

private theorem spinPartition_pos {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :
    0 < spinPartition R g x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private def edgeTime {m : ℕ} (R : CascadeRow m) (a b : Level) (i : Fin m) :=
  (R.clock i b - R.clock i a).toNNReal

private theorem gaussian_spin_factor {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a b : Level) (x : Fin m → ℝ) (σ : Configuration m) (w : VectorBrownianSample m) :
    Real.exp (rowEnergy R g (edgeField R a x w b) σ) = Real.exp (rowEnergy R g x σ) *
      ∏ i, Real.exp (Paper.spinSign (σ i) * Paper.canonicalBrownian (edgeTime R a b i) (w i)) := by
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  unfold rowEnergy edgeField edgeTime
  simp_rw [add_mul, Finset.sum_add_distrib, mul_comm (Paper.spinSign _)]
  ring

private theorem spinPartition_edge_integral {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a b : Level) (x : Fin m → ℝ) :
    let Z := fun w => spinPartition R g (edgeField R a x w b)
    Integrable Z (vectorBrownianMeasure m) ∧
      ∫ w, Z w ∂vectorBrownianMeasure m =
        spinPartition R g x * Real.exp (∑ i, (edgeTime R a b i : ℝ) / 2) := by
  let h := Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval
  let f (σ : Configuration m) (i : Fin m) (w : Paper.BrownianSample) :=
    Real.exp (Paper.spinSign (σ i) * Paper.canonicalBrownian (edgeTime R a b i) w)
  have hi (σ : Configuration m) : Integrable (fun w : VectorBrownianSample m =>
      Real.exp (rowEnergy R g (edgeField R a x w b) σ)) (vectorBrownianMeasure m) := by
    simp_rw [gaussian_spin_factor]
    exact (Integrable.fintype_prod fun i => (h (edgeTime R a b i)).integrable_comp
      (integrable_exp_mul_gaussianReal (Paper.spinSign (σ i)))).const_mul _
  constructor
  · exact integrable_finsetSum _ fun σ _ => hi σ
  · change (∫ w, ∑ σ, Real.exp (rowEnergy R g (edgeField R a x w b) σ) ∂vectorBrownianMeasure m) = _
    rw [integral_finsetSum _ fun σ _ => hi σ, spinPartition, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp_rw [gaussian_spin_factor]
    rw [integral_const_mul]
    congr 1
    change (∫ w, ∏ i, f σ i (w i) ∂Measure.pi (fun _ => Paper.canonicalBrownianMeasure)) = _
    rw [integral_fintype_prod_eq_prod, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    change mgf (Paper.canonicalBrownian _) _ (Paper.spinSign (σ i)) = _
    rw [mgf_gaussianReal (h _), Paper.spinSign_sq, mul_one, zero_mul, zero_add]

private theorem fractionalStep_bounds {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f H : α → ℝ} {lo hi t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hf : Measurable f) (hlo : ∀ x, lo ≤ f x) (hH : Integrable H μ)
    (hdom : ∀ x, Real.exp (f x) ≤ H x) (hmean : ∫ x, H x ∂μ = Real.exp hi) :
    lo ≤ Real.log (∫ x, Real.exp (t * f x) ∂μ) / t ∧
      Real.log (∫ x, Real.exp (t * f x) ∂μ) / t ≤ hi := by
  let C := Real.exp (t * hi)
  let major (x : α) := C * ((1-t) + (t / Real.exp hi) * H x)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hmajor (x : α) : Real.exp (t * f x) ≤ major x := by
    have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (f x-hi))
      (sub_nonneg.mpr ht') ht.le (show 1-t+t=1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    calc
      Real.exp (t * f x) = C * Real.exp (t * (f x-hi)) := by
        dsimp [C]
        rw [← Real.exp_add]
        ring_nf
      _ ≤ C * ((1-t) + t * Real.exp (f x-hi)) := mul_le_mul_of_nonneg_left h hC
      _ ≤ major x := by
        rw [Real.exp_sub]
        unfold major
        apply mul_le_mul_of_nonneg_left _ hC
        apply add_le_add_right
        calc
          _ = (t / Real.exp hi) * Real.exp (f x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hdom x) (div_nonneg ht.le (Real.exp_pos hi).le)
  have hmaj : Integrable major μ :=
    ((integrable_const (1-t)).add (hH.const_mul _)).const_mul _
  have hI : Integrable (fun x => Real.exp (t * f x)) μ :=
    hmaj.mono' (hf.const_mul t).exp.aestronglyMeasurable
      (.of_forall fun x => (Real.norm_of_nonneg (Real.exp_pos _).le).le.trans (hmajor x))
  have low := integral_mono (integrable_const (Real.exp (t*lo))) hI
    (fun x => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hlo x) ht.le))
  rw [integral_const, probReal_univ, one_smul] at low
  have high := integral_mono hI hmaj hmajor
  dsimp only [major] at high
  rw [integral_const_mul, integral_add (integrable_const _) (hH.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul, hmean, div_mul_cancel₀ _ (Real.exp_ne_zero _)] at high
  ring_nf at high
  have hpos := (Real.exp_pos _).trans_le low
  constructor
  · apply (le_div_iff₀ ht).mpr
    rw [mul_comm]
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) low)
  · apply (div_le_iff₀ ht).mpr
    rw [mul_comm]
    exact (Real.log_le_log hpos high).trans_eq (Real.log_exp _)

end SKUpper

namespace SKUpper
open MeasureTheory ProbabilityTheory QuantitativePaper Set Filter
open scoped ENNReal NNReal BigOperators Topology

private def bondSize {m : ℕ} (R : CascadeRow m) (g : Couplings m) : ℝ :=
  ∑ e, |Real.sqrt (R.bondVar e) * g e + R.bondShift e|

private theorem bondSize_nonneg {m : ℕ} (R : CascadeRow m) (g : Couplings m) : 0 ≤ bondSize R g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem logPartition_bounds {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :
    -bondSize R g ≤ Real.log (spinPartition R g x) ∧
    Real.log (spinPartition R g x) ≤
      Real.log (Fintype.card (Configuration m) : ℝ) + bondSize R g + ∑ i, |x i| := by
  classical
  let S (σ : Configuration m) := ∑ e : Edge m, (Real.sqrt (R.bondVar e) * g e + R.bondShift e)
    * Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)
  have hS (σ) : |S σ| ≤ bondSize R g := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp [bondSize, abs_mul, Paper.abs_spinSign]
  constructor
  · let σ : Configuration m := fun i => decide (0 ≤ x i)
    have hsign (i) : 0 ≤ x i * Paper.spinSign (σ i) := by
      by_cases h : 0 ≤ x i
      · simp [σ, Paper.spinSign, h]
      · simpa [σ, Paper.spinSign, h] using (le_of_not_ge h : x i ≤ 0)
    have he : -bondSize R g ≤ rowEnergy R g x σ :=
      le_add_of_nonneg_of_le (Finset.sum_nonneg (fun i _ => hsign i)) (abs_le.mp (hS σ)).1
    have hZ : Real.exp (rowEnergy R g x σ) ≤ spinPartition R g x :=
      Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ σ)
    exact he.trans ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hZ))
  · let B := bondSize R g + ∑ i, |x i|
    have he (σ : Configuration m) : rowEnergy R g x σ ≤ B := by
      have h (i) : x i * Paper.spinSign (σ i) ≤ |x i| := by
        simpa [abs_mul, Paper.abs_spinSign] using le_abs_self (x i * Paper.spinSign (σ i))
      exact (add_le_add (Finset.sum_le_sum fun i _ => h i) (abs_le.mp (hS σ)).2).trans_eq (add_comm ..)
    have hZ : spinPartition R g x ≤ (Fintype.card (Configuration m) : ℝ) * Real.exp B := by
      simpa [spinPartition] using Finset.sum_le_sum (s := Finset.univ)
        (fun σ _ => Real.exp_le_exp.mpr (he σ))
    have hc : (Fintype.card (Configuration m) : ℝ) ≠ 0 := by positivity
    simpa only [Real.log_mul hc (Real.exp_ne_zero _), Real.log_exp, B, add_assoc]
      using Real.log_le_log (spinPartition_pos R g x) hZ

private def remainingVariance {m : ℕ} (R : CascadeRow m) (a : Level) : ℝ :=
  ∑ i, (R.clock i 1 - R.clock i a) / 2

private def gridNode (a : Level) (k j : ℕ) : Level :=
  projIcc 0 1 (by norm_num) (1 - (1 - (a : ℝ)) * (j : ℝ) / (k : ℝ))

private theorem gridNode_antitone (a : Level) (k : ℕ) : Antitone (gridNode a k) := by
  intro i j hij
  apply monotone_projIcc
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hij)
    (sub_nonneg.mpr a.property.2)) (Nat.cast_nonneg _)

private theorem gridPotential_bounds {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (hm : ∀ r : Level, 0 < Paper.parisiCDF R.μ r)
    (g : Couplings m) (a : Level) (k j : ℕ) (x : Fin m → ℝ) :
    -bondSize R g ≤ gridPotential R g a k j x ∧
      gridPotential R g a k j x ≤ Real.log (spinPartition R g x) + remainingVariance R (gridNode a k j) := by
  induction j generalizing x with
  | zero =>
    have h : gridNode a k 0 = 1 := by simp [gridNode, projIcc_right]
    rw [h]
    simpa only [gridPotential, spinPartition, remainingVariance, sub_self, zero_div, Finset.sum_const_zero,
      add_zero, le_refl, and_true] using (logPartition_bounds R g x).1
  | succ j ih =>
    let l := gridNode a k (j+1)
    let r := gridNode a k j
    have hlr : l ≤ r := gridNode_antitone a k (Nat.le_succ j)
    let t := Paper.parisiCDF R.μ l
    let X := fun w => edgeField R l x w r
    let f := fun w => gridPotential R g a k j (X w)
    have hf : Measurable f := (gridPotential_measurable R (fun i => (hR i).measurable) k j).comp
      (measurable_const.prodMk (measurable_const.prodMk
        (edgeField_measurable R (fun i => (hR i).measurable)
          measurable_const measurable_const measurable_const measurable_id)))
    let H := fun w => spinPartition R g (X w) * Real.exp (remainingVariance R r)
    obtain ⟨hZ, hZE⟩ := spinPartition_edge_integral R g l r x
    have hdom (w) : Real.exp (f w) ≤ H w := by
      simpa [H, Real.exp_add, Real.exp_log (spinPartition_pos R g (X w))]
        using Real.exp_le_exp.mpr (ih (X w)).2
    have hs : (∑ i, (edgeTime R l r i : ℝ) / 2) + remainingVariance R r = remainingVariance R l := by
      rw [remainingVariance, remainingVariance, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [edgeTime, Real.coe_toNNReal _ (sub_nonneg.mpr (hR i hlr))]
      ring
    have hmean : ∫ w, H w ∂vectorBrownianMeasure m =
        Real.exp (Real.log (spinPartition R g x) + remainingVariance R l) := by
      dsimp only [H, X]
      rw [integral_mul_const, hZE, mul_assoc, ← Real.exp_add, hs, Real.exp_add,
        Real.exp_log (spinPartition_pos R g x)]
    have he : gridPotential R g a k (j+1) x =
        Real.log (∫ w, Real.exp (t * f w) ∂vectorBrownianMeasure m) / t := by
      change (if t = 0 then _ else _) = _
      exact ite_eq_right (show t ≠ 0 from (hm l).ne')
    rw [he]
    exact fractionalStep_bounds (vectorBrownianMeasure m) (hm l) (Paper.parisiCDF_le_one R.μ l)
      hf (fun w => (ih (X w)).1) (hZ.mul_const _) hdom hmean

private def potentialConstant {m : ℕ} (R : CascadeRow m) : ℝ :=
  |Classical.choice (inferInstance : Nonempty ℝ)| +
    Real.log (Fintype.card (Configuration m) : ℝ) + remainingVariance R 0

private theorem rowPotential_growth_of_monotone {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (hm : ∀ r : Level, 0 < Paper.parisiCDF R.μ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g (a : Level) x,
      -(C + bondSize R g) ≤ rowPotential R g a x ∧
      rowPotential R g a x ≤ C + bondSize R g + ∑ i, |x i| := by
  let c := |Classical.choice (inferInstance : Nonempty ℝ)|
  let C := potentialConstant R
  have hv : 0 ≤ remainingVariance R 0 := Finset.sum_nonneg fun i _ =>
    div_nonneg (sub_nonneg.mpr (hR i zero_le_one)) (by norm_num)
  have hl : 0 ≤ Real.log (Fintype.card (Configuration m) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := Configuration m))
  have hc : c ≤ C := by dsimp [C, potentialConstant, c]; linarith
  have hc₀ : 0 ≤ c := abs_nonneg _
  refine ⟨C, hc₀.trans hc, fun g a x => ?_⟩
  have hB := bondSize_nonneg R g
  have hx : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let f := fun j : ℕ => gridPotential R g a (2^j) (2^j) x
  change limUnder atTop f ∈ Icc _ _
  by_cases h : ∃ y, Tendsto f atTop (𝓝 y)
  · apply isClosed_Icc.mem_of_tendsto (tendsto_nhds_limUnder h)
    apply Eventually.of_forall
    intro j
    obtain ⟨h₁, h₂⟩ := gridPotential_bounds R hR hm g a (2^j) (2^j) x
    have h₃ := (logPartition_bounds R g x).2
    have h₄ : remainingVariance R (gridNode a (2^j) (2^j)) ≤ remainingVariance R 0 :=
      Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
        (sub_le_sub_left (hR i (gridNode a (2^j) (2^j)).property.1) _) (by norm_num)
    change -(C + bondSize R g) ≤ gridPotential R g a (2^j) (2^j) x ∧ _
    dsimp only [C, potentialConstant] at *
    constructor <;> linarith [abs_nonneg (Classical.choice (inferInstance : Nonempty ℝ))]
  · rw [limUnder_of_not_tendsto h]
    exact ⟨by linarith [(abs_le.mp (le_refl c)).1], by linarith [(abs_le.mp (le_refl c)).2]⟩

end SKUpper

namespace SKUpper
open MeasureTheory Set QuantitativePaper

private theorem anchor_range (D : Trial) (x : ℝ) : anchorMean D x ∈ Icc (0:ℝ) 1 := by
  unfold anchorMean
  split
  · exact right_mem_Icc.mpr zero_le_one
  split
  · exact left_mem_Icc.mpr zero_le_one
  exact QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one _ _ _ _ _ _

private theorem anchor_mono (D : Trial) (hρ : 0 < D.ρ) :
    MonotoneOn (anchorMean D) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  by_cases h : x = y
  · exact (congrArg (anchorMean D) h).le
  have hlt := lt_of_le_of_ne hxy h
  have hx1 : x ≠ 1 := (hlt.trans_le hy.2).ne
  have hy0 : y ≠ 0 := (hx.1.trans_lt hlt).ne'
  by_cases hx0 : x = 0
  · simpa [hx0, anchorMean] using (anchor_range D y).1
  by_cases hy1 : y = 1
  · simpa [hy1, anchorMean] using (anchor_range D x).2
  simp only [anchorMean, ite_eq_right hx1, ite_eq_right hy1, ite_eq_right hx0, ite_eq_right hy0]
  exact QuantitativeFollowup.vectorMeanOverlap_monotone _ _ _ _ D.positiveBeta.ne'
    (show oldTime D < 1 by unfold oldTime; linarith) (monotone_projIcc _ hxy)

private theorem extendedMean_monotone_of_positive_time (D : Trial) (hρ : 0 < D.ρ) :
    Monotone (extendedMean D) := by
  classical
  let S := clockAnchors D
  have hzero : (0:ℝ) ∈ S := Or.inr (by simp)
  have hone : (1:ℝ) ∈ S := Or.inr (by simp)
  let l (x : Level) := sSup (S ∩ Iic (x:ℝ))
  let r (x : Level) := sInf (S ∩ Ici (x:ℝ))
  have lb (x : Level) : BddAbove (S ∩ Iic (x:ℝ)) := ⟨x, fun _ h => h.2⟩
  have rb (x : Level) : BddBelow (S ∩ Ici (x:ℝ)) := ⟨x, fun _ h => h.2⟩
  have bounds (x : Level) : 0 ≤ l x ∧ l x ≤ x ∧ (x:ℝ) ≤ r x ∧ r x ≤ 1 :=
    ⟨le_csSup (lb _) ⟨hzero,x.property.1⟩, csSup_le ⟨0,hzero,x.property.1⟩ (fun _ h => h.2),
      le_csInf ⟨1,hone,x.property.2⟩ (fun _ h => h.2), csInf_le (rb _) ⟨hone,x.property.2⟩⟩
  have leftMem (x : Level) : l x ∈ Icc (0:ℝ) 1 :=
    ⟨(bounds x).1, (bounds x).2.1.trans x.property.2⟩
  have rightMem (x : Level) : r x ∈ Icc (0:ℝ) 1 :=
    ⟨x.property.1.trans (bounds x).2.2.1, (bounds x).2.2.2⟩
  let F := anchorMean D
  have hF : MonotoneOn F (Icc 0 1) := anchor_mono D hρ
  let t (x : Level) := ((x:ℝ) - l x) / (r x - l x)
  have ht (x : Level) : t x ∈ Icc (0:ℝ) 1 := by
    obtain ⟨_, hl, hr, _⟩ := bounds x
    refine ⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (hl.trans hr)), ?_⟩
    by_cases h : l x = r x
    · simp [t, h]
    · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) h))).mpr (by linarith)
  have bracket (x : Level) : F (l x) ≤ extendedMean D x ∧ extendedMean D x ≤ F (r x) := by
    change F (l x) ≤ (if (x:ℝ) ∈ S then F x else F (l x) + t x * (F (r x) - F (l x))) ∧
      (if (x:ℝ) ∈ S then F x else F (l x) + t x * (F (r x) - F (l x))) ≤ F (r x)
    obtain ⟨_, hl, hr, _⟩ := bounds x
    by_cases hs : (x:ℝ) ∈ S
    · rw [ite_eq_left hs]
      exact ⟨hF (leftMem x) x.property hl, hF x.property (rightMem x) hr⟩
    · have h₁ := hF (leftMem x) (rightMem x) (hl.trans hr)
      have h₂ := mul_nonneg (ht x).1 (sub_nonneg.mpr h₁)
      have h₃ := mul_nonneg (sub_nonneg.mpr (ht x).2) (sub_nonneg.mpr h₁)
      change _ ≤ (if (x:ℝ) ∈ S then F x else _) ∧ (if (x:ℝ) ∈ S then F x else _) ≤ _
      rw [ite_eq_right hs]
      constructor <;> linarith
  intro x y hxy
  have hxy' : (x:ℝ) ≤ y := hxy
  by_cases h : ∃ z ∈ S, (x:ℝ) ≤ z ∧ z ≤ y
  · obtain ⟨z, hz, hxz, hzy⟩ := h
    have hrl : r x ≤ l y := (csInf_le (rb x) ⟨hz,hxz⟩).trans (le_csSup (lb y) ⟨hz,hzy⟩)
    exact (bracket x).2.trans ((hF (rightMem x) (leftMem y) hrl).trans (bracket y).1)
  · have hx : (x:ℝ) ∉ S := fun hx => h ⟨x,hx,le_rfl,hxy'⟩
    have hy : (y:ℝ) ∉ S := fun hy => h ⟨y,hy,hxy',le_rfl⟩
    have hl : l x = l y := by
      apply congrArg sSup
      ext z
      constructor
      · exact fun hz => ⟨hz.1,hz.2.trans hxy'⟩
      · exact fun hz => ⟨hz.1, le_of_not_ge (fun he => h ⟨z,hz.1,he,hz.2⟩)⟩
    have hr : r x = r y := by
      apply congrArg sInf
      ext z
      constructor
      · exact fun hz => ⟨hz.1, le_of_not_ge (fun he => h ⟨z,hz.1,hz.2,he⟩)⟩
      · exact fun hz => ⟨hz.1,hxy'.trans hz.2⟩
    have hlr := (bounds y).2.1.trans (bounds y).2.2.1
    have htxy : t x ≤ t y := by
      dsimp [t]
      rw [hl, hr]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hxy' _) (sub_nonneg.mpr hlr)
    change (if (x:ℝ) ∈ S then F x else F (l x) + t x * (F (r x) - F (l x))) ≤
      (if (y:ℝ) ∈ S then F y else F (l y) + t y * (F (r y) - F (l y)))
    rw [ite_eq_right hx, ite_eq_right hy, hl, hr]
    exact add_le_add_right (mul_le_mul_of_nonneg_right htxy
      (sub_nonneg.mpr (hF (leftMem y) (rightMem y) hlr))) _

private theorem probeClock_mono (D : Trial) (hρ : 0 < D.ρ) (ζ : Fin 2 → Level) (i) :
    Monotone ((twoProbeRow D ζ).clock i) := by
  have hspeed : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) hρ.le
  have hv : 0 ≤ incidentVariance D := by
    have hn : (1:ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
    have htime : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) htime) (sub_nonneg.mpr hn)) (Nat.cast_nonneg _)
  intro a b hab
  dsimp only [twoProbeRow]
  split
  · exact add_le_add_left (mul_le_mul_of_nonneg_left (show (a:ℝ) ≤ b from hab) hspeed) _
  · apply add_le_add (mul_le_mul_of_nonneg_left (show (a:ℝ) ≤ b from hab) hspeed)
    apply mul_le_mul_of_nonneg_left (extendedMean_monotone_of_positive_time D hρ hab)
    exact mul_nonneg (sub_nonneg.mpr (by split <;> exact (ζ _).property.2)) hv

end SKUpper

namespace SKUpper
open FourPapersCommon MeasureTheory ProbabilityTheory QuantitativePaper Set Filter
open scoped ENNReal NNReal BigOperators Topology

private def fieldSize {m : ℕ} (x : Fin m → ℝ) : ℝ := ∑ i, |x i|

private theorem fieldSize_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ fieldSize x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem integral_floor {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (s : Set α) (hμ : μ.real s ≤ 1) {B : ℝ} (hB : 0 ≤ B) (f : α → ℝ) (hf : ∀ x, -B ≤ f x) :
    -B ≤ ∫ x in s, f x ∂μ := by
  by_cases hi : IntegrableOn f s μ
  · have h := integral_mono (integrable_const (-B)) hi hf
    rw [setIntegral_const, smul_eq_mul] at h
    exact le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hμ) hB]) h
  · rw [integral_undef hi]
    linarith

private theorem freshWeight_bound {m : ℕ} (R : CascadeRow m) (hs : 0 ≤ R.s)
    (g : Couplings m) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ q y, -B ≤ rowPotential R g q y ∧ rowPotential R g q y ≤ B + fieldSize y)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    freshWeight R g a b x w ≤ ENNReal.ofReal (Real.exp (3*B + fieldSize (edgeField R a x w b))) := by
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  have hν : ν.real (Ioo a b) ≤ 1 := by
    refine (measureReal_mono (subset_univ _)).trans ?_
    rw [measureReal_def, QuantitativeFollowup.parisiFreeMeasure_univ, ENNReal.toReal_ofReal']
    exact max_le (by linarith) zero_le_one
  have hI := integral_floor ν (Ioo a b) hν hB (fun q => rowPotential R g q (edgeField R a x w q))
    (fun q => (hU _ _).1)
  have htop : (R.μ : Measure Level).real (Iio b) * rowPotential R g b (edgeField R a x w b) ≤
      B + fieldSize (edgeField R a x w b) :=
    (mul_le_mul_of_nonneg_left (hU _ _).2 measureReal_nonneg).trans
      (mul_le_of_le_one_left (add_nonneg hB (fieldSize_nonneg _)) measureReal_le_one)
  have hbot : -B ≤ Paper.parisiCDF R.μ a * rowPotential R g a x := by
    have h₁ := mul_le_mul_of_nonneg_left (hU a x).1 (Paper.parisiCDF_nonneg R.μ a)
    nlinarith [mul_nonneg (sub_nonneg.mpr (Paper.parisiCDF_le_one R.μ a)) hB]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  split
  · linarith [fieldSize_nonneg (edgeField R a x w b)]
  · change -B ≤ ∫ q in Ioo a b, _ ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s at hI
    linarith

private theorem gaussian_abs_sum_bound {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (X : ι → Ω → ℝ)
    (v : ι → ℝ≥0) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) (μ i)) (t : ι → ℝ) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (∑ i, t i * |X i (w i)|)) ∂Measure.pi μ ≤
      ENNReal.ofReal (Real.exp (∑ i, (Real.log 2 + (v i : ℝ) * (t i)^2 / 2))) := by
  let F (i : ι) (w : Ω) := Real.exp (t i * X i w) + Real.exp (-(t i) * X i w)
  have hi (i : ι) : Integrable (F i) (μ i) :=
    ((hX i).integrable_comp (integrable_exp_mul_gaussianReal _)).add
      ((hX i).integrable_comp (integrable_exp_mul_gaussianReal _))
  have hF (i : ι) (w : Ω) : 0 ≤ F i w := add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hdom (i : ι) (w : Ω) : Real.exp (t i * |X i w|) ≤ F i w := by
    rcases le_or_gt 0 (X i w) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_neg h, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (∏ i, F i (w i)) ∂Measure.pi μ := by
      apply lintegral_mono
      intro w
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun i _ => hdom i (w i))
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
        (.of_forall fun w => Finset.prod_nonneg (fun i _ => hF i (w i))),
        integral_fintype_prod_eq_prod, Real.exp_sum]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [F]
      have hI (u : ℝ) : Integrable (fun w => Real.exp (u * X i w)) (μ i) :=
        (hX i).integrable_comp (integrable_exp_mul_gaussianReal u)
      rw [integral_add (hI (t i)) (hI (-(t i)))]
      change mgf (X i) (μ i) (t i) + mgf (X i) (μ i) (-(t i)) = _
      rw [mgf_gaussianReal (hX i), mgf_gaussianReal (hX i)]
      simp only [zero_mul, zero_add, neg_sq]
      rw [Real.exp_add (Real.log 2), Real.exp_log (by norm_num : 0 < (2:ℝ))]
      ring

private theorem noise_exp_bound {m : ℕ} (R : CascadeRow m) (hR : ∀ i, Monotone (R.clock i)) (t : ℝ) :
    ∃ J : ℝ, ∀ a b : Level,
      ∫⁻ w, ENNReal.ofReal (Real.exp (t * fieldSize (fun i => Paper.canonicalBrownian
        (edgeTime R a b i) (w i)))) ∂vectorBrownianMeasure m ≤ ENNReal.ofReal (Real.exp J) := by
  refine ⟨∑ i, (Real.log 2 + (R.clock i 1 - R.clock i 0) * t^2 / 2), fun a b => ?_⟩
  have h := gaussian_abs_sum_bound (fun _ : Fin m => Paper.canonicalBrownianMeasure)
    (fun i => Paper.canonicalBrownian (edgeTime R a b i)) (edgeTime R a b)
    (fun i => Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval _) (fun _ => t)
  simp only [fieldSize, Finset.mul_sum]
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply Finset.sum_le_sum
  intro i _
  have ht : (edgeTime R a b i : ℝ) ≤ R.clock i 1 - R.clock i 0 := by
    rw [edgeTime, Real.coe_toNNReal']
    exact max_le (sub_le_sub (hR i b.property.2) (hR i a.property.1)) (sub_nonneg.mpr (hR i zero_le_one))
  gcongr

private theorem bind_mass_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (K : α → Measure β)
    (hK : ∃ η : Kernel α β, IsSFiniteKernel η ∧ ∀ x, η x = K x) :
    (μ.bind fun x => (K x).map (Prod.mk x)) univ ≤ ∫⁻ x, K x univ ∂μ := by
  obtain ⟨η, hη, hK⟩ := hK
  have h (x : α) : (Kernel.id ×ₖ η) x = (K x).map (Prod.mk x) := by
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, hK]
  have hm : Measurable (fun x => (K x).map (Prod.mk x)) := by
    have h' : Measurable (fun x => (Kernel.id ×ₖ η) x) := (Kernel.id ×ₖ η).measurable
    simpa only [h] using h'
  rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
  apply lintegral_mono
  intro x
  change ((K x).map (Prod.mk x)) univ ≤ (K x) univ
  rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ]

private theorem edge_fieldSize_le {m : ℕ} (R : CascadeRow m) (a b : Level) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) : fieldSize (edgeField R a x w b) ≤ fieldSize x +
      fieldSize (fun i => Paper.canonicalBrownian (edgeTime R a b i) (w i)) := by
  rw [fieldSize, fieldSize, fieldSize, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

end SKUpper

namespace SKUpper
open FourPapersCommon MeasureTheory ProbabilityTheory QuantitativePaper Set Filter
open scoped ENNReal NNReal BigOperators Topology

private theorem continuation_mass_bound {m j : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (hs : 0 ≤ R.s) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ g q y, -(C + bondSize R g) ≤ rowPotential R g q y ∧
      rowPotential R g q y ≤ C + bondSize R g + fieldSize y)
    (T : FiniteTerminalGenealogy j) :
    ∃ c t : ℝ, 0 ≤ t ∧ ∀ q g x,
      treeContinuation R g q T x univ ≤ ENNReal.ofReal (Real.exp
        (c + t * (C + bondSize R g + fieldSize x))) := by
  induction T with
  | leaf =>
    refine ⟨Real.log (Fintype.card (Configuration m)), 0, le_rfl, fun q g x => ?_⟩
    have he (σ : Configuration m) : Real.exp (rowEnergy R g x σ) ≤ spinPartition R g x :=
      Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ σ)
    have hc : 0 < (Fintype.card (Configuration m) : ℝ) := by positivity
    simp only [treeContinuation, rowGibbs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      zero_mul, add_zero, Real.exp_log hc]
    calc
      _ ≤ ∫⁻ _ : Configuration m, (1 : ℝ≥0∞) ∂Measure.count := by
        apply lintegral_mono
        intro σ
        exact ENNReal.ofReal_le_one.mpr ((div_le_one (spinPartition_pos R g x)).mpr (he σ))
      _ = _ := by simp
  | fork T U ihT ihU =>
    obtain ⟨c,t,ht,hT⟩ := ihT
    obtain ⟨d,s,hs',hS⟩ := ihU
    refine ⟨c+d,t+s,add_nonneg ht hs',fun q g x => ?_⟩
    let _ : IsFiniteMeasure (treeContinuation R g q U x) := ⟨(hS q g x).trans_lt ENNReal.ofReal_lt_top⟩
    change (treeContinuation R g q T x).prod (treeContinuation R g q U x) _ ≤ _
    rw [← univ_prod_univ]
    apply (Measure.prod_prod_le _ _).trans
    apply (mul_le_mul' (hT q g x) (hS q g x)).trans
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    linarith only [show (t+s)*(C+bondSize R g+fieldSize x) =
      t*(C+bondSize R g+fieldSize x) + s*(C+bondSize R g+fieldSize x) by ring]
  | @advance j T ih =>
    obtain ⟨c, t, ht, hT⟩ := ih
    obtain ⟨J, hJ⟩ := noise_exp_bound R hR (t+1)
    refine ⟨c+J,t+3,by linarith,fun q g x => ?_⟩
    let a := q (j+1)
    let b := q j
    let B := C + bondSize R g
    let X := fun w => edgeField R a x w b
    let Y := fun (w : VectorBrownianSample m) => fieldSize (fun i => Paper.canonicalBrownian (edgeTime R a b i) (w i))
    let W := freshWeight R g a b x
    have hB : 0 ≤ B := add_nonneg hC (bondSize_nonneg _ _)
    let v := c + (t+3)*(B+fieldSize x)
    let F := fun w => ENNReal.ofReal (Real.exp (c + t * (B + fieldSize (X w))))
    have hFX : Measurable X := edgeField_measurable R (fun i => (hR i).measurable)
      measurable_const measurable_const measurable_const measurable_id
    have hF : Measurable F :=
      ((((Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp hFX).abs).const_add B).const_mul t).const_add c).exp.ennreal_ofReal
    have hW : Measurable W := freshWeight_measurable R (fun i => (hR i).measurable)
      measurable_const measurable_const measurable_const measurable_const measurable_id
    have hY : Measurable Y := Finset.measurable_fun_sum _ fun i _ =>
      ((Paper.measurable_canonicalBrownian _).comp (measurable_pi_apply i)).abs
    have hdom (w) : W w * F w ≤ ENNReal.ofReal (Real.exp v) * ENNReal.ofReal (Real.exp ((t+1)*Y w)) := by
      apply (mul_le_mul_left (freshWeight_bound R hs g hB (hU g) a b x w) _).trans
      dsimp only [F]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have he : fieldSize (X w) ≤ fieldSize x + Y w := edge_fieldSize_le R a b x w
      dsimp only [v, X]
      dsimp only [X] at he
      nlinarith [mul_nonneg ht (sub_nonneg.mpr he), fieldSize_nonneg x]
    calc
      _ ≤ ∫⁻ w, treeContinuation R g q T (X w) univ ∂freshEdge R g a b x :=
        bind_mass_le _ _ (continuationKernel_exists R (fun i => (hR i).measurable) T
          (fun _ => g) (fun _ => q) X measurable_const (fun _ => measurable_const) hFX)
      _ ≤ ∫⁻ w, F w ∂(vectorBrownianMeasure m).withDensity W :=
        lintegral_mono fun w => hT q g (X w)
      _ = ∫⁻ w, W w * F w ∂vectorBrownianMeasure m :=
        lintegral_withDensity_eq_lintegral_mul _ hW hF
      _ ≤ _ := by
        apply (lintegral_mono hdom).trans
        rw [lintegral_const_mul _ (((hY.const_mul _).exp).ennreal_ofReal)]
        apply (mul_le_mul_right (hJ a b) _).trans
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        dsimp [v, B]
        linarith

private theorem bond_exp_bound {m : ℕ} (R : CascadeRow m) (t : ℝ) (ht : 0 ≤ t) :
    ∃ J : ℝ, ∫⁻ g, ENNReal.ofReal (Real.exp (t * bondSize R g)) ∂couplingLaw m ≤ ENNReal.ofReal (Real.exp J) := by
  let u (e : Edge m) := t * |Real.sqrt (R.bondVar e)|
  let s := t * ∑ e, |R.bondShift e|
  let J := ∑ e, (Real.log 2 + (1:ℝ) * (u e)^2 / 2)
  have h := gaussian_abs_sum_bound (fun _ : Edge m => gaussianReal 0 1) (fun _ (x : ℝ) => x)
    (fun _ => 1) (fun _ => by exact (MeasurePreserving.id _).hasLaw) u
  refine ⟨s+J, ?_⟩
  have hdom (g : Couplings m) : t * bondSize R g ≤ s + ∑ e, u e * |g e| := by
    dsimp only [s, bondSize, u]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    calc
      _ ≤ t * (|Real.sqrt (R.bondVar e) * g e| + |R.bondShift e|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) ht
      _ = _ := by rw [abs_mul]; ring
  calc
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp s) * ENNReal.ofReal (Real.exp (∑ e, u e * |g e|)) ∂couplingLaw m := by
      apply lintegral_mono
      intro g
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hdom g))
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_right h _

set_option maxHeartbeats 800000 in

private theorem rawLaw_uniform_mass_of_monotone {m j : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (hs : 0 ≤ R.s)
    (hm : ∀ a : Level, 0 < Paper.parisiCDF R.μ a) (T : FiniteTerminalGenealogy j) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ q, rawLaw R q T univ ≤ M := by
  obtain ⟨C, hC, hU⟩ := rowPotential_growth_of_monotone R hR hm
  obtain ⟨c,t,ht,hT⟩ := continuation_mass_bound R hR hs hC hU T
  obtain ⟨J, hJ⟩ := bond_exp_bound R (R.s + t) (add_nonneg hs ht)
  let k := |(rootNormalizer R)⁻¹| * Real.exp (c+(R.s+t)*C)
  refine ⟨ENNReal.ofReal k * ENNReal.ofReal (Real.exp J),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun q => ?_⟩
  let W := fun (g : Couplings m) => ENNReal.ofReal (Real.exp (R.s * rowPotential R g 0 0) / rootNormalizer R)
  let F := fun g => ENNReal.ofReal (Real.exp (c + t * (C + bondSize R g)))
  have hi : Measurable (fun g : Couplings m => (g, (0 : Level), (0 : Fin m → ℝ))) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  have hP : Measurable (fun g : Couplings m => rowPotential R g 0 0) :=
    (measurable_rowPotential R (fun i => (hR i).measurable)).comp hi
  have hW : Measurable W := ((hP.const_mul R.s).exp.div_const (rootNormalizer R)).ennreal_ofReal
  have hb : Measurable (bondSize R) := Finset.measurable_fun_sum _ fun e _ =>
    (((measurable_pi_apply e).const_mul _).add_const _).abs
  have hF : Measurable F := (((hb.const_add C).const_mul t).const_add c).exp.ennreal_ofReal
  have hzero : fieldSize (0 : Fin m → ℝ) = 0 := by simp [fieldSize]
  have hdom (g) : W g * F g ≤ ENNReal.ofReal k * ENNReal.ofReal (Real.exp ((R.s+t)*bondSize R g)) := by
    have hu := (hU g 0 0).2
    change rowPotential R g 0 0 ≤ C + bondSize R g + fieldSize 0 at hu
    rw [hzero, add_zero] at hu
    have hr : Real.exp (R.s*rowPotential R g 0 0) / rootNormalizer R ≤
        |(rootNormalizer R)⁻¹| * Real.exp (R.s*(C+bondSize R g)) := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hs))
        (Real.exp_pos _).le (abs_nonneg _)
    apply (mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _).trans
    dsimp only [F,k]
    rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _),
      mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact (by ring : _ = _).le
  calc
    _ ≤ ∫⁻ g, treeContinuation R g q T 0 univ ∂rowRoot R :=
      bind_mass_le _ _ (continuationKernel_exists R (fun i => (hR i).measurable) T
        id (fun _ => q) (fun _ => 0) measurable_id (fun _ => measurable_const) measurable_const)
    _ ≤ ∫⁻ g, F g ∂(couplingLaw m).withDensity W := by
      apply lintegral_mono
      intro g
      simpa [F, hzero] using hT q g 0
    _ = ∫⁻ g, W g * F g ∂couplingLaw m := lintegral_withDensity_eq_lintegral_mul _ hW hF
    _ ≤ _ := by
      apply (lintegral_mono hdom).trans
      rw [lintegral_const_mul _ ((hb.const_mul _).exp.ennreal_ofReal)]
      exact mul_le_mul_right hJ _

end SKUpper

namespace SKUpper
open FourPapersCommon MeasureTheory ProbabilityTheory QuantitativePaper Set Filter
open scoped ENNReal NNReal BigOperators Topology

private theorem extendedMean_range_of_positive_time (D : Trial) (hρ : 0 < D.ρ) (a : Level) :
    0 ≤ extendedMean D a ∧ extendedMean D a ≤ 1 := by
  have h := extendedMean_monotone_of_positive_time D hρ
  have hz : extendedMean D 0 = 0 := by
    have ha : (0:ℝ) ∈ clockAnchors D := Or.inr (by simp)
    simp [extendedMean, ha, anchorMean]
  have hone : extendedMean D 1 = 1 := by
    have ha : (1:ℝ) ∈ clockAnchors D := Or.inr (by simp)
    simp [extendedMean, ha, anchorMean]
  exact ⟨hz ▸ h a.property.1, hone ▸ h a.property.2⟩

private theorem cdf_positive (D : Trial) (a : Level) : 0 < Paper.parisiCDF D.profile.val a := by
  have h := (mem_scalarFloor_iff _ _).mp D.profile.property
  rw [zeroMass_eq_parisiCDF_zero] at h
  exact D.floorRange.1.trans_le (h.trans (Paper.parisiCDF_monotone _ a.property.1))

private theorem graftValue_retime_measurable_bounded {k : ℕ} (D : Trial) (hρ : 0 < D.ρ)
    (ζ : Fin 2 → Level) (color : Fin 2) (A : Graft k) (P : SourceTest D k)
    {α : Type} [MeasurableSpace α] (q : α → ℕ → Level) (hq : ∀ j, Measurable (q · j))
    (hs : ∀ a, Antitone (q a) ∧ q a 0 = 1 ∧ q a A.depth = 0) :
    let value := fun a => graftValue D ζ color { A with level := q a, schedule := hs a } P
    Measurable value ∧ ∃ c, ∀ a, |value a| ≤ c := by
  classical
  let m := (D.N-1)+2
  let R := twoProbeRow D ζ
  let j := observationCommonLevel A.tree A.first A.second
  let ι := (Fin k → Configuration m) × Configuration m × Configuration m
  let spins : FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) A.tree → ι :=
    fun y => (fun i => spinAt (A.original i) y, spinAt A.first y, spinAt A.second y)
  have hsp : Measurable spins := (Measurable.of_eval fun i =>
    measurable_observationLeafSpin A.tree (A.original i)).prodMk
      ((measurable_observationLeafSpin A.tree A.first).prodMk (measurable_observationLeafSpin A.tree A.second))
  let B (s : ι) := P s.1 * (Paper.spinSign (s.2.1 (probeSite D color)) *
    Paper.spinSign (s.2.2 (probeSite D color)))
  let F (s : ι) := B s * sourceRestOverlap D s.2.1 s.2.2
  have hF : Measurable F := measurable_of_finite _
  have hB : Measurable B := measurable_of_finite _
  let bound := ∑ s : ι, (|F s| + |B s|)
  have hbound : 0 ≤ bound := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  let f (p : α × (Couplings m × FiniteTerminalGenealogy.Records
      (VectorBrownianSample m) (Configuration m) A.tree)) :=
    F (spins p.2.2) - B (spins p.2.2) * extendedMean D (q p.1 j)
  let Y := FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) A.tree
  let mY : MeasurableSpace Y := FiniteTerminalGenealogy.recordMeasurableSpace (VectorBrownianSample m) (Configuration m) A.tree
  have hread := (hsp.comp (@measurable_snd (Couplings m) Y inferInstance mY)).comp
    (@measurable_snd α (Couplings m × Y) inferInstance (@Prod.instMeasurableSpace _ _ inferInstance mY))
  have hm : Measurable f := (hF.comp hread).sub
    ((hB.comp hread).mul (((extendedMean_measurable D).comp (hq j)).comp measurable_fst))
  have hb (p : α × (Couplings m × FiniteTerminalGenealogy.Records
      (VectorBrownianSample m) (Configuration m) A.tree)) : |f p| ≤ bound := by
    let s := spins p.2.2
    obtain ⟨hz, ho⟩ := extendedMean_range_of_positive_time D hρ (q p.1 j)
    dsimp only [f]
    apply (abs_sub _ _).trans
    rw [abs_mul (B s) (extendedMean D (q p.1 j)), abs_of_nonneg hz]
    apply (add_le_add_right (mul_le_of_le_one_right (abs_nonneg (B s)) ho) _).trans
    exact Finset.single_le_sum (fun i _ => add_nonneg (abs_nonneg (F i)) (abs_nonneg (B i))) (Finset.mem_univ s)
  obtain ⟨κ, hκ, he⟩ := rawLaw_schedule_kernel R (twoProbeClock_measurable D ζ) A.tree q hq
  have eqn (a : α) : graftValue D ζ color { A with level := q a, schedule := hs a } P =
      ∫ z, f (a,z) ∂κ a := by
    rw [he]
    unfold graftValue
    apply integral_congr_ae
    exact .of_forall (fun z => (mul_sub ..))
  dsimp only
  simp_rw [eqn]
  refine ⟨(hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable, ?_⟩
  obtain ⟨M, hM, hm⟩ := rawLaw_uniform_mass_of_monotone R (probeClock_mono D hρ ζ)
    D.floorRange.1.le (cdf_positive D) A.tree
  refine ⟨bound * M.toReal, fun a => ?_⟩
  have hmass : (κ a) univ ≤ M := (he a) ▸ hm (q a)
  let _ : IsFiniteMeasure (κ a) := ⟨hmass.trans_lt hM.lt_top⟩
  apply (norm_integral_le_of_norm_le_const (μ := κ a)
    (.of_forall fun z => (show ‖f (a,z)‖ ≤ bound by simpa only [Real.norm_eq_abs] using hb (a,z)))).trans
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hM hmass) hbound

end SKUpper

namespace SKUpper
open MeasureTheory QuantitativePaper Set

private theorem sourceDomain_positive_time {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) : 0 < D.ρ := by
  have htag := h.2.2.2.2
  cases tag with
  | ordinary => exact htag.2.1
  | hard =>
    obtain ⟨μ, _, _, hpen⟩ := htag.2.2
    exact hpen.1
  | middle =>
    obtain ⟨_, μ, _, hpen⟩ := htag.2.2
    exact hpen.1

private theorem independent_attachment_realized {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hD : sourceTestDomain D K tag) :
    ∃ I : ℝ → HistoryTree 2,
      (∀ w, let J := I w
        ∃ z, J.skeleton.level z = freeQuantile D w ∧
          addressMeet J.skeleton (J.skeleton.terminal 0, 1) (J.skeleton.terminal 1, 1) = freeQuantile D w ∧
          (∀ i, i = 0 ∨ i = z ∨ i = J.skeleton.terminal 0 ∨ i = J.skeleton.terminal 1) ∧
          J.nextMark = 1 ∧ J.marks = [⟨0, some w, z⟩]) ∧
      ∀ (k : ℕ) (H : HistoryTree k) ζ color (P : SourceTest D k),
        Integrable (fun w => originalTestValue D ζ H.original P *
          graftValue D ζ color (pairGraft (I w).original) (fun _ => 1)) (freeRanks D.s) := by
  let h := fun w : ℝ => independentPairHistory_exists (freeQuantile D w) w
  let I := fun w => (h w).choose
  have horig (w) : (I w).original = pairOriginal (freeQuantile D w) := (h w).choose_spec.choose_spec.1
  refine ⟨I, fun w => ⟨_, (h w).choose_spec.choose_spec.2⟩, ?_⟩
  intro k H ζ color P
  simp_rw [horig]
  apply Integrable.const_mul
  let q (w : ℝ) := pairLevels (freeQuantile D w)
  have hq (j) : Measurable (q · j) := by
    rcases j with _ | _ | j
    · exact measurable_const
    · exact QuantitativeFollowup.parisiFreeQuantile_measurable _ _
    · exact measurable_const
  let A := pairGraft (pairOriginal 0)
  have h := graftValue_retime_measurable_bounded D (sourceDomain_positive_time hD) ζ color A
    (fun _ => 1) q hq (fun w => (pairOriginal (freeQuantile D w)).schedule)
  let _ : IsFiniteMeasure (freeRanks D.s) := Real.isFiniteMeasure_restrict_Ioo _ _
  exact integrable_of_measurable_bounded _ h.1 h.2

end SKUpper

namespace SKUpper
open Set

private structure EdgeSplit {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level) where
  tree : MarkedSkeleton (v+1) k
  emb : Fin (v+1) ↪ Fin (v+2)
  mid : Fin (v+2)
  root : emb 0 = 0
  fresh : ∀ j, emb j ≠ mid
  covers : ∀ u, u = mid ∨ ∃ j, u = emb j
  oldLevel : ∀ j, tree.level (emb j) = T.level j
  midLevel : tree.level mid = q
  topParent : tree.parent (emb i) = mid
  midParent : tree.parent mid = emb (T.parent i)
  oldParent : ∀ j, j ≠ i → tree.parent (emb j) = emb (T.parent j)
  terminals : ∀ a, tree.terminal a = emb (T.terminal a)

private def buildEdgeSplit {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i) : EdgeSplit T i q := by
  classical
  have hi₀ : i ≠ 0 := by
    rintro rfl
    rw [T.rootParent] at lo
    exact hi.not_ge lo.le
  let p := i.castSucc
  let e := p.succAbove
  have hp : p ≠ 0 := Fin.castSucc_ne_zero_iff.mpr hi₀
  have e₀ : e 0 = 0 := Fin.succAbove_ne_zero_zero hp
  have hep : e (T.parent i) < p :=
    (Fin.succAbove_lt_iff_castSucc_lt ..).mpr (Fin.castSucc_lt_castSucc_iff.mpr (T.parentEarlier i hi₀).1)
  have hpe : p < e i := (Fin.lt_succAbove_iff_le_castSucc ..).mpr le_rfl
  let L := p.insertNth (α := fun _ => Level) q T.level
  let P := p.insertNth (α := fun _ => Fin (v+2)) (e (T.parent i))
    (fun j => if j = i then p else e (T.parent j))
  have leq (j) : L (e j) = T.level j := Fin.insertNth_apply_succAbove ..
  have lp : L p = q := Fin.insertNth_apply_same ..
  have pp : P p = e (T.parent i) := Fin.insertNth_apply_same ..
  have pe (j) : P (e j) = if j = i then p else e (T.parent j) := Fin.insertNth_apply_succAbove ..
  let U : MarkedSkeleton (v+1) k :=
    { level := L
      parent := P
      terminal := fun a => e (T.terminal a)
      rootLevel := by rw [← e₀, leq, T.rootLevel]
      rootParent := by
        calc
          P 0 = P (e 0) := congrArg P e₀.symm
          _ = 0 := by rw [pe, ite_eq_right hi₀.symm, T.rootParent, e₀]
      parentEarlier := by
        intro j hj
        rcases Fin.eq_self_or_eq_succAbove p j with rfl | ⟨b,rfl⟩
        · rw [pp, leq, lp]
          exact ⟨hep,lo⟩
        · change P (e b) < e b ∧ L (P (e b)) < L (e b)
          have hb : b ≠ 0 := fun he => hj ((congrArg e he).trans e₀)
          rw [pe,leq]
          by_cases h : b = i
          · subst b
            simp only [ite_true, lp]
            exact ⟨hpe,hi⟩
          · rw [ite_eq_right h,leq]
            exact ⟨Fin.strictMono_succAbove _ (T.parentEarlier b hb).1,(T.parentEarlier b hb).2⟩
      ends := fun a => (leq _).trans (T.ends a)
      continues := by
        intro j hlt
        rcases Fin.eq_self_or_eq_succAbove p j with rfl | ⟨b,rfl⟩
        · exact ⟨e i, Fin.succAbove_ne_zero hp hi₀, by rw [pe,ite_eq_left rfl]⟩
        · obtain ⟨z,hz,hpar⟩ := T.continues b ((leq b).symm.trans_lt hlt)
          by_cases h : z = i
          · subst z
            exact ⟨p,hp,pp.trans (congrArg e hpar)⟩
          · exact ⟨e z, Fin.succAbove_ne_zero hp hz, by rw [pe,ite_eq_right h,hpar]⟩
      occupied := by
        intro j htop
        rcases Fin.eq_self_or_eq_succAbove p j with rfl | ⟨b,rfl⟩
        · exact ((lp.symm.trans htop).not_lt (hi.trans_le (T.level i).property.2)).elim
        · obtain ⟨a,ha⟩ := T.occupied b ((leq b).symm.trans htop)
          exact ⟨a,congrArg e ha⟩ }
  exact { tree := U, emb := ⟨e,(Fin.strictMono_succAbove p).injective⟩, mid := p
          root := e₀, fresh := Fin.succAbove_ne _, covers := Fin.eq_self_or_eq_succAbove p
          oldLevel := leq, midLevel := lp, midParent := pp, topParent := (pe i).trans (ite_eq_left rfl)
          oldParent := fun j h => (pe j).trans (ite_eq_right h), terminals := fun _ => rfl }

private theorem ascend_at_root {v k : ℕ} (T : MarkedSkeleton v k) (n : ℕ) : ascend T 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ascend, ih, T.rootParent]

private theorem ascend_saturates {v k : ℕ} (T : MarkedSkeleton v k) (n : ℕ)
    (b : Fin (v+1)) (hb : b.val ≤ n) : ascend T b n = 0 := by
  induction n generalizing b with
  | zero => exact Fin.ext (Nat.eq_zero_of_le_zero hb)
  | succ n ih =>
    rw [ascend_parent]
    by_cases h : b = 0
    · rw [h, T.rootParent, ascend_at_root]
    · apply ih
      have hp : (T.parent b).val < b.val := (T.parentEarlier b h).1
      omega

private theorem ancestry_iter {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    onAncestry T a b ↔ ∃ n, ascend T b n = a := by
  constructor
  · rintro ⟨n,_,h⟩
    exact ⟨n,h⟩
  · rintro ⟨n,h⟩
    by_cases hn : n ≤ v
    · exact ⟨n,hn,h⟩
    · have hb := b.isLt
      exact ⟨v,le_rfl,(ascend_saturates T v b (by omega)).trans ((ascend_saturates T n b (by omega)).symm.trans h)⟩

private theorem ancestry_step {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    onAncestry T a b ↔ a = b ∨ onAncestry T a (T.parent b) := by
  rw [ancestry_iter, ancestry_iter]
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero => exact Or.inl h.symm
    | succ n => exact Or.inr ⟨n,(ascend_parent T b n).symm.trans h⟩
  · rintro (rfl | ⟨n,h⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨n+1,(ascend_parent T b n).trans h⟩

private theorem ancestry_zero {v k : ℕ} (T : MarkedSkeleton v k) (a : Fin (v+1)) :
    onAncestry T a 0 ↔ a = 0 := by
  simp [ancestry_iter, ascend_at_root, eq_comm]

private theorem ancestry_refl {v k : ℕ} (T : MarkedSkeleton v k) (a : Fin (v+1)) :
    onAncestry T a a := ⟨0,Nat.zero_le _,rfl⟩

private theorem EdgeSplit.old_ancestry {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)}
    {q : Level} (S : EdgeSplit T i q) (a b : Fin (v+1)) :
    onAncestry S.tree (S.emb a) (S.emb b) ↔ onAncestry T a b := by
  by_cases hb : b = 0
  · subst b
    rw [S.root, ancestry_zero, ancestry_zero, ← S.root, S.emb.injective.eq_iff]
  · have ih := S.old_ancestry a (T.parent b)
    rw [ancestry_step S.tree _ (S.emb b), ancestry_step T a b, S.emb.injective.eq_iff]
    by_cases hbi : b = i
    · subst b
      rw [S.topParent, ancestry_step, S.midParent, or_iff_right (S.fresh a), ih]
    · rw [S.oldParent b hbi, ih]
termination_by b.val
decreasing_by exact (T.parentEarlier b hb).1

private theorem EdgeSplit.mid_ancestry {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)}
    {q : Level} (S : EdgeSplit T i q) (hi : i ≠ 0) (b : Fin (v+1)) :
    onAncestry S.tree S.mid (S.emb b) ↔ onAncestry T i b := by
  by_cases hb : b = 0
  · subst b
    rw [S.root, ancestry_zero, ancestry_zero]
    exact iff_of_false (S.root ▸ (S.fresh 0).symm) hi
  · by_cases hbi : b = i
    · subst b
      exact iff_of_true ((ancestry_step ..).mpr (Or.inr (S.topParent.symm ▸ ancestry_refl S.tree S.mid)))
        (ancestry_refl T i)
    · rw [ancestry_step S.tree S.mid (S.emb b), ancestry_step T i b, S.oldParent b hbi,
        or_iff_right (S.fresh b).symm, or_iff_right (Ne.symm hbi), S.mid_ancestry hi (T.parent b)]
termination_by b.val
decreasing_by exact (T.parentEarlier b hb).1

private def EdgeSplit.point {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)}
    {q : Level} (S : EdgeSplit T i q) (a : TreeAddress v) : TreeAddress (v+1) :=
  (if a.1 = i ∧ a.2 ≤ q then S.mid else S.emb a.1, a.2)

private theorem EdgeSplit.point_inj {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)}
    {q : Level} (S : EdgeSplit T i q) : Function.Injective S.point := by
  rintro ⟨j,x⟩ ⟨b,y⟩ h
  have hxy : x = y := congrArg Prod.snd h
  subst y
  have h' := congrArg Prod.fst h
  change (if j = i ∧ x ≤ q then S.mid else S.emb j) = (if b = i ∧ x ≤ q then S.mid else S.emb b) at h'
  split at h' <;> split at h'
  · rename_i h₁ h₂
    rw [h₁.1,h₂.1]
  · exact ((S.fresh b).symm h').elim
  · exact (S.fresh j h').elim
  · rw [S.emb.injective h']

private theorem EdgeSplit.point_legal {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)}
    {q : Level} (S : EdgeSplit T i q) (hi : q < T.level i) (a : TreeAddress v)
    (ha : legalAddress T a) : legalAddress S.tree (S.point a) := by
  rcases a with ⟨b,x⟩
  by_cases h : b = i
  · subst b
    by_cases hx : x ≤ q
    · change legalAddress S.tree (if i = i ∧ x ≤ q then _ else _,x)
      rw [ite_eq_left ⟨rfl,hx⟩]
      rcases hx.eq_or_lt with rfl | hx'
      · exact Or.inl S.midLevel.symm
      · apply Or.inr
        rw [S.midParent,S.oldLevel,S.midLevel]
        rcases ha with he | hh
        · exact (hx'.not_ge (hi.le.trans (show x = T.level i from he).symm.le)).elim
        · exact ⟨hh.1,hx'⟩
    · change legalAddress S.tree (if i = i ∧ x ≤ q then _ else _,x)
      rw [ite_eq_right (fun h => hx h.2)]
      rcases ha with he | hh
      · exact Or.inl (he.trans (S.oldLevel i).symm)
      · apply Or.inr
        rw [S.topParent,S.midLevel,S.oldLevel]
        exact ⟨lt_of_not_ge hx,hh.2⟩
  · change legalAddress S.tree (if b = i ∧ x ≤ q then _ else _,x)
    rw [ite_eq_right (fun h' => h h'.1)]
    rcases ha with he | hh
    · exact Or.inl (he.trans (S.oldLevel b).symm)
    · apply Or.inr
      rw [S.oldParent b h,S.oldLevel,S.oldLevel]
      exact hh

end SKUpper

namespace SKUpper
open Set

private theorem root_onAncestry {v k : ℕ} (T : MarkedSkeleton v k) (b : Fin (v+1)) :
    onAncestry T 0 b := ⟨v,le_rfl,ascend_saturates T v b (by have := b.isLt; omega)⟩

private theorem onAncestry_level {v k : ℕ} (T : MarkedSkeleton v k) {a b : Fin (v+1)}
    (h : onAncestry T a b) : T.level a ≤ T.level b := by
  obtain ⟨n,_,rfl⟩ := h
  exact ascend_level_le T b n

private theorem EdgeSplit.anc_mid {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)} {q : Level}
    (S : EdgeSplit T i q) (a : Fin (v+1)) :
    onAncestry S.tree (S.emb a) S.mid ↔ onAncestry T a (T.parent i) := by
  rw [ancestry_step, or_iff_right (S.fresh a), S.midParent, S.old_ancestry]

private theorem EdgeSplit.anc_point {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)} {q : Level}
    (S : EdgeSplit T i q) (a : Fin (v+1)) (b : TreeAddress v) :
    onAncestry S.tree (S.emb a) (S.point b).1 → onAncestry T a b.1 := by
  change onAncestry S.tree _ (if _ then _ else _) → _
  split
  · next h =>
      rw [h.1, S.anc_mid]
      exact fun h' => (ancestry_step T a i).mpr (Or.inr h')
  · exact (S.old_ancestry ..).mp

private theorem EdgeSplit.lift_anc_point {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)} {q : Level}
    (S : EdgeSplit T i q) (a : Fin (v+1)) (b : TreeAddress v) (h : a ≠ i ∨ b.1 ≠ i)
    (hb : onAncestry T a b.1) : onAncestry S.tree (S.emb a) (S.point b).1 := by
  change onAncestry S.tree _ (if _ then _ else _)
  split
  · next he =>
      have hne : a ≠ i := h.resolve_right (not_not.mpr he.1)
      rw [he.1, ancestry_step, or_iff_right hne] at hb
      exact (S.anc_mid a).mpr hb
  · exact (S.old_ancestry ..).mpr hb

private theorem EdgeSplit.mid_point {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)} {q : Level}
    (S : EdgeSplit T i q) (hi : i ≠ 0) (a : TreeAddress v) :
    onAncestry S.tree S.mid (S.point a).1 ↔ onAncestry T i a.1 := by
  change onAncestry S.tree _ (if _ then _ else _) ↔ _
  split
  · next h => rw [h.1]; exact iff_of_true (ancestry_refl ..) (ancestry_refl ..)
  · exact S.mid_ancestry hi a.1

private theorem EdgeSplit.points_diff {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)} {q : Level}
    (S : EdgeSplit T i q) (a b : TreeAddress v) (h : a.1 ≠ b.1) :
    (S.point a).1 ≠ (S.point b).1 := by
  change (if _ then S.mid else S.emb a.1) ≠ (if _ then S.mid else S.emb b.1)
  split <;> split
  · next ha hb => exact (h (ha.1.trans hb.1.symm)).elim
  · exact (S.fresh _).symm
  · exact S.fresh _
  · exact fun he => h (S.emb.injective he)

private theorem EdgeSplit.points_ancestry {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)}
    {q : Level} (S : EdgeSplit T i q) (hi : i ≠ 0) (a b : TreeAddress v) (h : a.1 ≠ b.1) :
    onAncestry S.tree (S.point a).1 (S.point b).1 ↔ onAncestry T a.1 b.1 := by
  change onAncestry S.tree (if _ then S.mid else S.emb a.1) (S.point b).1 ↔ _
  split
  · next ha => rw [S.mid_point hi, ha.1]
  · refine ⟨S.anc_point a.1 b, S.lift_anc_point a.1 b ?_⟩
    by_cases he : a.1 = i
    · exact Or.inr (fun he' => h (he.trans he'.symm))
    · exact Or.inl he

private def commonLevels {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) : Set ℝ :=
  {x | ∃ u, onAncestry T u a ∧ onAncestry T u b ∧ x = (T.level u : ℝ)}

private theorem commonLevels_nonempty {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    (commonLevels T a b).Nonempty := ⟨_, 0, root_onAncestry T a, root_onAncestry T b, rfl⟩

private theorem commonLevels_bdd {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    BddAbove (commonLevels T a b) := ⟨1, by rintro _ ⟨u,_,_,rfl⟩; exact (T.level u).property.2⟩

private theorem EdgeSplit.common_sup {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)}
    {q : Level} (S : EdgeSplit T i q) (hi : i ≠ 0) (hq : q < T.level i) (a b : TreeAddress v)
    (hab : ¬ onAncestry T a.1 b.1) (hba : ¬ onAncestry T b.1 a.1) :
    sSup (commonLevels S.tree (S.point a).1 (S.point b).1) = sSup (commonLevels T a.1 b.1) := by
  apply le_antisymm
  · apply csSup_le (commonLevels_nonempty ..)
    rintro _ ⟨z,ha,hb,rfl⟩
    rcases S.covers z with rfl | ⟨u,rfl⟩
    · rw [S.midLevel]
      exact (show (q:ℝ) ≤ T.level i from hq.le).trans (le_csSup (commonLevels_bdd T a.1 b.1)
        ⟨i,(S.mid_point hi a).mp ha,(S.mid_point hi b).mp hb,rfl⟩)
    · rw [S.oldLevel]
      exact le_csSup (commonLevels_bdd ..) ⟨u,S.anc_point _ _ ha,S.anc_point _ _ hb,rfl⟩
  · apply csSup_le_csSup (commonLevels_bdd ..) (commonLevels_nonempty ..)
    rintro _ ⟨u,ha,hb,rfl⟩
    have hua : u ≠ i ∨ a.1 ≠ i := by
      by_cases hu : u = i
      · exact Or.inr fun he => hab (he.symm ▸ (hu ▸ hb))
      · exact Or.inl hu
    have hub : u ≠ i ∨ b.1 ≠ i := by
      by_cases hu : u = i
      · exact Or.inr fun he => hba (he.symm ▸ (hu ▸ ha))
      · exact Or.inl hu
    exact ⟨S.emb u,S.lift_anc_point _ a hua ha,S.lift_anc_point _ b hub hb,
      congrArg Subtype.val (S.oldLevel u).symm⟩

private theorem EdgeSplit.meets {v k : ℕ} {T : MarkedSkeleton v k} {i : Fin (v+1)}
    {q : Level} (S : EdgeSplit T i q) (hi : i ≠ 0) (hq : q < T.level i) (a b : TreeAddress v) :
    addressMeet S.tree (S.point a) (S.point b) = addressMeet T a b := by
  classical
  by_cases h : a.1 = b.1
  · rcases a with ⟨a,x⟩
    rcases b with ⟨b,y⟩
    change a = b at h
    subst b
    have hmid := (S.mid_ancestry hi i).mpr (ancestry_refl T i)
    have htop : ¬ onAncestry S.tree (S.emb i) S.mid := by
      intro he
      have ht := onAncestry_level S.tree he
      rw [S.oldLevel,S.midLevel] at ht
      exact hq.not_ge ht
    by_cases ha : a = i
    · subst a
      by_cases hx : x ≤ q <;> by_cases hy : y ≤ q
      · simp [EdgeSplit.point, addressMeet, hx, hy]
      · simp [EdgeSplit.point, addressMeet, hx, hy, (S.fresh i).symm, hmid, min_eq_left (hx.trans (le_of_not_ge hy))]
      · simp [EdgeSplit.point, addressMeet, hx, hy, S.fresh i, hmid, htop, min_eq_right (hy.trans (le_of_not_ge hx))]
      · simp [EdgeSplit.point, addressMeet, hx, hy]
    · simp [EdgeSplit.point, addressMeet, ha]
  · have hn := S.points_diff a b h
    unfold addressMeet
    rw [ite_eq_right hn, ite_eq_right h]
    rw [S.points_ancestry hi a b h, S.points_ancestry hi b a (Ne.symm h)]
    by_cases hab : onAncestry T a.1 b.1
    · rw [ite_eq_left hab,ite_eq_left hab]; rfl
    · rw [ite_eq_right hab,ite_eq_right hab]
      by_cases hba : onAncestry T b.1 a.1
      · rw [ite_eq_left hba,ite_eq_left hba]; rfl
      · rw [ite_eq_right hba,ite_eq_right hba]
        exact congrArg _ (S.common_sup hi hq a b hab hba)

private theorem subdivideSkeletonAtAddress {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i) :
    ∃ (U : MarkedSkeleton (v+1) k) (e : Fin (v+1) ↪ Fin (v+2)) (z : Fin (v+2))
      (p : TreeAddress v → TreeAddress (v+1)),
      U.level z = q ∧ p (i,q) = (z,q) ∧
      (∀ a, a = z ∨ ∃ j, a = e j) ∧ Function.Injective p ∧
      (∀ a, (p a).2 = a.2) ∧ (∀ a, legalAddress T a → legalAddress U (p a)) ∧
      (∀ a b, addressMeet U (p a) (p b) = addressMeet T a b) ∧
      (∀ j, p (j,T.level j) = (e j,U.level (e j))) ∧ ∀ a, U.terminal a = e (T.terminal a) := by
  let S := buildEdgeSplit T i q lo hi
  have hne : i ≠ 0 := by
    rintro rfl
    rw [T.rootParent] at lo
    exact hi.not_ge lo.le
  refine ⟨S.tree,S.emb,S.mid,S.point,S.midLevel,by simp [EdgeSplit.point],S.covers,
    S.point_inj,fun _ => rfl,S.point_legal hi,S.meets hne hi,?_,S.terminals⟩
  intro j
  have h : ¬ (j = i ∧ T.level j ≤ q) := by
    rintro ⟨rfl,h⟩
    exact hi.not_ge h
  simp [EdgeSplit.point,h,S.oldLevel]

end SKUpper

namespace SKUpper
open Set FourPapersCommon

private theorem ascend_add_steps {v k : ℕ} (T : MarkedSkeleton v k) (b : Fin (v+1)) (m n : ℕ) :
    ascend T b (m+n) = ascend T (ascend T b m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg T.parent ih

private theorem ancestry_trans {v k : ℕ} {T : MarkedSkeleton v k} {a b c : Fin (v+1)}
    (h : onAncestry T a b) (h' : onAncestry T b c) : onAncestry T a c := by
  obtain ⟨m,_,hm⟩ := h
  obtain ⟨n,_,hn⟩ := h'
  apply (ancestry_iter ..).mpr
  exact ⟨n+m, by rw [ascend_add_steps,hn,hm]⟩

private theorem ancestry_strict_level {v k : ℕ} (T : MarkedSkeleton v k) {a b : Fin (v+1)}
    (hab : onAncestry T a b) (hne : a ≠ b) : T.level a < T.level b := by
  have hb : b ≠ 0 := by
    rintro rfl
    exact hne ((ancestry_zero T a).mp hab)
  exact (onAncestry_level T (((ancestry_step ..).mp hab).resolve_left hne)).trans_lt
    (T.parentEarlier b hb).2

private theorem hasTerminalAbove {v k : ℕ} (T : MarkedSkeleton v k) (a : Fin (v+1)) :
    ∃ b, onAncestry T a (T.terminal b) := by
  by_cases h : T.level a = 1
  · obtain ⟨b,hb⟩ := T.occupied a h
    exact ⟨b,hb ▸ ancestry_refl T a⟩
  · obtain ⟨c,hc,hp⟩ := T.continues a (lt_of_le_of_ne (T.level a).property.2 h)
    obtain ⟨b,hb⟩ := hasTerminalAbove T c
    exact ⟨b,ancestry_trans ((ancestry_step T a c).mpr (Or.inr (hp ▸ ancestry_refl T a))) hb⟩
termination_by v - a.val
decreasing_by
  have hlt := (T.parentEarlier c hc).1
  rw [hp] at hlt
  have _hlt' : a.val < c.val := hlt
  have := c.isLt
  omega

private def ownerAt {v k : ℕ} (T : MarkedSkeleton v k) (b : Fin (v+1)) (q : Level) : Fin (v+1) :=
  if _hb : b = 0 then 0
  else if q ≤ T.level (T.parent b) then ownerAt T (T.parent b) q else b
termination_by b.val
decreasing_by exact (T.parentEarlier b _hb).1

private theorem owner_spec {v k : ℕ} (T : MarkedSkeleton v k) (b : Fin (v+1)) (q : Level)
    (hb : q ≤ T.level b) :
    onAncestry T (ownerAt T b q) b ∧ q ≤ T.level (ownerAt T b q) ∧
      (ownerAt T b q = 0 ∨ T.level (T.parent (ownerAt T b q)) < q) := by
  rw [ownerAt]
  split
  · next he => subst b; exact ⟨ancestry_refl ..,hb,Or.inl rfl⟩
  · next hn =>
      split
      · next h =>
          obtain ⟨ha,hl,ho⟩ := owner_spec T (T.parent b) q h
          exact ⟨(ancestry_step ..).mpr (Or.inr ha),hl,ho⟩
      · next h => exact ⟨ancestry_refl ..,hb,Or.inr (lt_of_not_ge h)⟩
termination_by b.val
decreasing_by exact (T.parentEarlier b (by assumption)).1

private theorem owner_at_ancestor {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1))
    (q : Level) (h : onAncestry T a b) (hq : q ≤ T.level a) :
    ownerAt T b q = ownerAt T a q := by
  by_cases he : a = b
  · rw [he]
  have hb : b ≠ 0 := by
    rintro rfl
    exact he ((ancestry_zero ..).mp h)
  have ha := ((ancestry_step ..).mp h).resolve_left he
  conv_lhs => rw [ownerAt, dite_eq_right hb, ite_eq_left (hq.trans (onAncestry_level T ha))]
  exact owner_at_ancestor T a (T.parent b) q ha hq
termination_by b.val
decreasing_by exact (T.parentEarlier b hb).1

private theorem owner_at_vertex {v k : ℕ} (T : MarkedSkeleton v k) (b : Fin (v+1)) :
    ownerAt T b (T.level b) = b := by
  rw [ownerAt]
  split
  · next h => exact h.symm
  · next h => rw [ite_eq_right (T.parentEarlier b h).2.not_ge]

private def labelOwner {v k : ℕ} (T : MarkedSkeleton v k) (s : Fin k) (q : Level) :=
  ownerAt T (T.terminal s) q

private theorem labelOwner_spec {v k : ℕ} (T : MarkedSkeleton v k) (s : Fin k) (q : Level) :
    onAncestry T (labelOwner T s q) (T.terminal s) ∧ q ≤ T.level (labelOwner T s q) ∧
      (labelOwner T s q = 0 ∨ T.level (T.parent (labelOwner T s q)) < q) :=
  owner_spec T _ q ((T.ends s).symm ▸ q.property.2)

private theorem labelOwner_legal {v k : ℕ} (T : MarkedSkeleton v k) (s : Fin k) (q : Level) :
    legalAddress T (labelOwner T s q,q) := by
  obtain ⟨_,hle,he | hp⟩ := labelOwner_spec T s q
  · rw [he,T.rootLevel] at hle
    exact Or.inl (by rw [he,T.rootLevel]; exact le_antisymm hle q.property.1)
  · rcases hle.eq_or_lt with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hp,h⟩

private theorem owner_down {v k : ℕ} (T : MarkedSkeleton v k) (s : Fin k) {q r : Level}
    (hqr : q ≤ r) : labelOwner T s q = ownerAt T (labelOwner T s r) q :=
  owner_at_ancestor T _ _ q (labelOwner_spec T s r).1 (hqr.trans (labelOwner_spec T s r).2.1)

private theorem owner_zero {v k : ℕ} (T : MarkedSkeleton v k) (s : Fin k) :
    labelOwner T s 0 = 0 := by
  have h := owner_at_ancestor T 0 (T.terminal s) 0 (root_onAncestry ..) (by rw [T.rootLevel])
  exact h.trans (T.rootLevel ▸ owner_at_vertex T 0)

private theorem owner_one {v k : ℕ} (T : MarkedSkeleton v k) (s : Fin k) :
    labelOwner T s 1 = T.terminal s := (T.ends s) ▸ owner_at_vertex T (T.terminal s)

private theorem owner_segment {v k : ℕ} (T : MarkedSkeleton v k) (s : Fin k) {q r : Level}
    (hqr : q < r) (hgap : ∀ b, T.level b < r → T.level b ≤ q) :
    samePositiveSegment T (labelOwner T s q,q) (labelOwner T s r,r) := by
  let a := labelOwner T s q
  let b := labelOwner T s r
  have hA := labelOwner_spec T s q
  have hB := labelOwner_spec T s r
  have hab : onAncestry T a b := by
    change onAncestry T (labelOwner T s q) b
    rw [owner_down T s hqr.le]
    exact (owner_spec T b q (hqr.le.trans hB.2.1)).1
  refine ⟨hqr,?_⟩
  by_cases he : a = b
  · exact Or.inl he
  · have hb : b ≠ 0 := by
      intro hb
      exact he (hb ▸ (ancestry_zero ..).mp (hb ▸ hab))
    have hp : T.level (T.parent b) < r := hB.2.2.resolve_left hb
    have hac : onAncestry T a (T.parent b) := ((ancestry_step ..).mp hab).resolve_left he
    have hl := onAncestry_level T hac
    have hc := hgap (T.parent b) hp
    have hq : q = T.level a := le_antisymm hA.2.1 (hl.trans hc)
    refine Or.inr ⟨hq,hb,?_⟩
    by_contra hne
    have hlt := ancestry_strict_level T hac (Ne.symm hne)
    exact (not_lt_of_ge (hq ▸ hc)) hlt

end SKUpper

namespace SKUpper
open FourPapersCommon Set

private structure SkeletonGrid {v k : ℕ} (T : MarkedSkeleton v k) where
  depth : ℕ
  time : ℕ → Level
  anti : Antitone time
  first : time 0 = 1
  last : time depth = 0
  strict : ∀ j < depth, time (j+1) < time j
  noGap : ∀ j b, T.level b < time j → T.level b ≤ time (j+1)
  covers : ∀ b, ∃ j ≤ depth, time j = T.level b

private def skeletonGrid {v k : ℕ} (T : MarkedSkeleton v k) : SkeletonGrid T := by
  classical
  let S := insert (0 : Level) (insert 1 (Finset.univ.image T.level))
  have hz : 0 ∈ S := by simp [S]
  have ho : 1 ∈ S := by simp [S]
  have hmem (b) : T.level b ∈ S := by simp [S]
  let n := S.card - 1
  have hcard : S.card = n+1 := by
    have hn := Finset.card_pos.mpr ⟨0,hz⟩
    dsimp [n]
    omega
  let e := S.orderIsoOfFin hcard
  let ix (j : ℕ) : Fin (n+1) := ⟨n-j,by omega⟩
  let t := fun j => (e (ix j)).val
  refine ⟨n,t,fun _ _ h => e.monotone (show ix _ ≤ ix _ from Nat.sub_le_sub_left h n),?_,?_,?_,?_,?_⟩
  · apply le_antisymm (show t 0 ≤ (1 : Level) from (t 0).property.2)
    have h : e.symm ⟨1,ho⟩ ≤ ix 0 := by
      change (e.symm ⟨1,ho⟩).val ≤ n-0
      have := (e.symm ⟨1,ho⟩).isLt
      omega
    exact (show (⟨1,ho⟩ : S) ≤ e (ix 0) by simpa only [e.apply_symm_apply] using e.monotone h)
  · apply le_antisymm _ (show (0 : Level) ≤ t n from (t n).property.1)
    have h : ix n ≤ e.symm ⟨0,hz⟩ := by change n-n ≤ _; omega
    exact (show e (ix n) ≤ (⟨0,hz⟩ : S) by simpa only [e.apply_symm_apply] using e.monotone h)
  · intro j hj
    exact e.strictMono (show ix (j+1) < ix j by change n-(j+1) < n-j; omega)
  · intro j b h
    let z := e.symm ⟨T.level b,hmem b⟩
    have hz' : e z = ⟨T.level b,hmem b⟩ := e.apply_symm_apply _
    have h' : z < ix j := e.lt_iff_lt.mp (by rw [hz']; exact h)
    have hzle : z ≤ ix (j+1) := by
      change z.val < n-j at h'
      change z.val ≤ n-(j+1)
      omega
    have := e.monotone hzle
    rw [hz'] at this
    exact this
  · intro b
    let z := e.symm ⟨T.level b,hmem b⟩
    refine ⟨n-z.val,by omega,?_⟩
    have he : ix (n-z.val) = z := by
      apply Fin.ext
      have := z.isLt
      change n-(n-z.val) = z.val
      omega
    exact congrArg Subtype.val ((congrArg e he).trans (e.apply_symm_apply _))

private def compatibleEdges {v k j : ℕ} (T : MarkedSkeleton v k) (q : ℕ → Level)
    (U : FiniteTerminalGenealogy j) (pt : List FieldStep → TreeAddress v) : Prop :=
  ∀ p s d d', fieldNodeDepth U p = some d → fieldNodeDepth U (p ++ [s]) = some d' →
    if q d = q d' then pt (p ++ [s]) = pt p else samePositiveSegment T (pt p) (pt (p ++ [s]))

private def contractEqualTime {v j : ℕ} (q : ℕ → Level) (U : FiniteTerminalGenealogy j)
    (pt : List FieldStep → TreeAddress v) : Prop :=
  ∀ p r d d', fieldNodeDepth U p = some d → fieldNodeDepth U r = some d' → pt p = pt r →
    ∃ c m, c <+: p ∧ c <+: r ∧ fieldNodeDepth U c = some m ∧ q m = q d ∧ q m = q d'

private structure NativePiece {v k : ℕ} (T : MarkedSkeleton v k) (Q : SkeletonGrid T)
    (j : ℕ) (s : Finset (Fin k)) (u : Fin (v+1)) where
  tree : FiniteTerminalGenealogy j
  label : SpinAddress tree → Fin k
  injective : Function.Injective label
  labels : ∀ l, l ∈ s ↔ ∃ a, label a = l
  point : List FieldStep → TreeAddress v
  root : point [] = (u,Q.time j)
  owners : ∀ p d, fieldNodeDepth tree p = some d →
    ∃ a ∈ s, point p = (labelOwner T a (Q.time d),Q.time d)
  hits : ∀ a ∈ s, ∀ d ≤ j, ∃ p, fieldNodeDepth tree p = some d ∧
    point p = (labelOwner T a (Q.time d),Q.time d)
  edges : compatibleEdges T Q.time tree point
  zeroOnly : contractEqualTime Q.time tree point
  terminals : ∀ b, point (terminalNode tree b) = (T.terminal (label b),1)

private theorem NativePiece.time_at {v k j : ℕ} {T : MarkedSkeleton v k} {Q : SkeletonGrid T}
    {s : Finset (Fin k)} {u : Fin (v+1)} (P : NativePiece T Q j s u) {p : List FieldStep} {d : ℕ}
    (h : fieldNodeDepth P.tree p = some d) : (P.point p).2 = Q.time d := by
  obtain ⟨_,_,he⟩ := P.owners _ _ h
  exact congrArg Prod.snd he

private def singlePiece {v k : ℕ} (T : MarkedSkeleton v k) (Q : SkeletonGrid T) (a : Fin k) :
    NativePiece T Q 0 {a} (T.terminal a) where
  tree := .leaf
  label := fun _ => a
  injective := fun _ _ _ => Subsingleton.elim _ _
  labels := by intro l; simp [eq_comm]
  point := fun _ => (T.terminal a,1)
  root := by rw [Q.first]
  owners := by
    intro p d h
    cases p with
    | nil => obtain rfl := Option.some.inj h; exact ⟨a,by simp,by rw [Q.first,owner_one]⟩
    | cons _ _ => simp [fieldNodeDepth] at h
  hits := by
    intro l hl d hd
    obtain rfl := Nat.eq_zero_of_le_zero hd
    obtain rfl := Finset.mem_singleton.mp hl
    exact ⟨[],rfl,by rw [Q.first,owner_one]⟩
  edges := by
    intro p s d d' hp h
    cases p <;> simp [fieldNodeDepth] at h
  zeroOnly := by
    intro p r d d' hp hr _
    cases p <;> cases r <;> simp_all [fieldNodeDepth]
  terminals := fun _ => rfl

private def advancePoint {v : ℕ} (root : TreeAddress v) (f : List FieldStep → TreeAddress v) :
    List FieldStep → TreeAddress v
  | .advance :: p => f p
  | _ => root

private def advancePiece {v k j : ℕ} {T : MarkedSkeleton v k} {Q : SkeletonGrid T}
    {s : Finset (Fin k)} {b : Fin (v+1)} (P : NativePiece T Q j s b)
    (u : Fin (v+1)) (hs : s.Nonempty) (hu : ∀ l ∈ s, labelOwner T l (Q.time (j+1)) = u)
    (hseg : samePositiveSegment T (u,Q.time (j+1)) (b,Q.time j)) :
    NativePiece T Q (j+1) s u := by
  let rt := (u,Q.time (j+1))
  let pt := advancePoint rt P.point
  refine { tree := .advance P.tree, label := P.label, injective := P.injective, labels := P.labels
           point := pt, root := rfl, owners := ?_, hits := ?_, edges := ?_, zeroOnly := ?_
           terminals := P.terminals }
  · intro p d h
    cases p with
    | nil =>
      obtain rfl := Option.some.inj h
      obtain ⟨l,hl⟩ := hs
      exact ⟨l,hl,by change rt = _; rw [hu l hl]⟩
    | cons z p =>
      cases z <;> simp only [fieldNodeDepth] at h
      case advance => exact P.owners p d h
      all_goals contradiction
  · intro a ha d hd
    rcases Nat.eq_or_lt_of_le hd with rfl | hd
    · exact ⟨[],rfl,by change rt = _; rw [hu a ha]⟩
    · obtain ⟨p,hp,hpt⟩ := P.hits a ha d (by omega)
      exact ⟨.advance :: p,hp,hpt⟩
  · intro p z d d' hp h
    cases p with
    | nil =>
      obtain rfl := Option.some.inj hp
      cases z <;> simp only [List.nil_append,fieldNodeDepth] at h
      case advance =>
        obtain rfl := Option.some.inj h
        rw [ite_eq_right hseg.1.ne]
        change samePositiveSegment T rt (P.point [])
        exact P.root.symm ▸ hseg
      all_goals contradiction
    | cons s p =>
      cases s <;> simp only [fieldNodeDepth] at hp
      case advance => exact P.edges p z d d' hp h
      all_goals contradiction
  · intro p r d d' hp hr he
    have loc : ∀ p d, fieldNodeDepth (.advance P.tree) p = some d → (pt p).2 = Q.time d := by
      rintro (_ | ⟨z,p⟩) d h
      · obtain rfl := Option.some.inj h; rfl
      · cases z <;> simp only [fieldNodeDepth] at h
        case advance => exact P.time_at h
        all_goals contradiction
    have heq : Q.time d = Q.time d' :=
      (loc p d hp).symm.trans ((congrArg Prod.snd he).trans (loc r d' hr))
    cases p with
    | nil =>
      obtain rfl := Option.some.inj hp
      exact ⟨[],_,List.nil_prefix,List.nil_prefix,rfl,rfl,heq⟩
    | cons s p =>
      cases r with
      | nil =>
        obtain rfl := Option.some.inj hr
        exact ⟨[],_,List.nil_prefix,List.nil_prefix,rfl,heq.symm,rfl⟩
      | cons t r =>
        cases s <;> cases t <;> simp only [fieldNodeDepth] at hp hr
        case advance.advance =>
          obtain ⟨c,m,hp',hr',hc,hm,hm'⟩ := P.zeroOnly p r d d' hp hr he
          exact ⟨.advance::c,m,List.cons_prefix_cons.mpr ⟨rfl,hp'⟩,
            List.cons_prefix_cons.mpr ⟨rfl,hr'⟩,hc,hm,hm'⟩
        all_goals contradiction

end SKUpper

namespace SKUpper
open FourPapersCommon Set

private def forkPoint {v : ℕ} (r : TreeAddress v) (l h : List FieldStep → TreeAddress v) :
    List FieldStep → TreeAddress v
  | .left :: p => l p
  | .right :: p => h p
  | _ => r

private def separatedAbove {v k : ℕ} (T : MarkedSkeleton v k) (Q : SkeletonGrid T) (j : ℕ)
    (s t : Finset (Fin k)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ t, ∀ d ≤ j, Q.time j < Q.time d →
    labelOwner T a (Q.time d) ≠ labelOwner T b (Q.time d)

private theorem forkCrossTime {v k j : ℕ} {T : MarkedSkeleton v k} {Q : SkeletonGrid T}
    {s t : Finset (Fin k)} {u : Fin (v+1)} (P : NativePiece T Q j s u) (R : NativePiece T Q j t u)
    (hs : separatedAbove T Q j s t) {p r : List FieldStep} {d d' : ℕ}
    (hp : fieldNodeDepth P.tree p = some d) (hr : fieldNodeDepth R.tree r = some d')
    (he : P.point p = R.point r) : Q.time j = Q.time d ∧ Q.time j = Q.time d' := by
  obtain ⟨a,ha,he₁⟩ := P.owners _ _ hp
  obtain ⟨b,hb,he₂⟩ := R.owners _ _ hr
  have eq := he₁.symm.trans (he.trans he₂)
  have eq' : Q.time d = Q.time d' := congrArg Prod.snd eq
  have h₁ : labelOwner T a (Q.time d) = labelOwner T b (Q.time d') := congrArg Prod.fst eq
  obtain ⟨m,_,hm,hm'⟩ := native_prefix P.tree (p := []) List.nil_prefix hp
  have hd := hm.trans hm'
  have ht : Q.time j = Q.time d := by
    apply le_antisymm (Q.anti hd)
    by_contra! h
    rw [← eq'] at h₁
    exact hs a ha b hb d hd h h₁
  exact ⟨ht,ht.trans eq'⟩

private def forkPiece {v k j : ℕ} {T : MarkedSkeleton v k} {Q : SkeletonGrid T}
    {s t : Finset (Fin k)} {u : Fin (v+1)} (P : NativePiece T Q j s u) (R : NativePiece T Q j t u)
    (hdis : Disjoint s t) (hs : separatedAbove T Q j s t) :
    NativePiece T Q j (s ∪ t) u := by
  classical
  let pt := forkPoint (u,Q.time j) P.point R.point
  have dis (a b) : P.label a ≠ R.label b := by
    intro he
    exact Finset.disjoint_left.mp hdis ((P.labels _).mpr ⟨a,rfl⟩) ((R.labels _).mpr ⟨b,he.symm⟩)
  refine { tree := .fork P.tree R.tree, label := Sum.elim P.label R.label, injective := ?_,
           labels := ?_, point := pt, root := rfl, owners := ?_, hits := ?_, edges := ?_,
           zeroOnly := ?_, terminals := ?_ }
  · rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (P.injective he)
    · exact (dis a b he).elim
    · exact (dis b a he.symm).elim
    · exact congrArg Sum.inr (R.injective he)
  · intro l
    rw [Finset.mem_union, P.labels, R.labels]
    constructor
    · rintro (⟨a,h⟩|⟨b,h⟩)
      · exact ⟨.inl a,h⟩
      · exact ⟨.inr b,h⟩
    · rintro ⟨a|b,h⟩
      · exact Or.inl ⟨a,h⟩
      · exact Or.inr ⟨b,h⟩
  · intro p d hp
    cases p with
    | nil =>
      obtain rfl := Option.some.inj hp
      obtain ⟨a,ha,he⟩ := P.owners [] _ (native_depth_nil _)
      exact ⟨a,Finset.mem_union_left _ ha,P.root.symm.trans he⟩
    | cons z p =>
      cases z <;> simp only [fieldNodeDepth] at hp
      case left =>
        obtain ⟨a,ha,he⟩ := P.owners _ _ hp
        exact ⟨a,Finset.mem_union_left _ ha, he⟩
      case right =>
        obtain ⟨a,ha,he⟩ := R.owners _ _ hp
        exact ⟨a,Finset.mem_union_right _ ha, he⟩
      all_goals contradiction
  · intro a ha d hd
    rcases Finset.mem_union.mp ha with ha|ha
    · obtain ⟨p,hp,he⟩ := P.hits a ha d hd
      exact ⟨.left::p,hp,he⟩
    · obtain ⟨p,hp,he⟩ := R.hits a ha d hd
      exact ⟨.right::p,hp,he⟩
  · intro p z d d' hp h
    cases p with
    | nil =>
      obtain rfl := Option.some.inj hp
      cases z <;> simp only [List.nil_append, fieldNodeDepth] at h
      case left =>
        obtain rfl := Option.some.inj h
        rw [ite_eq_left rfl]
        exact P.root
      case right =>
        obtain rfl := Option.some.inj h
        rw [ite_eq_left rfl]
        exact R.root
      all_goals contradiction
    | cons w p =>
      cases w <;> simp only [fieldNodeDepth] at hp
      case left => exact P.edges p z d d' hp h
      case right => exact R.edges p z d d' hp h
      all_goals contradiction
  · intro p r d d' hp hr he
    have loc : ∀ p d, fieldNodeDepth (.fork P.tree R.tree) p = some d → (pt p).2 = Q.time d := by
      rintro (_ | ⟨z,p⟩) d h
      · obtain rfl := Option.some.inj h; rfl
      · cases z <;> simp only [fieldNodeDepth] at h
        case left => exact P.time_at h
        case right => exact R.time_at h
        all_goals contradiction
    have eq' := (loc p d hp).symm.trans ((congrArg Prod.snd he).trans (loc r d' hr))
    cases p with
    | nil =>
      obtain rfl := Option.some.inj hp
      exact ⟨[],_,List.nil_prefix,List.nil_prefix,rfl,rfl,eq'⟩
    | cons z p =>
      cases r with
      | nil =>
        obtain rfl := Option.some.inj hr
        exact ⟨[],_,List.nil_prefix,List.nil_prefix,rfl,eq'.symm,rfl⟩
      | cons w r =>
        cases z <;> cases w <;> simp only [fieldNodeDepth] at hp hr
        case left.left =>
          obtain ⟨c,m,hl,hr,hc,hm,hm'⟩ := P.zeroOnly _ _ _ _ hp hr he
          exact ⟨.left::c,m,List.cons_prefix_cons.mpr ⟨rfl,hl⟩,
            List.cons_prefix_cons.mpr ⟨rfl,hr⟩,hc,hm,hm'⟩
        case right.right =>
          obtain ⟨c,m,hl,hr,hc,hm,hm'⟩ := R.zeroOnly _ _ _ _ hp hr he
          exact ⟨.right::c,m,List.cons_prefix_cons.mpr ⟨rfl,hl⟩,
            List.cons_prefix_cons.mpr ⟨rfl,hr⟩,hc,hm,hm'⟩
        case left.right =>
          obtain ⟨hl,hr⟩ := forkCrossTime P R hs hp hr he
          exact ⟨[],_,List.nil_prefix,List.nil_prefix,rfl,hl,hr⟩
        case right.left =>
          obtain ⟨hl,hr⟩ := forkCrossTime P R hs hr hp he.symm
          exact ⟨[],_,List.nil_prefix,List.nil_prefix,rfl,hr,hl⟩
        all_goals contradiction
  · rintro (a|a)
    · exact P.terminals a
    · exact R.terminals a

end SKUpper

namespace SKUpper
open FourPapersCommon Set

private theorem piecePartition {v k j : ℕ} {T : MarkedSkeleton v k} {Q : SkeletonGrid T}
    {s : Finset (Fin k)} {u : Fin (v+1)} (p : Fin k → Prop) [DecidablePred p]
    (hp : ∃ a ∈ s, p a) (hn : ∃ b ∈ s, ¬ p b)
    (ih : ∀ t ⊂ s, t.Nonempty → Nonempty (NativePiece T Q j t u))
    (hsep : ∀ a, p a → ∀ b, ¬p b → ∀ d ≤ j, Q.time j < Q.time d →
      labelOwner T a (Q.time d) ≠ labelOwner T b (Q.time d)) :
    Nonempty (NativePiece T Q j s u) := by
  classical
  obtain ⟨a,ha,hpa⟩ := hp
  obtain ⟨b,hb,hpb⟩ := hn
  let L := s.filter p
  let R := s.filter (fun b => ¬ p b)
  have hL : L ⊂ s := Finset.filter_ssubset.mpr ⟨b,hb,hpb⟩
  have hR : R ⊂ s := Finset.filter_ssubset.mpr ⟨a,ha,not_not_intro hpa⟩
  obtain ⟨P⟩ := ih L hL ⟨a,Finset.mem_filter.mpr ⟨ha,hpa⟩⟩
  obtain ⟨W⟩ := ih R hR ⟨b,Finset.mem_filter.mpr ⟨hb,hpb⟩⟩
  have hdis : Disjoint L R := Finset.disjoint_left.mpr fun l hl hr =>
    (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hl).2
  have eq : L ∪ R = s := by ext l; simp [L,R]; tauto
  rw [← eq]
  exact ⟨forkPiece P W hdis fun a ha b hb => hsep a (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).2⟩

private theorem pieceExists {v k : ℕ} (T : MarkedSkeleton v k) (Q : SkeletonGrid T)
    (j : ℕ) (hj : j ≤ Q.depth) (s : Finset (Fin k)) (u : Fin (v+1)) (hn : s.Nonempty)
    (hu : ∀ l ∈ s, labelOwner T l (Q.time j) = u) : Nonempty (NativePiece T Q j s u) := by
  classical
  induction j generalizing s u with
  | zero =>
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      obtain ⟨a,ha⟩ := hn
      by_cases all : ∀ l ∈ s, l = a
      · have eq : s = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha,all⟩
        have e := hu a ha
        rw [Q.first,owner_one] at e
        rw [eq,← e]
        exact ⟨singlePiece T Q a⟩
      · push Not at all
        apply piecePartition (fun l => l = a) ⟨a,ha,rfl⟩ all
        · exact fun t ht hn => ih t ht hn (fun l hl => hu l (ht.le hl))
        · intro x _ y _ d hd h
          obtain rfl := Nat.eq_zero_of_le_zero hd
          exact (lt_irrefl _ h).elim
  | succ j ihj =>
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      obtain ⟨a,ha⟩ := hn
      let b := labelOwner T a (Q.time j)
      by_cases all : ∀ l ∈ s, labelOwner T l (Q.time j) = b
      · obtain ⟨P⟩ := ihj (by omega) s b ⟨a,ha⟩ all
        have h := owner_segment T a (Q.strict j (by omega)) (Q.noGap j)
        rw [hu a ha] at h
        exact ⟨advancePiece P u ⟨a,ha⟩ hu h⟩
      · push Not at all
        apply piecePartition (fun l => labelOwner T l (Q.time j) = b) ⟨a,ha,rfl⟩ all
        · exact fun t ht hn => ih t ht hn (fun l hl => hu l (ht.le hl))
        · intro l hl r hr d hd h he
          have hd' : d ≤ j := by
            have hne : d ≠ j+1 := by rintro rfl; exact (lt_irrefl _ h)
            omega
          have he' : labelOwner T l (Q.time j) = labelOwner T r (Q.time j) := by
            rw [owner_down T l (Q.anti hd'),owner_down T r (Q.anti hd'),he]
          exact hr (he'.symm.trans hl)

private theorem originalTree_of_markedSkeleton {v k : ℕ} (T : MarkedSkeleton v k) :
    ∃ G : OriginalTree k, Nonempty (FieldContraction T G) := by
  classical
  let Q := skeletonGrid T
  obtain ⟨a,_⟩ := hasTerminalAbove T 0
  obtain ⟨P⟩ := pieceExists T Q Q.depth le_rfl Finset.univ 0 ⟨a,Finset.mem_univ _⟩
    (fun l _ => by rw [Q.last,owner_zero])
  let e := Equiv.ofBijective P.label ⟨P.injective, fun l => (P.labels l).mp (Finset.mem_univ _)⟩
  let G : OriginalTree k := ⟨Q.depth,P.tree,Q.time,⟨Q.anti,Q.first,Q.last⟩,e.symm⟩
  refine ⟨G,⟨⟨P.point,?_,?_,?_,P.edges,?_,?_⟩⟩⟩
  · rw [P.root,Q.last]
  · intro p j hp
    obtain ⟨l,_,hl⟩ := P.owners _ _ hp
    exact ⟨hl ▸ labelOwner_legal T l (Q.time j),congrArg Prod.snd hl⟩
  · intro i
    obtain ⟨l,hl⟩ := hasTerminalAbove T i
    obtain ⟨j,hj,he⟩ := Q.covers i
    obtain ⟨p,hp,hpt⟩ := P.hits l (Finset.mem_univ _) j hj
    refine ⟨p,j,hp,?_⟩
    rw [he] at hpt
    exact hpt.trans (congrArg (fun b => (b,T.level i)) ((owner_at_ancestor T i _ _ hl le_rfl).trans
      (owner_at_vertex T i)))
  · intro p r d d' hp hr he
    obtain ⟨c,m,⟨a,ha⟩,⟨b,hb⟩,hc,hm,hm'⟩ := P.zeroOnly p r d d' hp hr he
    exact ⟨c,a,b,m,ha.symm,hb.symm,hc,hm,hm'⟩
  · intro i
    have ht := P.terminals (e.symm i)
    change _ = (T.terminal (e (e.symm i)),1) at ht
    rwa [e.apply_symm_apply] at ht

end SKUpper

namespace SKUpper
open FourPapersCommon Set

private structure SkeletonMap {v k w l : ℕ} (T : MarkedSkeleton v k) (U : MarkedSkeleton w l) where
  vertex : Fin (v+1) ↪ Fin (w+1)
  spin : Fin k ↪ Fin l
  point : TreeAddress v → TreeAddress w
  injective : Function.Injective point
  times : ∀ p, (point p).2 = p.2
  vertices : ∀ i, point (i,T.level i) = (vertex i,U.level (vertex i))
  legal : ∀ p, legalAddress T p → legalAddress U (point p)
  meets : ∀ p r, addressMeet U (point p) (point r) = addressMeet T p r
  terminals : ∀ a, vertex (T.terminal a) = U.terminal (spin a)

private def SkeletonMap.refl {v k : ℕ} (T : MarkedSkeleton v k) : SkeletonMap T T :=
  ⟨.refl _,.refl _,id,Function.injective_id,fun _ => rfl,fun _ => rfl,fun _ h => h,
    fun _ _ => rfl,fun _ => rfl⟩

private def SkeletonMap.trans {v k w l z m : ℕ} {T : MarkedSkeleton v k} {U : MarkedSkeleton w l}
    {V : MarkedSkeleton z m} (E : SkeletonMap T U) (F : SkeletonMap U V) : SkeletonMap T V :=
  ⟨E.vertex.trans F.vertex,E.spin.trans F.spin,F.point ∘ E.point,F.injective.comp E.injective,
    fun p => (F.times _).trans (E.times p),fun i => (congrArg F.point (E.vertices i)).trans (F.vertices _),
    fun p h => F.legal _ (E.legal p h),fun p r => (F.meets ..).trans (E.meets p r),
    fun a => (congrArg F.vertex (E.terminals a)).trans (F.terminals _)⟩

private theorem SkeletonMap.level {v k w l : ℕ} {T : MarkedSkeleton v k} {U : MarkedSkeleton w l}
    (E : SkeletonMap T U) (i : Fin (v+1)) : U.level (E.vertex i) = T.level i :=
  (congrArg Prod.snd (E.vertices i)).symm.trans (E.times _)

private def plainMap {v k w l : ℕ} {T : MarkedSkeleton v k} {U : MarkedSkeleton w l}
    (e : Fin (v+1) ↪ Fin (w+1)) (h : Fin k ↪ Fin l)
    (hp : ∀ i, U.parent (e i) = e (T.parent i)) (hq : ∀ i, U.level (e i) = T.level i)
    (ht : ∀ a, e (T.terminal a) = U.terminal (h a)) : SkeletonMap T U := by
  have asc (i) (n : ℕ) : ascend U (e i) n = e (ascend T i n) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [ascend,ih,hp]
  have anc (i b) : onAncestry U (e i) (e b) ↔ onAncestry T i b := by
    simp only [ancestry_iter,asc,e.injective.eq_iff]
  have common (a b : Fin (v+1)) :
      {r : ℝ | ∃ i, onAncestry U i (e a) ∧ onAncestry U i (e b) ∧ r = (U.level i : ℝ)} =
      {r : ℝ | ∃ i, onAncestry T i a ∧ onAncestry T i b ∧ r = (T.level i : ℝ)} := by
    ext r
    constructor
    · rintro ⟨z,ha,hb,hr⟩
      obtain ⟨n,hn⟩ := (ancestry_iter ..).mp ha
      rw [asc] at hn
      subst z
      exact ⟨_,(anc ..).mp ha,(anc ..).mp hb,(hq _) ▸ hr⟩
    · rintro ⟨z,ha,hb,hr⟩
      exact ⟨e z,(anc ..).mpr ha,(anc ..).mpr hb,(hq z).symm ▸ hr⟩
  refine ⟨e,h,fun p => (e p.1,p.2),?_,fun _ => rfl,fun i => congrArg (e i,·) (hq i).symm,?_,?_,ht⟩
  · rintro ⟨a,x⟩ ⟨b,y⟩ he
    exact Prod.ext (e.injective (congrArg Prod.fst he)) (congrArg (fun z : TreeAddress w => z.2) he)
  · rintro ⟨b,y⟩ hb
    simpa only [legalAddress,hq,hp] using hb
  · rintro ⟨a,x⟩ ⟨b,y⟩
    simp only [addressMeet,e.injective.eq_iff,common]
    rw [anc a b,anc b a]

private structure Cut {v k : ℕ} (T : MarkedSkeleton v k) (a : TreeAddress v) where
  size : ℕ
  tree : MarkedSkeleton size k
  map : SkeletonMap T tree
  spin : ∀ j, map.spin j = j
  site : Fin (size+1)
  located : map.point a = (site,tree.level site)
  covers : ∀ i, (∃ j, map.vertex j = i) ∨ i = site

private def cutAddress {v k : ℕ} (T : MarkedSkeleton v k) (a : TreeAddress v)
    (ha : legalAddress T a) : Cut T a := by
  classical
  by_cases h : a.2 = T.level a.1
  · exact ⟨v,T,.refl T,fun _ => rfl,a.1,Prod.ext rfl h,fun i => Or.inl ⟨i,rfl⟩⟩
  · obtain ⟨lo,hi⟩ := ha.resolve_left h
    let h := subdivideSkeletonAtAddress T a.1 a.2 lo hi
    let U := h.choose
    let he := h.choose_spec
    let e := he.choose
    let hz := he.choose_spec
    let z := hz.choose
    let hpt := hz.choose_spec
    let p := hpt.choose
    obtain ⟨hl,hat,cover,hinj,ht,legal,meet,vert,term⟩ := hpt.choose_spec
    let E : SkeletonMap T U := ⟨e,.refl _,p,hinj,ht,vert,legal,meet,fun i => (term i).symm⟩
    exact ⟨_,U,E,fun _ => rfl,z,hat.trans (congrArg (z,·) hl.symm),fun i =>
      (cover i).elim (fun h => Or.inr h) (fun ⟨j,h⟩ => Or.inl ⟨j,h.symm⟩)⟩

end SKUpper

namespace SKUpper
open FourPapersCommon Set

private structure TerminalArm {v k : ℕ} (T : MarkedSkeleton v k) (u : Fin (v+1)) where
  size : ℕ
  tree : MarkedSkeleton size (k+1)
  map : SkeletonMap T tree
  spin : ∀ a, map.spin a = a.castSucc
  root : map.vertex 0 = 0
  parent : ∀ i, tree.parent (map.vertex i) = map.vertex (T.parent i)
  owner : ∀ a, (map.point a).1 = map.vertex a.1
  tip : Fin (size+1)
  terminal : tree.terminal (Fin.last k) = tip
  tipEdge : if T.level u = 1 then tip = map.vertex u else
    tip ≠ 0 ∧ tree.parent tip = map.vertex u ∧ ∀ i, map.vertex i ≠ tip
  covers : ∀ i, (∃ j, map.vertex j = i) ∨ i = tip

private def addTerminal {v k : ℕ} (T : MarkedSkeleton v k) (u : Fin (v+1)) : TerminalArm T u := by
  classical
  let s : Fin k ↪ Fin (k+1) := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  by_cases h : T.level u = 1
  · let U : MarkedSkeleton v (k+1) :=
      { T with terminal := Fin.lastCases u T.terminal
               ends := Fin.lastCases (by simpa using h) (fun a => by simpa using T.ends a)
               occupied := fun i hi => by
                 obtain ⟨a,ha⟩ := T.occupied i hi
                 exact ⟨a.castSucc,by simpa using ha⟩ }
    let E := plainMap (T := T) (U := U) (.refl _) s (fun _ => rfl) (fun _ => rfl)
      (fun a => by change T.terminal a = Fin.lastCases u T.terminal a.castSucc; simp)
    exact ⟨_,U,E,fun _ => rfl,rfl,fun _ => rfl,fun _ => rfl,u,by simp [U],
      by rw [ite_eq_left h]; rfl,fun i => Or.inl ⟨i,rfl⟩⟩
  · let z := Fin.last (v+1)
    let e : Fin (v+1) ↪ Fin (v+2) := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
    let L : Fin (v+2) → Level := Fin.lastCases 1 T.level
    let P : Fin (v+2) → Fin (v+2) := Fin.lastCases (e u) (e ∘ T.parent)
    let ends : Fin (k+1) → Fin (v+2) := Fin.lastCases z (e ∘ T.terminal)
    have le (b) : L (e b) = T.level b := Fin.lastCases_castSucc b
    have pe (b) : P (e b) = e (T.parent b) := Fin.lastCases_castSucc b
    have se (a : Fin k) : ends (s a) = e (T.terminal a) := Fin.lastCases_castSucc a
    have lz : L z = 1 := Fin.lastCases_last ..
    have pz : P z = e u := Fin.lastCases_last ..
    have sz : ends (Fin.last k) = z := Fin.lastCases_last ..
    have ez : e 0 = 0 := rfl
    have fresh (i) : e i ≠ z := Fin.castSucc_ne_last i
    let U : MarkedSkeleton (v+1) (k+1) :=
      { level := L, parent := P, terminal := ends
        rootLevel := (le 0).trans T.rootLevel
        rootParent := (pe 0).trans (congrArg e T.rootParent)
        parentEarlier := by
          intro i
          refine Fin.lastCases ?_ (fun b => ?_) i
          · intro _
            rw [pz,le,lz]
            exact ⟨Fin.castSucc_lt_last _,lt_of_le_of_ne (T.level u).property.2 h⟩
          · intro hb
            have hb' : b ≠ 0 := fun he => hb ((congrArg e he).trans ez)
            have hp := T.parentEarlier b hb'
            rw [show b.castSucc = e b from rfl,pe,le,le]
            exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hp.1,hp.2⟩
        ends := by
          intro a
          refine Fin.lastCases ?_ (fun b => ?_) a
          · rw [sz,lz]
          · rw [show b.castSucc = s b from rfl,se,le,T.ends]
        continues := by
          intro i
          refine Fin.lastCases ?_ (fun b => ?_) i
          · rw [lz]; exact fun hh => (lt_irrefl _ hh).elim
          · intro hb
            obtain ⟨c,hc,hp⟩ := T.continues b ((le b).symm.trans_lt hb)
            exact ⟨e c,fun hh => hc (e.injective (hh.trans ez.symm)),(pe c).trans (congrArg e hp)⟩
        occupied := by
          intro i
          refine Fin.lastCases ?_ (fun b => ?_) i
          · exact fun _ => ⟨Fin.last k,sz⟩
          · intro hb
            obtain ⟨a,ha⟩ := T.occupied b ((le b).symm.trans hb)
            exact ⟨s a,(se a).trans (congrArg e ha)⟩ }
    let E := plainMap (T := T) (U := U) e s pe le (fun a => (se a).symm)
    refine ⟨_,U,E,fun _ => rfl,ez,pe,fun _ => rfl,z,sz,?_,?_⟩
    · rw [ite_eq_right h]
      exact ⟨(fresh 0).symm,pz,fresh⟩
    · intro i
      exact Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j,rfl⟩) i

end SKUpper

namespace SKUpper
open Set

private theorem extendKeys {a b : ℕ} (e : Fin a ↪ Fin b) (f : Fin a → ℕ)
    (hf : Function.Injective f) : ∃ g : Fin b → ℕ, Function.Injective g ∧ ∀ i, g (e i) = f i := by
  classical
  let top := Finset.univ.sup f
  have htop (i) : f i ≤ top := Finset.le_sup (Finset.mem_univ i)
  let g := fun j => if h : ∃ i, e i = j then f h.choose else top+1+j.val
  have he (i) : g (e i) = f i := by
    have h : ∃ z, e z = e i := ⟨i,rfl⟩
    simp only [g,dite_eq_left h,e.injective h.choose_spec]
  refine ⟨g,?_,he⟩
  intro i j hij
  by_cases hi : ∃ z, e z = i <;> by_cases hj : ∃ z, e z = j
  · obtain ⟨x,rfl⟩ := hi
    obtain ⟨y,rfl⟩ := hj
    rw [he,he] at hij
    exact congrArg e (hf hij)
  · obtain ⟨x,rfl⟩ := hi
    rw [he] at hij
    simp only [g,dite_eq_right hj] at hij
    have := htop x
    omega
  · obtain ⟨y,rfl⟩ := hj
    rw [he] at hij
    simp only [g,dite_eq_right hi] at hij
    have := htop y
    omega
  · apply Fin.ext
    simpa only [g,dite_eq_right hi,dite_eq_right hj,Nat.add_left_cancel_iff] using hij

private def rankMark {v : ℕ} (n : ℕ) : Option (ℝ × Fin (v+1)) → List (HistoryMark v)
  | none => []
  | some (r,i) => [⟨n,some r,i⟩]

private theorem rankMark_none {v : ℕ} (n : ℕ) : rankMark (v := v) n none = [] := rfl
private theorem rankMark_some {v : ℕ} (n : ℕ) (r : ℝ) (i : Fin (v+1)) :
    rankMark n (some (r,i)) = [⟨n,some r,i⟩] := rfl

private def choiceRank {v w : ℕ} (i : Fin (w+1)) : AddressChoice v → Option (ℝ × Fin (w+1))
  | .inl _ => none
  | .inr (_,r) => some (r,i)

private theorem rankMark_choice {v w : ℕ} (n : ℕ) (i : Fin (w+1)) (b : AddressChoice v) :
    rankMark n (choiceRank i b) = newChoiceMark n i b := by cases b <;> rfl

private structure AppendPlan {v k : ℕ} (T : MarkedSkeleton v k) where
  size : ℕ
  arity : ℕ
  tree : MarkedSkeleton size arity
  map : SkeletonMap T tree
  first : Fin arity
  second : Fin arity
  distinct : first ≠ second
  exhaustive : ∀ i, (∃ j, map.spin j = i) ∨ i = first ∨ i = second

private def updatedMarks {k v : ℕ} (H : HistoryTree k) (e : Fin (H.vertices+1) → Fin (v+1))
    (m n : Option (ℝ × Fin (v+1))) : List (HistoryMark v) :=
  H.marks.map (fun x => ⟨x.name,x.rank,e x.vertex⟩) ++
    (rankMark H.nextMark m ++ rankMark (H.nextMark+1) n)

private theorem updatedMarks_valid {k v : ℕ} (H : HistoryTree k) (e : Fin (H.vertices+1) → Fin (v+1))
    (m n : Option (ℝ × Fin (v+1))) :
    let marks := updatedMarks H e m n
    marks.Nodup ∧ (∀ x ∈ marks, x.name < H.nextMark+2) ∧
      ∀ x ∈ marks, ∀ y ∈ marks, x.name = y.name → x = y := by
  let old (x : HistoryMark H.vertices) : HistoryMark v := ⟨x.name,x.rank,e x.vertex⟩
  let extra := rankMark H.nextMark m ++ rankMark (H.nextMark+1) n
  let marks := H.marks.map old ++ extra
  have he : (extra.map HistoryMark.name).Nodup := by
    cases m <;> cases n <;> simp [extra,rankMark]
  have hex (x : HistoryMark v) (hx : x ∈ extra) : H.nextMark ≤ x.name ∧ x.name < H.nextMark+2 := by
    cases m <;> cases n <;> simp [extra,rankMark] at hx <;> rcases hx with rfl|rfl <;> simp
  have ho : ((H.marks.map old).map HistoryMark.name).Nodup := by
    rw [List.map_map]
    exact H.marksNodup.map_on H.marksNamed
  have hd : (marks.map HistoryMark.name).Nodup := by
    rw [show marks = H.marks.map old ++ extra from rfl,List.map_append]
    apply ho.append he
    intro i hi hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hx
    exact (H.marksBelow a ha).not_ge (he ▸ (hex x hx).1)
  refine ⟨hd.of_map _,?_,fun _ hx _ hy he => List.inj_on_of_nodup_map hd hx hy he⟩
  intro x hx
  change x ∈ marks at hx
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (H.marksBelow a ha).trans (by omega)
  · exact (hex x hx).2

private def materialize {k : ℕ} (H : HistoryTree k) (P : AppendPlan H.skeleton)
    (m n : Option (ℝ × Fin (P.size+1))) : AddressedAppend H := by
  classical
  let h := originalTree_of_markedSkeleton P.tree
  let key := extendKeys P.map.vertex H.vertexKey H.vertexKeyInjective
  have ok := updatedMarks_valid H P.map.vertex m n
  let J : HistoryTree P.arity :=
    { original := h.choose, vertices := P.size, skeleton := P.tree, contraction := h.choose_spec.some
      vertexKey := key.choose, vertexKeyInjective := key.choose_spec.1
      nextMark := H.nextMark+2, marks := updatedMarks H P.map.vertex m n
      marksNodup := ok.1, marksBelow := ok.2.1, marksNamed := ok.2.2 }
  let keep : KeepsHistory H J :=
    ⟨P.map.spin,P.map.spin.injective,P.map.vertex,key.choose_spec.2,P.map.point,
      fun _ _ _ _ he => P.map.injective he,P.map.vertices,fun a _ => P.map.times a,P.map.legal,
      fun a b _ _ => P.map.meets a b,P.map.terminals⟩
  exact ⟨P.arity,J,keep,P.first,P.second,P.distinct,P.exhaustive⟩

private theorem materialize_marks {k : ℕ} (H : HistoryTree k) (P : AppendPlan H.skeleton)
    (m n : Option (ℝ × Fin (P.size+1))) : AppendMarks (materialize H P m n)
      (rankMark H.nextMark m ++ rankMark (H.nextMark+1) n) := ⟨rfl,rfl⟩

end SKUpper

namespace SKUpper
open Set

private def MapExit {v k w l : ℕ} {T : MarkedSkeleton v k} {U : MarkedSkeleton w l}
    (E : SkeletonMap T U) (i : Fin (w+1)) (b : Fin l) : Prop :=
  (∀ j, E.spin j ≠ b) ∧
  if U.level i = 1 then U.terminal b = i else
    U.terminal b ≠ 0 ∧ U.parent (U.terminal b) = i ∧ ∀ a, (E.point a).1 ≠ U.terminal b

private theorem MapExit.precomp {v k w l z m : ℕ} {T : MarkedSkeleton v k} {U : MarkedSkeleton w l}
    {V : MarkedSkeleton z m} {F : SkeletonMap U V} {i : Fin (z+1)} {b : Fin m}
    (h : MapExit F i b) (E : SkeletonMap T U) : MapExit (E.trans F) i b := by
  refine ⟨fun j => h.1 (E.spin j),?_⟩
  have he := h.2
  split <;> rename_i htop <;> simp only [htop, ↓reduceIte] at he
  · exact he
  · exact ⟨he.1,he.2.1,fun p => he.2.2 (E.point p)⟩

private theorem TerminalArm.exits {v k : ℕ} {T : MarkedSkeleton v k} {u : Fin (v+1)}
    (A : TerminalArm T u) : MapExit A.map (A.map.vertex u) (Fin.last k) := by
  refine ⟨fun j => (A.spin j) ▸ Fin.castSucc_ne_last j,?_⟩
  rw [A.terminal,A.map.level]
  have h := A.tipEdge
  split <;> rename_i htop <;> simp only [htop, ↓reduceIte] at h
  · exact h
  · exact ⟨h.1,h.2.1,fun p he => h.2.2 p.1 ((A.owner p).symm.trans he)⟩

private theorem TerminalArm.carryExit {v k w l : ℕ} {T : MarkedSkeleton v k} {U : MarkedSkeleton w l}
    {E : SkeletonMap T U} {i u : Fin (w+1)} {b : Fin l} (A : TerminalArm U u) (h : MapExit E i b) :
    MapExit (E.trans A.map) (A.map.vertex i) (A.map.spin b) := by
  refine ⟨fun j he => h.1 j (A.map.spin.injective he),?_⟩
  rw [A.map.level,← A.map.terminals]
  have he := h.2
  split <;> rename_i htop <;> simp only [htop, ↓reduceIte] at he
  · exact congrArg A.map.vertex he
  · refine ⟨fun hz => he.1 (A.map.vertex.injective (hz.trans A.root.symm)),
      (A.parent _).trans (congrArg A.map.vertex he.2.1),?_⟩
    intro p hp
    exact he.2.2 p (A.map.vertex.injective ((A.owner _).symm.trans hp))

private theorem materialize_exit {k : ℕ} (H : HistoryTree k) (P : AppendPlan H.skeleton)
    (m n : Option (ℝ × Fin (P.size+1))) (i : Fin (P.size+1)) (b : Fin P.arity)
    (h : MapExit P.map i b) : FreshExit (materialize H P m n) i b := by
  refine ⟨h.1,?_⟩
  change if P.tree.level i = 1 then P.tree.terminal b = i else
    P.tree.terminal b ≠ 0 ∧ P.tree.parent (P.tree.terminal b) = i ∧ _
  have he := h.2
  split <;> rename_i htop <;> simp only [htop, ↓reduceIte] at he
  · exact he
  · exact ⟨he.1,he.2.1,fun p _ hp => he.2.2 p (congrArg Prod.fst hp)⟩

private theorem legalChoice_address {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (b : AddressChoice v)
    (h : legalChoice D T b) : legalAddress T (choiceAddress D T b) := by
  cases b with
  | inl i => exact Or.inl rfl
  | inr p => exact h.2

private theorem oldFreshGeometry {k : ℕ} (D : Trial) (H : HistoryTree k) (i : Fin k)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    ∃ B : AddressedAppend H, ∃ v, Located B (choiceAddress D H.skeleton b) v ∧
      B.first = B.keep.spin i ∧ FreshExit B v B.second ∧
      OnlyAppendVertices B [choiceAddress D H.skeleton b] [B.after.skeleton.terminal B.second] ∧
      AppendMarks B (newChoiceMark H.nextMark v b) := by
  let C := cutAddress H.skeleton _ (legalChoice_address D _ b hb)
  let A := addTerminal C.tree C.site
  let E := C.map.trans A.map
  have hs (j : Fin k) : E.spin j = j.castSucc := by
    change A.map.spin (C.map.spin j) = _
    rw [C.spin,A.spin]
  let P : AppendPlan H.skeleton :=
    ⟨_,_,A.tree,E,E.spin i,Fin.last k,(hs i) ▸ Fin.castSucc_ne_last i,fun j =>
      Fin.lastCases (Or.inr (Or.inr rfl)) (fun a => Or.inl ⟨a,hs a⟩) j⟩
  let v := A.map.vertex C.site
  let m := choiceRank v b
  let B := materialize H P m none
  have hat : Located B (choiceAddress D H.skeleton b) v :=
    (congrArg A.map.point C.located).trans (A.map.vertices _)
  refine ⟨B,v,hat,rfl,materialize_exit H P m none v P.second (A.exits.precomp C.map),?_,?_⟩
  · intro z
    rcases A.covers z with ⟨y,rfl⟩|rfl
    · rcases C.covers y with ⟨x,rfl⟩|rfl
      · exact Or.inl ⟨x,rfl⟩
      · exact Or.inr (Or.inl ⟨_,List.mem_singleton_self _,hat⟩)
    · exact Or.inr (Or.inr (List.mem_singleton.mpr A.terminal.symm))
  · have h := materialize_marks H P (choiceRank v b) none
    rw [rankMark_choice,rankMark_none,List.append_nil] at h
    exact h

end SKUpper

namespace SKUpper
open Set

private structure TwoArms {v k : ℕ} (T : MarkedSkeleton v k) (u w : Fin (v+1)) where
  plan : AppendPlan T
  exit₁ : MapExit plan.map (plan.map.vertex u) plan.first
  exit₂ : MapExit plan.map (plan.map.vertex w) plan.second
  separate : plan.tree.terminal plan.first = plan.tree.terminal plan.second →
    plan.map.vertex u = plan.map.vertex w ∧ plan.tree.level (plan.map.vertex u) = 1
  covers : ∀ i, (∃ j, plan.map.vertex j = i) ∨
    i = plan.tree.terminal plan.first ∨ i = plan.tree.terminal plan.second

private def twoArms {v k : ℕ} (T : MarkedSkeleton v k) (u w : Fin (v+1)) : TwoArms T u w := by
  let A := addTerminal T u
  let B := addTerminal A.tree (A.map.vertex w)
  let E := A.map.trans B.map
  let f := B.map.spin (Fin.last k)
  let s := Fin.last (k+1)
  have hf (i) : B.map.spin i ≠ s := (B.spin i) ▸ Fin.castSucc_ne_last i
  have htf : B.tree.terminal f = B.map.vertex A.tip := (B.map.terminals _).symm.trans (congrArg B.map.vertex A.terminal)
  let P : AppendPlan T :=
    ⟨_,_,B.tree,E,f,s,hf _,by
      intro i
      refine Fin.lastCases (Or.inr (Or.inr rfl)) (fun j => ?_) i
      refine Fin.lastCases (Or.inr (Or.inl (B.spin _).symm)) (fun a => Or.inl ⟨a,?_⟩) j
      change B.map.spin (A.map.spin a) = _
      rw [A.spin,B.spin]⟩
  refine ⟨P,B.carryExit A.exits,B.exits.precomp A.map,?_,?_⟩
  · intro he
    change B.tree.terminal f = B.tree.terminal s at he
    rw [htf,B.terminal] at he
    have hB := B.tipEdge
    have hA := A.tipEdge
    by_cases hw : A.tree.level (A.map.vertex w) = 1
    · rw [ite_eq_left hw] at hB
      have h' := B.map.vertex.injective (he.trans hB)
      by_cases hu : T.level u = 1
      · rw [ite_eq_left hu] at hA
        have eq := A.map.vertex.injective (hA.symm.trans h')
        exact ⟨congrArg E.vertex eq,(E.level u).trans hu⟩
      · rw [ite_eq_right hu] at hA
        exact (hA.2.2 w h'.symm).elim
    · rw [ite_eq_right hw] at hB
      exact (hB.2.2 A.tip he).elim
  · intro i
    rcases B.covers i with ⟨j,rfl⟩|rfl
    · rcases A.covers j with ⟨a,rfl⟩|rfl
      · exact Or.inl ⟨a,rfl⟩
      · exact Or.inr (Or.inl htf.symm)
    · exact Or.inr (Or.inr B.terminal.symm)

private theorem pairAttachments {k : ℕ} (D : Trial) (H : HistoryTree k) (b c : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c) (mark₂ : Bool) :
    let addr := choiceAddress D H.skeleton
    ∃ B : AddressedAppend H, ∃ v w, Located B (addr b) v ∧ Located B (addr c) w ∧
      FreshExit B v B.first ∧ FreshExit B w B.second ∧ DistinctExitFields B v w ∧
      OnlyAppendVertices B [addr b,addr c] [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second] ∧
      AppendMarks B (newChoiceMark H.nextMark v b ++ if mark₂ then newChoiceMark (H.nextMark+1) w c else []) := by
  let C := cutAddress H.skeleton _ (legalChoice_address D _ b hb)
  let R := cutAddress C.tree _ (C.map.legal _ (legalChoice_address D _ c hc))
  let E := C.map.trans R.map
  let p := R.map.vertex C.site
  let W := twoArms R.tree p R.site
  let F := E.trans W.plan.map
  have hspin (j) : E.spin j = j := (R.spin _).trans (C.spin j)
  let P : AppendPlan H.skeleton :=
    ⟨_,_,W.plan.tree,F,W.plan.first,W.plan.second,W.plan.distinct,fun i => by
      rcases W.plan.exhaustive i with ⟨a,ha⟩|h
      · exact Or.inl ⟨a,(congrArg W.plan.map.spin (hspin a)).trans ha⟩
      · exact Or.inr h⟩
  let v := W.plan.map.vertex p
  let w := W.plan.map.vertex R.site
  let m := choiceRank v b
  let n := if mark₂ then choiceRank w c else none
  let B := materialize H P m n
  have hat : Located B (choiceAddress D _ b) v := (congrArg W.plan.map.point
    ((congrArg R.map.point C.located).trans (R.map.vertices C.site))).trans (W.plan.map.vertices _)
  have hct : Located B (choiceAddress D _ c) w := (congrArg W.plan.map.point R.located).trans (W.plan.map.vertices _)
  refine ⟨B,v,w,hat,hct,materialize_exit H P m n _ _ (W.exit₁.precomp E),
    materialize_exit H P m n _ _ (W.exit₂.precomp E),W.separate,?_,?_⟩
  · intro i
    rcases W.covers i with ⟨j,rfl⟩|h|h
    · rcases R.covers j with ⟨y,rfl⟩|rfl
      · rcases C.covers y with ⟨x,rfl⟩|rfl
        · exact Or.inl ⟨x,rfl⟩
        · exact Or.inr (Or.inl ⟨_,by simp,hat⟩)
      · exact Or.inr (Or.inl ⟨_,by simp,hct⟩)
    · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inl h)))
    · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h))))
  · have h := materialize_marks H P m n
    have h₁ : rankMark H.nextMark m = newChoiceMark H.nextMark v b := rankMark_choice ..
    have h₂ : rankMark (H.nextMark+1) n = (if mark₂ then newChoiceMark (H.nextMark+1) w c else []) := by
      dsimp only [n]
      split
      · exact rankMark_choice ..
      · rfl
    rw [h₁,h₂] at h
    exact h

private theorem separateGeometry {k : ℕ} (D : Trial) (H : HistoryTree k) (b c : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c) :
    let addr := choiceAddress D H.skeleton
    ∃ B : AddressedAppend H, ∃ v w, Located B (addr b) v ∧ Located B (addr c) w ∧
      FreshExit B v B.first ∧ FreshExit B w B.second ∧ DistinctExitFields B v w ∧
      OnlyAppendVertices B [addr b,addr c] [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second] ∧
      AppendMarks B (newChoiceMark H.nextMark v b ++ newChoiceMark (H.nextMark+1) w c) :=
  pairAttachments D H b c hb hc true

private theorem sameGeometry {k : ℕ} (D : Trial) (H : HistoryTree k) (b : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) :
    let addr := choiceAddress D H.skeleton
    ∃ B : AddressedAppend H, ∃ v, Located B (addr b) v ∧ FreshExit B v B.first ∧ FreshExit B v B.second ∧
      DistinctExitFields B v v ∧
      OnlyAppendVertices B [addr b] [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second] ∧
      AppendMarks B (newChoiceMark H.nextMark v b) := by
  obtain ⟨B,v,w,hv,hw,hf,hs,hd,ho,hm⟩ := pairAttachments D H b b hb hb false
  have eq : v = w := congrArg Prod.fst (hv.symm.trans hw)
  subst w
  refine ⟨B,v,hv,hf,hs,hd,?_,by simpa using hm⟩
  intro i
  simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using ho i

end SKUpper

namespace SKUpper
open Set

private structure Stem {v k : ℕ} (T : MarkedSkeleton v k) (u : Fin (v+1)) (r : Level) where
  size : ℕ
  tree : MarkedSkeleton size (k+1)
  map : SkeletonMap T tree
  spin : ∀ i, map.spin i = i.castSucc
  node : Fin (size+1)
  level : tree.level node = r
  nonzero : node ≠ 0
  parent : tree.parent node = map.vertex u
  outside : ∀ p, (map.point p).1 ≠ node
  exit : MapExit map node (Fin.last k)
  covers : ∀ j, (∃ i, map.vertex i = j) ∨ j = node ∨ j = tree.terminal (Fin.last k)

private def branchStem {v k : ℕ} (T : MarkedSkeleton v k) (u : Fin (v+1)) (r : Level)
    (h : T.level u < r) : Stem T u r := by
  let A := addTerminal T u
  have hlow : T.level u ≠ 1 := (h.trans_le r.property.2).ne
  have ha := A.tipEdge
  rw [ite_eq_right hlow] at ha
  have hz := (congrArg A.tree.level A.terminal.symm).trans (A.tree.ends _)
  by_cases hi : r = 1
  · refine ⟨_,A.tree,A.map,A.spin,A.tip,hz.trans hi.symm,ha.1,ha.2.1,?_,?_,?_⟩
    · exact fun p he => ha.2.2 _ ((A.owner p).symm.trans he)
    · exact ⟨A.exits.1,by rw [ite_eq_left hz]; exact A.terminal⟩
    · exact fun j => (A.covers j).imp_right Or.inl
  · have ht : r < A.tree.level A.tip := hz.symm ▸ lt_of_le_of_ne r.property.2 hi
    have hp : A.tree.level (A.tree.parent A.tip) < r := by rw [ha.2.1,A.map.level]; exact h
    let S := buildEdgeSplit A.tree A.tip r hp ht
    have hvert (j) : S.point (j,A.tree.level j) = (S.emb j,S.tree.level (S.emb j)) := by
      have h : ¬ (j = A.tip ∧ A.tree.level j ≤ r) := by rintro ⟨rfl,hh⟩; exact ht.not_ge hh
      simp [EdgeSplit.point,h,S.oldLevel]
    let M : SkeletonMap A.tree S.tree := ⟨S.emb,.refl _,S.point,S.point_inj,fun _ => rfl,hvert,
      S.point_legal ht,S.meets ha.1 ht,fun j => (S.terminals j).symm⟩
    let E := A.map.trans M
    have hpt (p) : (E.point p).1 = S.emb (A.map.vertex p.1) := by
      have hn : (A.map.point p).1 ≠ A.tip := fun he => ha.2.2 _ ((A.owner p).symm.trans he)
      change (if (A.map.point p).1 = A.tip ∧ _ then S.mid else S.emb (A.map.point p).1) = _
      rw [ite_eq_right (fun he => hn he.1),A.owner]
    have htip : S.tree.terminal (Fin.last k) = S.emb A.tip := (S.terminals _).trans (congrArg S.emb A.terminal)
    have hroot : S.mid ≠ 0 := S.root ▸ (S.fresh 0).symm
    refine ⟨_,S.tree,E,A.spin,S.mid,S.midLevel,hroot,
      S.midParent.trans (congrArg S.emb ha.2.1),fun p => (hpt p) ▸ S.fresh _,?_,?_⟩
    · refine ⟨A.exits.1,?_⟩
      rw [S.midLevel,ite_eq_right hi,htip]
      exact ⟨fun he => ha.1 (S.emb.injective (he.trans S.root.symm)),S.topParent,
        fun p he => ha.2.2 _ (S.emb.injective ((hpt p).symm.trans he))⟩
    · intro i
      rcases S.covers i with he|⟨j,rfl⟩
      · exact Or.inr (Or.inl he)
      · rcases A.covers j with ⟨z,rfl⟩|rfl
        · exact Or.inl ⟨z,rfl⟩
        · exact Or.inr (Or.inr htip.symm)

private theorem branchGeometry {k : ℕ} (D : Trial) (H : HistoryTree k) (b : AddressChoice H.vertices)
    (r : ℝ) (hb : legalChoice D H.skeleton b) (hr : (choiceAddress D H.skeleton b).2 < freeQuantile D r) :
    let a := choiceAddress D H.skeleton b
    ∃ B : AddressedAppend H, ∃ v z, Located B a v ∧ OutsideOld B z ∧ B.after.skeleton.level z = freeQuantile D r ∧
      z ≠ 0 ∧ B.after.skeleton.parent z = v ∧
      FreshExit B z B.first ∧ FreshExit B z B.second ∧ DistinctExitFields B z z ∧
      OnlyAppendVertices B [a] [z,B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second] ∧
      AppendMarks B (newChoiceMark H.nextMark v b ++ [⟨H.nextMark+1,some r,z⟩]) := by
  let C := cutAddress H.skeleton _ (legalChoice_address D _ b hb)
  let S := branchStem C.tree C.site (freeQuantile D r)
    (((congrArg Prod.snd C.located).symm.trans (C.map.times _)).trans_lt hr)
  let A := addTerminal S.tree S.node
  let M := S.map.trans A.map
  let E := C.map.trans M
  let v := M.vertex C.site
  let z := A.map.vertex S.node
  let f := A.map.spin (Fin.last k)
  let s := Fin.last (k+1)
  let P : AppendPlan H.skeleton :=
    ⟨_,_,A.tree,E,f,s,(by change A.map.spin (Fin.last k) ≠ Fin.last (k+1); rw [A.spin]; exact Fin.castSucc_ne_last _),by
      intro i
      refine Fin.lastCases (Or.inr (Or.inr rfl)) (fun j => ?_) i
      refine Fin.lastCases (Or.inr (Or.inl (A.spin _).symm)) (fun x => Or.inl ⟨x,?_⟩) j
      change A.map.spin (S.map.spin (C.map.spin x)) = _
      rw [C.spin,S.spin,A.spin]⟩
  let m := choiceRank v b
  let n := some (r,z)
  let B := materialize H P m n
  have hat : Located B (choiceAddress D _ b) v := (congrArg M.point C.located).trans (M.vertices _)
  have hf : A.tree.terminal f = A.map.vertex (S.tree.terminal (Fin.last k)) := (A.map.terminals _).symm
  refine ⟨B,v,z,hat,?_,(A.map.level _).trans S.level,fun he =>
    S.nonzero (A.map.vertex.injective (he.trans A.root.symm)),
    (A.parent _).trans (congrArg A.map.vertex S.parent),
    materialize_exit H P m n z f ((A.carryExit S.exit).precomp C.map),
    materialize_exit H P m n z s ((A.exits.precomp S.map).precomp C.map),?_,?_,?_⟩
  · intro p _ he
    have he' : (A.map.point (S.map.point (C.map.point p))).1 = z := congrArg Prod.fst he
    exact S.outside _ (A.map.vertex.injective ((A.owner _).symm.trans he'))
  · intro he
    refine ⟨rfl,?_⟩
    change A.tree.level z = 1
    rw [A.map.level]
    by_contra h
    have ht := A.tipEdge
    rw [ite_eq_right h] at ht
    exact ht.2.2 _ (hf.symm.trans (he.trans A.terminal))
  · intro i
    rcases A.covers i with ⟨j,rfl⟩|rfl
    · rcases S.covers j with ⟨y,rfl⟩|rfl|eq
      · rcases C.covers y with ⟨x,rfl⟩|rfl
        · exact Or.inl ⟨x,rfl⟩
        · exact Or.inr (Or.inl ⟨_,by simp,hat⟩)
      · exact Or.inr (Or.inr (List.mem_cons_self ..))
      · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr
          (Or.inl ((congrArg A.map.vertex eq).trans hf.symm))))))
    · exact Or.inr (Or.inr (by change A.tip ∈ [z,A.tree.terminal f,A.tree.terminal s]; simp [s,A.terminal]))
  · have h := materialize_marks H P (choiceRank v b) (some (r,z))
    rw [rankMark_choice,rankMark_some] at h
    exact h

end SKUpper

namespace SKUpper
open Set MeasureTheory
open scoped BigOperators

private def stretch {ι : Type} [Fintype ι] (f g : ι → ℝ) : ℝ :=
  1 + ∑ p : ι × ι, |(g p.2 - g p.1) / (f p.2 - f p.1)|

private theorem stretch_pos {ι : Type} [Fintype ι] (f g : ι → ℝ) : 0 < stretch f g := by
  unfold stretch
  positivity

private theorem stretch_covers {ι : Type} [Fintype ι] (f g : ι → ℝ) (i j : ι)
    (hi : f i < f j) : g j - g i ≤ stretch f g * (f j - f i) := by
  apply (div_le_iff₀ (sub_pos.mpr hi)).mp
  apply (le_abs_self _).trans
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (ι × ι)))
    (f := fun p => |(g p.2 - g p.1) / (f p.2 - f p.1)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,j))
  exact h.trans (le_add_of_nonneg_left zero_le_one)

private theorem interpolateLevels {α ι : Type} [MeasurableSpace α] [Fintype ι] [Nonempty ι]
    (f : ι → Level) (g : α → ι → Level) (hg : ∀ i, Measurable (g · i))
    (hord : ∀ a i j, f i ≤ f j ↔ g a i ≤ g a j) (z o : ι)
    (fz : f z = 0) (fo : f o = 1) (gz : ∀ a, g a z = 0) (go : ∀ a, g a o = 1) :
    ∃ e : α → Level ≃o Level, (∀ a i, e a (f i) = g a i) ∧ ∀ x, Measurable (fun a => e a x) := by
  classical
  let F (i) := (f i : ℝ)
  let G (a i) := (g a i : ℝ)
  let L (a) := (stretch (G a) F)⁻¹
  let H (a) := stretch F (G a)
  have hL (a) : 0 < L a := inv_pos.mpr (stretch_pos ..)
  have hH (a) : 0 < H a := stretch_pos ..
  have mg (i) : Measurable (G · i) := measurable_subtype_coe.comp (hg i)
  have mL : Measurable L := (measurable_const.add (Finset.measurable_fun_sum _ fun p _ =>
    (measurable_const.div ((mg p.2).sub (mg p.1))).abs)).inv
  have mH : Measurable H := measurable_const.add (Finset.measurable_fun_sum _ fun p _ =>
    (((mg p.2).sub (mg p.1)).div_const _).abs)
  let t (a i) (x : ℝ) := min (G a i + L a * (x-F i)) (G a i + H a * (x-F i))
  let u (a) (x : ℝ) := Finset.univ.sup' Finset.univ_nonempty (fun i => t a i x)
  have hu (a j) : u a (F j) = G a j := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      rcases lt_trichotomy (f i) (f j) with h|h|h
      · have h' : G a i < G a j := lt_of_not_ge (fun he => h.not_ge ((hord a j i).mpr he))
        have hx := stretch_covers (G a) F i j h'
        have hr : L a * (F j - F i) ≤ G a j - G a i := by
          rw [show L a * (F j-F i) = (F j-F i) / stretch (G a) F by simp [L,div_eq_inv_mul]]
          apply (div_le_iff₀ (stretch_pos ..)).mpr
          simpa only [mul_comm] using hx
        exact (min_le_left ..).trans (by linarith)
      · have he : G a i = G a j := le_antisymm ((hord a i j).mp h.le) ((hord a j i).mp h.ge)
        have hf : F i = F j := congrArg Subtype.val h
        simp [t,he,hf]
      · have hx := stretch_covers F (G a) j i h
        apply (min_le_right ..).trans
        dsimp only [H]
        linarith
    · apply Finset.le_sup'_of_le (fun i => t a i (F j)) (Finset.mem_univ j)
      simp [t]
  have mono (a) : StrictMono (u a) := by
    intro x y h
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => t a i x)
    change Finset.univ.sup' _ _ < _
    rw [he]
    apply lt_of_lt_of_le _ (Finset.le_sup' (fun i => t a i y) (Finset.mem_univ i))
    apply lt_min
    · apply (min_le_left ..).trans_lt
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (hL a)) _
    · apply (min_le_right ..).trans_lt
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (hH a)) _
  have cont (a) : Continuous (u a) := Continuous.finset_sup'_apply _ fun i _ =>
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).min
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  have uz (a) : u a 0 = 0 := by simpa [F,G,fz,gz] using hu a z
  have uo (a) : u a 1 = 1 := by simpa [F,G,fo,go] using hu a o
  let v (a) (x : Level) : Level := ⟨u a x,(uz a) ▸ (mono a).monotone x.property.1,
    (uo a) ▸ (mono a).monotone x.property.2⟩
  have hm (a) : StrictMono (v a) := fun _ _ h => mono a h
  have hs (a) : Function.Surjective (v a) := by
    intro y
    have hh := intermediate_value_Icc (a := (0:ℝ)) (b := 1) zero_le_one (cont a).continuousOn
    rw [uz,uo] at hh
    obtain ⟨x,hx,he⟩ := hh y.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  refine ⟨fun a => StrictMono.orderIsoOfSurjective (v a) (hm a) (hs a),
    fun a i => Subtype.ext (hu a i),?_⟩
  intro x
  apply Measurable.subtype_mk
  change Measurable (fun a => Finset.univ.sup' _ (fun i => t a i x))
  let w (i : ι) (a : α) := t a i x
  have hw : Measurable (Finset.univ.sup' Finset.univ_nonempty w) := Finset.measurable_sup' _ fun i _ =>
    ((mg i).add (mL.mul_const ((x : ℝ)-F i))).min ((mg i).add (mH.mul_const ((x : ℝ)-F i)))
  simpa only [Finset.sup'_apply] using (show Measurable (fun a => (Finset.univ.sup' Finset.univ_nonempty w) a) from hw)

end SKUpper

namespace SKUpper
open FourPapersCommon Set

private def timePoint {v : ℕ} (e : Level ≃o Level) (p : TreeAddress v) : TreeAddress v := (p.1,e p.2)

private theorem timePoint_inj {v : ℕ} (e : Level ≃o Level) : Function.Injective (timePoint (v := v) e) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change (i,e x) = (j,e y) at h
  obtain ⟨rfl,hy⟩ := Prod.mk.inj h
  exact congrArg (i,·) (e.injective hy)

private theorem timeZero (e : Level ≃o Level) : e 0 = 0 := e.map_bot
private theorem timeOne (e : Level ≃o Level) : e 1 = 1 := e.map_top

private def shiftTree {v k : ℕ} (T : MarkedSkeleton v k) (e : Level ≃o Level) : MarkedSkeleton v k :=
  { level := e ∘ T.level, parent := T.parent, terminal := T.terminal
    rootLevel := (congrArg e T.rootLevel).trans (timeZero e), rootParent := T.rootParent
    parentEarlier := fun i hi => ⟨(T.parentEarlier i hi).1,e.strictMono (T.parentEarlier i hi).2⟩
    ends := fun a => (congrArg e (T.ends a)).trans (timeOne e)
    continues := fun i h => T.continues i (e.lt_iff_lt.mp (h.trans_eq (timeOne e).symm))
    occupied := fun i h => T.occupied i (e.injective (h.trans (timeOne e).symm)) }

private structure SameTopology {v k : ℕ} (e : Level ≃o Level) (T U : MarkedSkeleton v k) : Prop where
  level : ∀ i, U.level i = e (T.level i)
  parent : ∀ i, U.parent i = T.parent i

private theorem SameTopology.asc {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (i : Fin (v+1)) (n : ℕ) : ascend U i n = ascend T i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ascend,ascend,ih,h.parent]

private theorem SameTopology.anc {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (a b : Fin (v+1)) : onAncestry U a b ↔ onAncestry T a b := by
  simp only [onAncestry,h.asc]

private theorem SameTopology.legal {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (p : TreeAddress v) : legalAddress U (timePoint e p) ↔ legalAddress T p := by
  simp only [legalAddress,timePoint,h.level,h.parent,e.injective.eq_iff,Set.mem_Ioo,e.lt_iff_lt]

private theorem SameTopology.segment {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (p q : TreeAddress v) :
    samePositiveSegment U (timePoint e p) (timePoint e q) ↔ samePositiveSegment T p q := by
  simp only [samePositiveSegment,timePoint,h.level,h.parent,e.injective.eq_iff,e.lt_iff_lt]

private theorem commonMaximum {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    ∃ c, onAncestry T c a ∧ onAncestry T c b ∧
      ∀ i, onAncestry T i a → onAncestry T i b → T.level i ≤ T.level c := by
  classical
  let S := Finset.univ.filter (fun i => onAncestry T i a ∧ onAncestry T i b)
  have hs : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,root_onAncestry ..,root_onAncestry ..⟩⟩
  obtain ⟨c,hc,he⟩ := Finset.exists_mem_eq_sup' hs T.level
  obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hc
  exact ⟨c,ha,hb,fun i hi hj => he ▸ Finset.le_sup' T.level (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi,hj⟩)⟩

private theorem supremumAt {v k : ℕ} (T : MarkedSkeleton v k) {a b c : Fin (v+1)} (ha : onAncestry T c a)
    (hb : onAncestry T c b) (hm : ∀ i, onAncestry T i a → onAncestry T i b → T.level i ≤ T.level c) :
    projIcc 0 1 (by norm_num) (sSup {r : ℝ | ∃ i, onAncestry T i a ∧ onAncestry T i b ∧ r = (T.level i : ℝ)}) =
      T.level c := by
  let S := {r : ℝ | ∃ i, onAncestry T i a ∧ onAncestry T i b ∧ r = (T.level i : ℝ)}
  have hmem : (T.level c : ℝ) ∈ S := ⟨c,ha,hb,rfl⟩
  have hbd : ∀ r ∈ S, r ≤ (T.level c : ℝ) := by rintro _ ⟨i,hi,hj,rfl⟩; exact hm i hi hj
  change projIcc 0 1 _ (sSup S) = _
  rw [le_antisymm (csSup_le ⟨_,hmem⟩ hbd) (le_csSup ⟨_,hbd⟩ hmem),projIcc_of_mem _ (T.level c).property]

private theorem SameTopology.meet {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (p q : TreeAddress v) :
    addressMeet U (timePoint e p) (timePoint e q) = e (addressMeet T p q) := by
  rcases p with ⟨p,x⟩
  rcases q with ⟨q,y⟩
  change addressMeet U (p,e x) (q,e y) = e (addressMeet T (p,x) (q,y))
  unfold addressMeet
  dsimp only
  by_cases he : p = q
  · simp only [ite_eq_left he]
    rcases le_total x y with hp|hq
    · rw [min_eq_left hp,min_eq_left (e.monotone hp)]
    · rw [min_eq_right hq,min_eq_right (e.monotone hq)]
  rw [ite_eq_right he,ite_eq_right he]
  by_cases ha : onAncestry T p q
  · rw [ite_eq_left ((h.anc ..).mpr ha),ite_eq_left ha]
  rw [ite_eq_right (fun hu => ha ((h.anc ..).mp hu)),ite_eq_right ha]
  by_cases hb : onAncestry T q p
  · rw [ite_eq_left ((h.anc ..).mpr hb),ite_eq_left hb]
  rw [ite_eq_right (fun hu => hb ((h.anc ..).mp hu)),ite_eq_right hb]
  obtain ⟨c,hc,hd,hm⟩ := commonMaximum T p q
  rw [supremumAt T hc hd hm]
  exact (supremumAt U ((h.anc ..).mpr hc) ((h.anc ..).mpr hd) (fun i hi hj => by
    rw [h.level,h.level]; exact e.monotone (hm i ((h.anc ..).mp hi) ((h.anc ..).mp hj)))).trans (h.level c)

private def shiftOriginal {k : ℕ} (G : OriginalTree k) (e : Level ≃o Level) : OriginalTree k :=
  { G with level := e ∘ G.level
           schedule := ⟨e.monotone.comp_antitone G.schedule.1,(congrArg e G.schedule.2.1).trans (timeOne e),
             (congrArg e G.schedule.2.2).trans (timeZero e)⟩ }

private def shiftHistory {k : ℕ} (J : HistoryTree k) (e : Level ≃o Level) : HistoryTree k := by
  let U := shiftTree J.skeleton e
  let C := J.contraction
  have topo : SameTopology e J.skeleton U := ⟨fun _ => rfl,fun _ => rfl⟩
  let D : FieldContraction U (shiftOriginal J.original e) :=
    { point := timePoint e ∘ C.point
      root := by simp [Function.comp_apply,C.root,timePoint,timeZero]
      location := fun p d hp =>
        ⟨(topo.legal _).mpr (C.location p d hp).1,congrArg e (C.location p d hp).2⟩
      onto := by
        intro i
        obtain ⟨p,d,hp,he⟩ := C.onto i
        exact ⟨p,d,hp,congrArg (timePoint e) he⟩
      edge := by
        intro p s d d' hp hq
        have h := C.edge p s d d' hp hq
        change if e (J.original.level d) = e (J.original.level d') then _ else _
        by_cases he : J.original.level d = J.original.level d'
        · rw [ite_eq_left (congrArg e he)]
          rw [ite_eq_left he] at h
          exact congrArg (timePoint e) h
        · rw [ite_eq_right (fun h => he (e.injective h))]
          rw [ite_eq_right he] at h
          exact (topo.segment ..).mpr h
      zeroOnly := by
        intro p r i j hp hr he
        obtain ⟨c,a,b,d,hp,hr,hd,hi,hj⟩ := C.zeroOnly p r i j hp hr (timePoint_inj e he)
        exact ⟨c,a,b,d,hp,hr,hd,congrArg e hi,congrArg e hj⟩
      terminals := fun i => (congrArg (timePoint e) (C.terminals i)).trans (congrArg (_,·) (timeOne e)) }
  exact { J with original := shiftOriginal J.original e, skeleton := U, contraction := D }

private def shiftAppend {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (e : Level ≃o Level) (fixed : ∀ i, e (H.skeleton.level i) = H.skeleton.level i) : AddressedAppend H := by
  let J := shiftHistory B.after e
  have old : SameTopology e H.skeleton H.skeleton := ⟨fun i => (fixed i).symm,fun _ => rfl⟩
  have inv : SameTopology e.symm H.skeleton H.skeleton :=
    ⟨fun i => e.injective (by rw [e.apply_symm_apply,fixed]),fun _ => rfl⟩
  have new : SameTopology e B.after.skeleton J.skeleton := ⟨fun _ => rfl,fun _ => rfl⟩
  let pt := timePoint e ∘ B.keep.point ∘ timePoint e.symm
  let E : KeepsHistory H J :=
    { spin := B.keep.spin, spin_injective := B.keep.spin_injective, vertex := B.keep.vertex,
      vertex_key := B.keep.vertex_key, point := pt
      point_injective := fun a b ha hb he => timePoint_inj e.symm (B.keep.point_injective _ _
        ((inv.legal a).mpr ha) ((inv.legal b).mpr hb) (timePoint_inj e he))
      keep_vertex := by
        intro i
        have he : timePoint e.symm (i,H.skeleton.level i) = (i,H.skeleton.level i) := Prod.ext rfl (inv.level i).symm
        change timePoint e (B.keep.point (timePoint e.symm _)) = _
        rw [he,B.keep.keep_vertex]; rfl
      same_time := fun a ha => (congrArg e (B.keep.same_time _ ((inv.legal a).mpr ha))).trans (e.apply_symm_apply _)
      legality := fun a ha => (new.legal _).mpr (B.keep.legality _ ((inv.legal a).mpr ha))
      ancestry := fun a b ha hb => (new.meet ..).trans ((congrArg e (B.keep.ancestry _ _
        ((inv.legal a).mpr ha) ((inv.legal b).mpr hb))).trans ((congrArg e (inv.meet a b)).trans (e.apply_symm_apply _)))
      terminals := B.keep.terminals }
  exact { B with after := J, keep := E }

end SKUpper

namespace SKUpper
open Set

private def remarkAppend {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (m n : Option (ℝ × Fin (B.after.vertices+1))) : AddressedAppend H := by
  have ok := updatedMarks_valid H B.keep.vertex m n
  let J := { B.after with nextMark := H.nextMark+2, marks := updatedMarks H B.keep.vertex m n
                          marksNodup := ok.1, marksBelow := ok.2.1, marksNamed := ok.2.2 }
  let keep : KeepsHistory H J := { B.keep with }
  exact { B with after := J, keep := keep }

private def moveAppend {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (e : Level ≃o Level)
    (fixed : ∀ i, e (H.skeleton.level i) = H.skeleton.level i)
    (m n : Option (ℝ × Fin (B.after.vertices+1))) :=
  remarkAppend (shiftAppend B e fixed) m n

private theorem timePoint_cancel {v : ℕ} (e : Level ≃o Level) (a : TreeAddress v) :
    timePoint e.symm (timePoint e a) = a := Prod.ext rfl (e.symm_apply_apply _)

section
variable {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (e : Level ≃o Level)
  (fixed : ∀ i, e (H.skeleton.level i) = H.skeleton.level i)
  (m n : Option (ℝ × Fin (B.after.vertices+1)))

private theorem moveLocated (a : TreeAddress H.vertices) (i : Fin (B.after.vertices+1)) (h : Located B a i) :
    Located (moveAppend B e fixed m n) (timePoint e a) i := by
  change timePoint e (B.keep.point (timePoint e.symm (timePoint e a))) = _
  rw [timePoint_cancel]
  exact congrArg (timePoint e) h

private theorem moveOutside (i : Fin (B.after.vertices+1)) (h : OutsideOld B i) :
    OutsideOld (moveAppend B e fixed m n) i := by
  have inv : SameTopology e.symm H.skeleton H.skeleton :=
    ⟨fun j => e.injective (by rw [e.apply_symm_apply,fixed]),fun _ => rfl⟩
  intro p hp he
  exact h _ ((inv.legal p).mpr hp) (timePoint_inj e he)

private theorem moveExit (i : Fin (B.after.vertices+1)) (b : Fin B.arity) (h : FreshExit B i b) :
    FreshExit (moveAppend B e fixed m n) i b := by
  refine ⟨h.1,?_⟩
  have he := h.2
  change if e (B.after.skeleton.level i) = 1 then _ else _
  by_cases hi : B.after.skeleton.level i = 1
  · rw [ite_eq_left ((congrArg e hi).trans (timeOne e))]
    rw [ite_eq_left hi] at he
    exact he
  · rw [ite_eq_right (fun hc => hi (e.injective (hc.trans (timeOne e).symm)))]
    rw [ite_eq_right hi] at he
    exact ⟨he.1,he.2.1,moveOutside B e fixed m n _ he.2.2⟩

private theorem moveDistinct (i j : Fin (B.after.vertices+1)) (h : DistinctExitFields B i j) :
    DistinctExitFields (moveAppend B e fixed m n) i j := fun he =>
  ⟨(h he).1,(congrArg e (h he).2).trans (timeOne e)⟩

private theorem moveOnly (ls : List (TreeAddress H.vertices)) (ts : List (Fin (B.after.vertices+1)))
    (h : OnlyAppendVertices B ls ts) : OnlyAppendVertices (moveAppend B e fixed m n) (ls.map (timePoint e)) ts := by
  intro i
  rcases h i with he|⟨p,hp,he⟩|he
  · exact Or.inl he
  · exact Or.inr (Or.inl ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,moveLocated B e fixed m n p i he⟩)
  · exact Or.inr (Or.inr he)

private theorem moveMarks :
    AppendMarks (moveAppend B e fixed m n) (rankMark H.nextMark m ++ rankMark (H.nextMark+1) n) := ⟨rfl,rfl⟩

end

private inductive SourceRow (k : ℕ) where
  | old (i : Fin k)
  | separate
  | same
  | branch

private def physicalLayout {k : ℕ} {H : HistoryTree k} (kind : SourceRow k) (B : AddressedAppend H)
    (a c : TreeAddress H.vertices) (t : Level) (v w : Fin (B.after.vertices+1)) : Prop :=
  Located B a v ∧ match kind with
  | .old i => B.first = B.keep.spin i ∧ FreshExit B v B.second ∧
      OnlyAppendVertices B [a] [B.after.skeleton.terminal B.second]
  | .separate => Located B c w ∧ FreshExit B v B.first ∧ FreshExit B w B.second ∧ DistinctExitFields B v w ∧
      OnlyAppendVertices B [a,c] [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second]
  | .same => FreshExit B v B.first ∧ FreshExit B v B.second ∧ DistinctExitFields B v v ∧
      OnlyAppendVertices B [a] [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second]
  | .branch => OutsideOld B w ∧ B.after.skeleton.level w = t ∧ w ≠ 0 ∧ B.after.skeleton.parent w = v ∧
      FreshExit B w B.first ∧ FreshExit B w B.second ∧ DistinctExitFields B w w ∧
      OnlyAppendVertices B [a] [w,B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second]

private theorem moveLayout {k : ℕ} {H : HistoryTree k} {B : AddressedAppend H} {kind : SourceRow k}
    {a c : TreeAddress H.vertices} {t : Level} {v w : Fin (B.after.vertices+1)}
    (h : physicalLayout kind B a c t v w) (e : Level ≃o Level)
    (fixed : ∀ i, e (H.skeleton.level i) = H.skeleton.level i) (m n) :
    physicalLayout kind (moveAppend B e fixed m n) (timePoint e a) (timePoint e c) (e t) v w := by
  refine ⟨moveLocated B e fixed m n a v h.1,?_⟩
  have hh := h.2
  cases kind with
  | old i =>
    obtain ⟨hf,hs,ho⟩ := hh
    exact ⟨hf,moveExit B e fixed m n _ _ hs,moveOnly B e fixed m n _ _ ho⟩
  | separate =>
    obtain ⟨hc,hf,hs,hd,ho⟩ := hh
    exact ⟨moveLocated B e fixed m n _ _ hc,moveExit B e fixed m n _ _ hf,moveExit B e fixed m n _ _ hs,
      moveDistinct B e fixed m n _ _ hd,moveOnly B e fixed m n _ _ ho⟩
  | same =>
    obtain ⟨hf,hs,hd,ho⟩ := hh
    exact ⟨moveExit B e fixed m n _ _ hf,moveExit B e fixed m n _ _ hs,moveDistinct B e fixed m n _ _ hd,
      moveOnly B e fixed m n _ _ ho⟩
  | branch =>
    obtain ⟨hx,hl,hz,hp,hf,hs,hd,ho⟩ := hh
    exact ⟨moveOutside B e fixed m n _ hx,congrArg e hl,hz,hp,moveExit B e fixed m n _ _ hf,
      moveExit B e fixed m n _ _ hs,moveDistinct B e fixed m n _ _ hd,moveOnly B e fixed m n _ _ ho⟩

end SKUpper

namespace SKUpper
open Set MeasureTheory

private def rowValid {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (kind : SourceRow k)
    (b c : AddressChoice v) (r : ℝ) : Prop :=
  legalChoice D T b ∧ match kind with
  | .old _ | .same => True
  | .separate => legalChoice D T c
  | .branch => (choiceAddress D T b).2 < freeQuantile D r

private def rowSecond {v k w : ℕ} (kind : SourceRow k) (i : Fin (w+1)) (c : AddressChoice v) (r : ℝ) :
    Option (ℝ × Fin (w+1)) :=
  match kind with
  | .separate => choiceRank i c
  | .branch => some (r,i)
  | _ => none

private def rowRealized {k : ℕ} (D : Trial) (H : HistoryTree k) (kind : SourceRow k)
    (B : AddressedAppend H) (b c : AddressChoice H.vertices) (r : ℝ) : Prop :=
  ∃ v w, physicalLayout kind B (choiceAddress D H.skeleton b) (choiceAddress D H.skeleton c)
      (freeQuantile D r) v w ∧
    AppendMarks B (rankMark H.nextMark (choiceRank v b) ++ rankMark (H.nextMark+1) (rowSecond kind w c r))

private theorem baseLayout {k : ℕ} (D : Trial) (H : HistoryTree k) (kind : SourceRow k)
    (b c : AddressChoice H.vertices) (r : ℝ) :
    ∃ B : AddressedAppend H, ∃ v w, rowValid D H.skeleton kind b c r →
      physicalLayout kind B (choiceAddress D H.skeleton b) (choiceAddress D H.skeleton c) (freeQuantile D r) v w := by
  classical
  by_cases h : rowValid D H.skeleton kind b c r
  · cases kind with
    | old i =>
      obtain ⟨B,v,hv,hf,hs,ho,_⟩ := oldFreshGeometry D H i b h.1
      exact ⟨B,v,v,fun _ => ⟨hv,hf,hs,ho⟩⟩
    | separate =>
      obtain ⟨B,v,w,hv,hw,hf,hs,hd,ho,_⟩ := separateGeometry D H b c h.1 h.2
      exact ⟨B,v,w,fun _ => ⟨hv,hw,hf,hs,hd,ho⟩⟩
    | same =>
      obtain ⟨B,v,hv,hf,hs,hd,ho,_⟩ := sameGeometry D H b h.1
      exact ⟨B,v,v,fun _ => ⟨hv,hf,hs,hd,ho⟩⟩
    | branch =>
      obtain ⟨B,v,w,hv,hx,hl,hz,hp,hf,hs,hd,ho,_⟩ := branchGeometry D H b r h.1 h.2
      exact ⟨B,v,w,fun _ => ⟨hv,hx,hl,hz,hp,hf,hs,hd,ho⟩⟩
  · obtain ⟨B,_⟩ := oldFreshGeometry D H ⟨0,history_arity_pos H⟩ (.inl 0) trivial
    exact ⟨B,0,0,fun he => (h he).elim⟩

private theorem legalChoice_set {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    MeasurableSet {b | legalChoice D T b} := by
  apply measurableSet_sum_iff.mpr
  refine ⟨MeasurableSet.univ,?_⟩
  let q (p : Fin (v+1) × ℝ) := freeQuantile D p.2
  have hq : Measurable q := (QuantitativeFollowup.parisiFreeQuantile_measurable _ _).comp measurable_snd
  have ht : Measurable (fun p : Fin (v+1) × ℝ => T.level p.1) := (measurable_of_finite _).comp measurable_fst
  have hp : Measurable (fun p : Fin (v+1) × ℝ => T.level (T.parent p.1)) := (measurable_of_finite (fun i => T.level (T.parent i))).comp measurable_fst
  have lower := measurableSet_lt (measurable_subtype_coe.comp hp) (measurable_subtype_coe.comp hq)
  have upper := measurableSet_lt (measurable_subtype_coe.comp hq) (measurable_subtype_coe.comp ht)
  exact (measurable_snd measurableSet_Ioo).inter ((measurableSet_eq_fun hq ht).union (lower.inter upper))

private theorem measurableRowValid {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (kind : SourceRow k)
    {α : Type} [MeasurableSpace α] {b c : α → AddressChoice v} {r : α → ℝ}
    (hb : Measurable b) (hc : Measurable c) (hr : Measurable r) :
    MeasurableSet {x | rowValid D T kind (b x) (c x) (r x)} := by
  have h := hb (legalChoice_set D T)
  apply h.inter
  cases kind with
  | old | same => exact MeasurableSet.univ
  | separate => exact hc (legalChoice_set D T)
  | branch =>
    exact measurableSet_lt (measurable_snd.comp ((measurableChoiceAddress D T).comp hb))
      ((QuantitativeFollowup.parisiFreeQuantile_measurable _ _).comp hr)

private abbrev Landmark (v : ℕ) := Fin (v+1) ⊕ Fin 5

private def landmarks {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (b c : AddressChoice v) (r : ℝ) :
    Landmark v → Level := Sum.elim T.level ![0,1,(choiceAddress D T b).2,(choiceAddress D T c).2,freeQuantile D r]

private theorem measurableLandmarks {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    {α : Type} [MeasurableSpace α] {b c : α → AddressChoice v} {r : α → ℝ}
    (hb : Measurable b) (hc : Measurable c) (hr : Measurable r) (i : Landmark v) :
    Measurable (fun x => landmarks D T (b x) (c x) (r x) i) := by
  cases i with
  | inl i => exact measurable_const
  | inr i =>
    fin_cases i
    · exact measurable_const
    · exact measurable_const
    · exact measurable_snd.comp ((measurableChoiceAddress D T).comp hb)
    · exact measurable_snd.comp ((measurableChoiceAddress D T).comp hc)
    · exact (QuantitativeFollowup.parisiFreeQuantile_measurable _ _).comp hr

private def rawSlot {α : Type} [MeasurableSpace α] {k : ℕ} (D : Trial) (H : HistoryTree k)
    (B : α → AddressedAppend H) : Prop :=
  ∀ ζ color (P : SourceTest D k), let f := fun x => graftValue D ζ color (addressedGraft (B x)) P
    Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

private theorem realizeCell {α : Type} [MeasurableSpace α] {k : ℕ} (D : Trial) (hρ : 0 < D.ρ)
    (H : HistoryTree k) (kind : SourceRow k) (b c : α → AddressChoice H.vertices) (r : α → ℝ)
    (hb : Measurable b) (hc : Measurable c) (hr : Measurable r) (x₀ : α)
    (sites : ∀ x, (choiceAddress D H.skeleton (b x₀)).1 = (choiceAddress D H.skeleton (b x)).1 ∧
      (choiceAddress D H.skeleton (c x₀)).1 = (choiceAddress D H.skeleton (c x)).1)
    (valid : ∀ x, rowValid D H.skeleton kind (b x) (c x) (r x) → rowValid D H.skeleton kind (b x₀) (c x₀) (r x₀))
    (order : ∀ x i j, landmarks D H.skeleton (b x₀) (c x₀) (r x₀) i ≤ landmarks D H.skeleton (b x₀) (c x₀) (r x₀) j ↔
      landmarks D H.skeleton (b x) (c x) (r x) i ≤ landmarks D H.skeleton (b x) (c x) (r x) j) :
    ∃ B : α → AddressedAppend H, (∀ x, rowValid D H.skeleton kind (b x) (c x) (r x) →
      rowRealized D H kind (B x) (b x) (c x) (r x)) ∧ rawSlot D H B := by
  let f (x) := landmarks D H.skeleton (b x) (c x) (r x)
  obtain ⟨e,he,hme⟩ := interpolateLevels (f x₀) f (measurableLandmarks D H.skeleton hb hc hr) order
    (.inr 0) (.inr 1) rfl rfl (fun _ => rfl) (fun _ => rfl)
  have fix (x i) : e x (H.skeleton.level i) = H.skeleton.level i := he x (.inl i)
  obtain ⟨B,v,w,hB⟩ := baseLayout D H kind (b x₀) (c x₀) (r x₀)
  let m (x) := choiceRank v (b x)
  let n (x) := rowSecond kind w (c x) (r x)
  let out := fun x => moveAppend B (e x) (fix x) (m x) (n x)
  refine ⟨out,?_,?_⟩
  · intro x hx
    have hat : timePoint (e x) (choiceAddress D H.skeleton (b x₀)) = choiceAddress D H.skeleton (b x) :=
      Prod.ext (sites x).1 (he x (.inr 2))
    have hct : timePoint (e x) (choiceAddress D H.skeleton (c x₀)) = choiceAddress D H.skeleton (c x) :=
      Prod.ext (sites x).2 (he x (.inr 3))
    have hqt : e x (freeQuantile D (r x₀)) = freeQuantile D (r x) := he x (.inr 4)
    have layout := moveLayout (hB (valid x hx)) (e x) (fix x) (m x) (n x)
    rw [hat,hct,hqt] at layout
    exact ⟨v,w,layout,moveMarks B (e x) (fix x) (m x) (n x)⟩
  · intro ζ color P
    let A := addressedGraft B
    exact graftValue_retime_measurable_bounded D hρ ζ color A P (fun x j => e x (A.level j))
      (fun j => hme (A.level j)) (fun x => (out x).after.original.schedule)

end SKUpper

namespace SKUpper
open MeasureTheory Set
open scoped BigOperators

private abbrev RegionKey (v : ℕ) := Fin (v+1) × Fin (v+1) × Bool × (Landmark v → Landmark v → Bool)
private abbrev ChartFiber {α ι : Type} (key : α → ι) (c : ι) := {x : α // key x = c}

private theorem sameFlag (p q : Prop) [Decidable p] [Decidable q]
    (he : (if p then true else false) = (if q then true else false)) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

private theorem finiteFiberBound {α ι : Type} [MeasurableSpace α] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι] (key : α → ι) (hk : Measurable key) (f : α → ℝ)
    (hf : ∀ c, Measurable (fun x : ChartFiber key c => f x) ∧ ∃ C, ∀ x : ChartFiber key c, |f x| ≤ C) :
    Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C := by
  classical
  constructor
  · intro s hs
    have he : f ⁻¹' s = ⋃ c : ι, ((↑) : ChartFiber key c → α) '' {x : ChartFiber key c | f x ∈ s} := by
      ext x
      constructor
      · intro h
        exact mem_iUnion.mpr ⟨key x,⟨⟨x,rfl⟩,h,rfl⟩⟩
      · intro h
        obtain ⟨_,a,ha,rfl⟩ := mem_iUnion.mp h
        exact ha
    rw [he]
    exact MeasurableSet.iUnion fun c => MeasurableSet.subtype_image
      (measurableSet_eq_fun hk measurable_const) ((hf c).1 hs)
  · let C := fun c => (hf c).2.choose
    refine ⟨∑ i, |C i|, fun x => ?_⟩
    exact (((hf (key x)).2.choose_spec ⟨x,rfl⟩).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ _))

private theorem realizeRows {α : Type} [MeasurableSpace α] {k : ℕ} (D : Trial) (hρ : 0 < D.ρ)
    (H : HistoryTree k) (kind : SourceRow k) (b c : α → AddressChoice H.vertices) (r : α → ℝ)
    (hb : Measurable b) (hc : Measurable c) (hr : Measurable r) :
    ∃ B : α → AddressedAppend H, (∀ x, rowValid D H.skeleton kind (b x) (c x) (r x) →
      rowRealized D H kind (B x) (b x) (c x) (r x)) ∧ rawSlot D H B := by
  classical
  let addr := choiceAddress D H.skeleton
  let f (x) := landmarks D H.skeleton (b x) (c x) (r x)
  let valid (x) := rowValid D H.skeleton kind (b x) (c x) (r x)
  let key (x) : RegionKey H.vertices :=
    ((addr (b x)).1,(addr (c x)).1,if valid x then true else false,
      fun i j => if f x i ≤ f x j then true else false)
  have hf := measurableLandmarks D H.skeleton hb hc hr
  have hk : Measurable key := (measurable_fst.comp ((measurableChoiceAddress D _).comp hb)).prodMk
    ((measurable_fst.comp ((measurableChoiceAddress D _).comp hc)).prodMk
      ((measurable_const.ite (measurableRowValid D _ kind hb hc hr) measurable_const).prodMk
        (Measurable.of_eval fun i => Measurable.of_eval fun j =>
          measurable_const.ite (measurableSet_le (hf i) (hf j)) measurable_const)))
  let ix (x : α) : Set.range key := ⟨key x,x,rfl⟩
  have hix : Measurable ix := hk.subtype_mk
  have cell (z : Set.range key) :
      ∃ B : ChartFiber ix z → AddressedAppend H, (∀ x : ChartFiber ix z, valid x →
        rowRealized D H kind (B x) (b x) (c x) (r x)) ∧ rawSlot D H B := by
    obtain ⟨a,ha⟩ := z.property
    let x₀ : ChartFiber ix z := ⟨a,Subtype.ext ha⟩
    have eq (x : ChartFiber ix z) : key x₀.val = key x.val :=
      congrArg Subtype.val (x₀.property.trans x.property.symm)
    apply realizeCell D hρ H kind (fun x : ChartFiber ix z => b x) (fun x => c x) (fun x => r x)
      (hb.comp measurable_subtype_coe) (hc.comp measurable_subtype_coe) (hr.comp measurable_subtype_coe) x₀
    · intro x
      exact ⟨congrArg (fun t : RegionKey H.vertices => t.1) (eq x),congrArg (fun t : RegionKey H.vertices => t.2.1) (eq x)⟩
    · intro x h
      exact (sameFlag (valid x₀) (valid x) (congrArg (fun t => t.2.2.1) (eq x))).mpr h
    · intro x i j
      exact sameFlag _ _ (congrArg (fun t : RegionKey H.vertices => t.2.2.2 i j) (eq x))
  let out (x) := (cell (ix x)).choose ⟨x,rfl⟩
  have onFiber (z) (x : ChartFiber ix z) : out x = (cell z).choose x := by
    rcases x with ⟨x,rfl⟩
    rfl
  refine ⟨out,fun x => (cell (ix x)).choose_spec.1 ⟨x,rfl⟩,?_⟩
  intro ζ color P
  apply finiteFiberBound ix hix
  intro z
  simp_rw [onFiber z]
  exact (cell z).choose_spec.2 ζ color P

end SKUpper

namespace SKUpper
open MeasureTheory Set

private theorem realizeAllRows (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hD : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) :
    ∃ A : AddressedSource D H, CanonicalAppendGeometry A ∧
      ∀ ζ color P, RankedSourceIntegrable D H.skeleton (rankedSourceTests D A ζ color P) := by
  classical
  have hρ := sourceDomain_positive_time hD
  let old (i : Fin k) := realizeRows D hρ H (.old i) id (fun _ => .inl 0) (fun _ => 0)
    measurable_id measurable_const measurable_const
  let sep := realizeRows D hρ H .separate Prod.fst Prod.snd (fun _ => 0)
    measurable_fst measurable_snd measurable_const
  let same := realizeRows D hρ H .same id (fun _ => .inl 0) (fun _ => 0)
    measurable_id measurable_const measurable_const
  let branch := realizeRows D hρ H .branch Prod.fst (fun _ => .inl 0) Prod.snd
    measurable_fst measurable_const measurable_snd
  obtain ⟨I,hI,hItest⟩ := independent_attachment_realized hD
  let A : AddressedSource D H := {
    oldPair := oldPairAppend H
    oldFresh := fun i => (old i).choose
    separate := fun b c => sep.choose (b,c)
    same := same.choose
    branch := fun b r => branch.choose (b,r)
    independent := I }
  refine ⟨A,?_,?_⟩
  · refine ⟨oldPairAppend_geometry H,?_,?_,?_,?_,fun w _ => hI w⟩
    · intro i b hb
      obtain ⟨v,w,h,hm⟩ := (old i).choose_spec.1 b ⟨hb,trivial⟩
      refine ⟨v,h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
      change AppendMarks ((old i).choose b) (rankMark H.nextMark (choiceRank v b) ++
        rankMark (H.nextMark+1) none) at hm
      rw [rankMark_choice,rankMark_none,List.append_nil] at hm
      exact hm
    · intro b c hb hc
      obtain ⟨v,w,h,hm⟩ := sep.choose_spec.1 (b,c) ⟨hb,hc⟩
      obtain ⟨hh,hc',hf,hs,hd,ho⟩ := h
      refine ⟨v,w,hh,hc',hf,hs,hd,ho,?_⟩
      change AppendMarks (sep.choose (b,c)) (rankMark H.nextMark (choiceRank v b) ++
        rankMark (H.nextMark+1) (choiceRank w c)) at hm
      rw [rankMark_choice,rankMark_choice] at hm
      exact hm
    · intro b hb
      obtain ⟨v,w,h,hm⟩ := same.choose_spec.1 b ⟨hb,trivial⟩
      obtain ⟨hh,hf,hs,hd,ho⟩ := h
      refine ⟨v,hh,hf,hs,hd,ho,?_⟩
      change AppendMarks (same.choose b) (rankMark H.nextMark (choiceRank v b) ++
        rankMark (H.nextMark+1) none) at hm
      rw [rankMark_choice,rankMark_none,List.append_nil] at hm
      exact hm
    · intro b r hb _ hr
      obtain ⟨v,w,h,hm⟩ := branch.choose_spec.1 (b,r) ⟨hb,hr⟩
      obtain ⟨hh,hx,hl,hz,hp,hf,hs,hd,ho⟩ := h
      refine ⟨v,w,hh,hx,hl,hz,hp,hf,hs,hd,ho,?_⟩
      change AppendMarks (branch.choose (b,r)) (rankMark H.nextMark (choiceRank v b) ++
        rankMark (H.nextMark+1) (some (r,w))) at hm
      rw [rankMark_choice,rankMark_some] at hm
      exact hm
  · intro ζ color P
    let F := rankedSourceTests D A ζ color P
    let G := { F with independent := fun _ => 0 }
    have h := rankedSourceIntegrable_of_measurable_bounded D H.skeleton G
      (fun i => (old i).choose_spec.2 ζ color P) (sep.choose_spec.2 ζ color P)
      (same.choose_spec.2 ζ color P) (branch.choose_spec.2 ζ color P)
      ⟨measurable_const,0,fun _ => (abs_zero).le⟩
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,hItest k H ζ color P⟩

end SKUpper

public theorem SKUpper.compensatedSourceOldAndFreshAttachments_of_deps :
    SKUpper.CompensatedSourceOldAndFreshAttachmentsStatement := by
  refine ⟨SKUpper.prescribedHistoryExistence_of_contraction,?_⟩
  intro D K tag hD
  have h := fun k (H : SKUpper.HistoryTree k) => SKUpper.realizeAllRows D K tag hD H
  exact ⟨fun k H => (h k H).choose,fun k H _ => (h k H).choose_spec⟩
