module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Marked.RankedRealization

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

public theorem Marked.prescribedHistoryExistenceV2 : PrescribedHistoryExistenceStatement := by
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

namespace SKUpper.Marked

public theorem oldAndFreshAttachmentsV2_of_realization (realize : SourceRealizationStatement) :
    CompensatedSourceOldAndFreshAttachmentsStatement :=
  ⟨prescribedHistoryExistenceV2, fun _ K tag domain => chooseRealizedSource realize K tag domain⟩

public theorem oldAndFreshAttachmentsV2_of_chosenRanks (norm : RawNormalizationStatement)
    (rank : ChosenRankSectionsStatement) : CompensatedSourceOldAndFreshAttachmentsStatement :=
  oldAndFreshAttachmentsV2_of_realization (realization_of_chosenRanks norm rank)

end SKUpper.Marked
