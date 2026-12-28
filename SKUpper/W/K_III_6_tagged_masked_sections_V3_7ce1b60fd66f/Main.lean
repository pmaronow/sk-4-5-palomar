module
public import SKUpper.Definitions.Tree
public import SKUpper.Definitions.MarkedHistory
public import SKUpper.Statements.III.MatchLabelledAncestorLevels
public import SKUpper.Assemblies.III.TaggedDisconnectedV3
public import SKUpper.Marked.RankedSchedule
public import SKUpper.Marked.GenealogyRanks
public import SKUpper.Marked.GenealogyAttach
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.Assemblies.III.TaggedEarlierV3
import SKUpper.Assemblies.VI.ReservedCanonicalMarkGeometryV11
import SKUpper.Assemblies.VI.ReservedAppendCandidateCoverV9
import SKUpper.Marked.ComparisonJetMass
import SKUpper.Marked.ScheduledRecords

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical BigOperators ENNReal

namespace SKUpper.W.K_III_6_tagged_masked_sections_V3_7ce1b60fd66f
open TaggedDisconnectedV3
open Marked (RawSample)

private theorem sectionFive_pos {D : Trial} {K : Constants D.β} {t : TrialClass}
    (h : SectionFive D K t) (ht : t ≠ .ordinary) : 0 < D.ρ := by
  have hn : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
  cases t with
  | ordinary => exact (ht rfl).elim
  | hard =>
    apply lt_of_lt_of_le _ h.2.2.2.1.1
    unfold hardStart endpointWidth
    positivity
  | middle =>
    apply lt_of_lt_of_le _ h.2.2.2.1.1
    exact mul_pos K.positive.2.1 (Real.rpow_pos_of_pos hn _)

private theorem integrable_bounded {I : Type*} [MeasurableSpace I]
    (μ : Measure I) [IsFiniteMeasure μ] {f : I → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)

private theorem measurable_cdf (D : Trial) : Measurable (fun q : Level => cdf D q) :=
  (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe

private theorem measurable_quantile (D : Trial) : Measurable (freeQuantile D) :=
  QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s

private theorem relabel_pairMeet {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (i j : Fin k) :
    pairMeet H.original (i,j) = pairMeet J.original (R.spin i,R.spin j) := by
  have e := R.addressMeet_eq (H.skeleton.terminal i, 1) (H.skeleton.terminal j, 1)
  change addressMeet J.skeleton (R.vertex (H.skeleton.terminal i),1)
    (R.vertex (H.skeleton.terminal j),1) = _ at e
  rw [R.terminal, R.terminal] at e
  exact (TaggedEarlierV3.terminalMeets_of_contraction _ _ _ _ ⟨H.contraction⟩ i j).trans
    (e.symm.trans (TaggedEarlierV3.terminalMeets_of_contraction _ _ _ _
      ⟨J.contraction⟩ (R.spin i) (R.spin j)).symm)

private theorem oldMark_append {k : ℕ} {H : HistoryTree k} {A : AddressedAppend H}
    {extra : List (HistoryMark A.after.vertices)} (hm : AppendMarks A extra)
    (he : ∀ m ∈ extra, m.rank ≠ none) (i : Fin (A.after.vertices+1)) :
    TaggedEarlierV3.hasOriginalMark A.after i ↔
      ∃ j, A.keep.vertex j = i ∧ TaggedEarlierV3.hasOriginalMark H j := by
  let lift : HistoryMark H.vertices → HistoryMark A.after.vertices := fun m => ⟨m.name,m.rank,A.keep.vertex m.vertex⟩
  let p := fun m : HistoryMark A.after.vertices => decide (m.vertex = i)
  have hinj : Function.Injective A.keep.vertex :=
    fun _ _ h => H.vertexKeyInjective (by rw [← A.keep.vertex_key, h, A.keep.vertex_key])
  have hx (m) (h : extra.find? p = some m) : m.rank ≠ none :=
    he m (List.mem_of_find?_eq_some h)
  change (∃ m, A.after.marks.find? p = some m ∧ m.rank = none) ↔ _
  rw [hm.2, List.find?_append, List.find?_map]
  change (∃ m, ((H.marks.find? (p ∘ lift)).map lift).or (extra.find? p) = some m ∧
    m.rank = none) ↔ _
  by_cases hi : ∃ j, A.keep.vertex j = i
  · obtain ⟨j, hj⟩ := hi
    have hp : p ∘ lift = fun m => decide (m.vertex = j) := by
      funext m
      simp [p, lift, ← hj, hinj.eq_iff]
    rw [hp]
    have hR : (∃ j', A.keep.vertex j' = i ∧ TaggedEarlierV3.hasOriginalMark H j') ↔
        TaggedEarlierV3.hasOriginalMark H j :=
      ⟨fun ⟨j', e, h⟩ => hinj (e.trans hj.symm) ▸ h, fun h => ⟨j,hj,h⟩⟩
    rw [hR, TaggedEarlierV3.hasOriginalMark]
    cases hf : H.marks.find? (fun m => decide (m.vertex = j)) with
    | none =>
      simp only [Option.map_none, Option.none_or, reduceCtorEq, false_and, exists_false, iff_false]
      exact fun ⟨m, h, hr⟩ => hx m h hr
    | some m => simp [lift]
  · have hf : H.marks.find? (p ∘ lift) = none := by
      apply List.find?_eq_none.mpr
      intro m _
      exact fun h => hi ⟨m.vertex, of_decide_eq_true h⟩
    rw [hf]
    simp only [Option.map_none, Option.none_or]
    exact ⟨fun ⟨m,h,hr⟩ => (hx m h hr).elim, fun ⟨j,h,_⟩ => (hi ⟨j,h⟩).elim⟩

private theorem move_marks {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : legalWithinMove D H u) :
    ∃ ms, AppendMarks (u.apply A) ms ∧ ∀ m ∈ ms, m.rank ≠ none := by
  cases u with
  | oldPair i j hij =>
    exact TaggedEarlierV3.legalMoveAppendMarks hA (.oldPair i j hij) trivial
  | oldFresh i a => exact TaggedEarlierV3.legalMoveAppendMarks hA (.oldFresh i a) hu
  | separate a b => exact TaggedEarlierV3.legalMoveAppendMarks hA (.separate a b) hu
  | same a => exact TaggedEarlierV3.legalMoveAppendMarks hA (.same a) hu
  | branch a w =>
    change ∃ ms, AppendMarks (A.branch a w) ms ∧ ∀ m ∈ ms, m.rank ≠ none
    obtain ⟨v,z,_,_,_,_,_,_,_,_,_,hm⟩ := hA.2.2.2.2.1 a w hu.1 hu.2.1 hu.2.2
    refine ⟨newChoiceMark H.nextMark v a ++ [⟨H.nextMark+1,some w,z⟩], hm, ?_⟩
    intro m h
    rcases List.mem_append.mp h with h | h
    · exact TaggedEarlierV3.newMarks_haveRanks _ v a m h
    · have e := List.mem_singleton.mp h
      subst m
      exact Option.some_ne_none _

private theorem branch_no_tag {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    {a : AddressChoice H.vertices} {w : ℝ} (h : legalWithinMove D H (.branch a w))
    (r : Level) : ¬ atOriginalTag (A.branch a w).after
      ((A.branch a w).first,(A.branch a w).second) r := by
  let B := A.branch a w
  obtain ⟨v,z,_,off,hz,_,_,hf,_,_,_,hm⟩ := hA.2.2.2.2.1 a w h.1 h.2.1 h.2.2
  have hg := TaggedEarlierV3.commonPointGeometry B.after.contraction B.first B.second
  have ht := TaggedEarlierV3.strictFuturePairMeet hA h.1 h.2.1 h.2.2
  have hanc : onAncestry B.after.skeleton z (B.after.skeleton.terminal B.first) := by
    have hh := hf.2
    by_cases top : B.after.skeleton.level z = 1
    · rw [ite_eq_left top] at hh
      rw [hh]
      exact ⟨0, Nat.zero_le _, rfl⟩
    · rw [ite_eq_right top] at hh
      rw [← hh.2.1]
      exact ⟨1, by
        have hn := hh.1
        have hi := (B.after.skeleton.terminal B.first).isLt
        have hv : 0 < (B.after.skeleton.terminal B.first).val :=
          Nat.pos_of_ne_zero fun he => hn (Fin.ext he)
        omega, rfl⟩
  have eqv : B.after.testedVertex (B.first,B.second) = z :=
    reservedSameAncestorLevelV11 hg.2.1 hanc (hg.1.trans (ht.trans hz.symm))
  obtain ⟨ms, hms, he⟩ := move_marks hA (.branch a w) h
  change AppendMarks B ms at hms
  rw [TaggedEarlierV3.atOriginalTag_iff, eqv, oldMark_append hms he]
  exact fun ⟨_,j,hj,_⟩ => off _ (Or.inl rfl) (hj ▸ B.keep.keep_vertex j)

private theorem first_tag_kept {D : Trial} {k : ℕ} {A : ConnectedAppends D k}
    {u : A.FirstChoice} {v : A.SecondChoice u}
    (hv : legalWithinMove D (u.apply A.first).after v) (r : Level) :
    atOriginalTag (A.summand u v).history (A.summand u v).first r ↔
      atOriginalTag (u.apply A.first).after ((u.apply A.first).first,(u.apply A.first).second) r := by
  obtain ⟨ms, hm, he⟩ := move_marks (A.secondGeometry u) v hv
  exact TaggedEarlierV3.keepOriginalTag _ hm he _ _ _

private structure AppendLayout {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {m : ℕ} (sites : Fin m → TreeAddress H.vertices) (i j : Fin k ⊕ Fin m) where
  spin : Fin k ⊕ Fin m ≃ Fin A.arity
  keep : ∀ t, spin (.inl t) = A.keep.spin t
  first : spin i = A.first
  second : spin j = A.second
  vertex : Fin m → Fin (A.after.vertices+1)
  legal : ∀ n, legalAddress H.skeleton (sites n)
  located : ∀ n, Located A (sites n) (vertex n)
  exit : ∀ n, FreshExit A (vertex n) (spin (.inr n))
  cover : OnlyAppendVertices A (List.ofFn sites)
    (List.ofFn fun n => A.after.skeleton.terminal (spin (.inr n)))
  distinct : ∀ n p, OutsideOld A (A.after.skeleton.terminal (spin (.inr n))) →
    A.after.skeleton.terminal (spin (.inr n)) = A.after.skeleton.terminal (spin (.inr p)) → n = p

private def appendLabels {k m : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (fresh : Fin m → Fin A.arity) (inj : Function.Injective fresh)
    (off : ∀ t n, A.keep.spin t ≠ fresh n)
    (cover : ∀ a, a = A.first ∨ a = A.second → ∃ b, Sum.elim A.keep.spin fresh b = a) :
    Fin k ⊕ Fin m ≃ Fin A.arity :=
  Equiv.ofBijective (Sum.elim A.keep.spin fresh) ⟨by
    intro i j h
    cases i <;> cases j
    · exact congrArg Sum.inl (A.keep.spin_injective h)
    · exact (off _ _ h).elim
    · exact (off _ _ h.symm).elim
    · exact congrArg Sum.inr (inj h), by
    intro a
    rcases A.exhaustive a with ⟨i,rfl⟩ | h
    · exact ⟨.inl i,rfl⟩
    · exact cover a h⟩

private def layoutOldPair {D : Trial} {k : ℕ} {H : HistoryTree k} {A : AddressedSource D H}
    (hA : CanonicalAppendGeometry A) (i j : Fin k) (ne : i ≠ j) :
    AppendLayout (A.oldPair i j ne) (Fin.elim0 : Fin 0 → TreeAddress H.vertices) (.inl i) (.inl j) := by
  let B := A.oldPair i j ne
  obtain ⟨hi,hj,hc,_⟩ := hA.1 i j ne
  refine ⟨appendLabels B Fin.elim0 (fun n => n.elim0) (fun _ n => n.elim0) ?_, fun _ => rfl,
    hi.symm, hj.symm, Fin.elim0, (fun n => n.elim0), (fun n => n.elim0),
    (fun n => n.elim0), ?_, (fun n => n.elim0)⟩
  · intro a ha
    rcases ha with rfl | rfl
    · exact ⟨.inl i,hi.symm⟩
    · exact ⟨.inl j,hj.symm⟩
  · simpa using hc

private def layoutOldFresh {D : Trial} {k : ℕ} {H : HistoryTree k} {A : AddressedSource D H}
    (hA : CanonicalAppendGeometry A) (i : Fin k) (b : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) :
    AppendLayout (A.oldFresh i b) (fun _ : Fin 1 => choiceAddress D H.skeleton b)
      (.inl i) (.inr 0) := by
  let B := A.oldFresh i b
  let h := hA.2.1 i b hb
  let u := h.choose
  have hu := h.choose_spec
  refine ⟨appendLabels B (fun _ : Fin 1 => B.second) (fun _ _ _ => Subsingleton.elim _ _)
    (fun t _ => hu.2.2.1.1 t) ?_, fun _ => rfl, hu.2.1.symm, rfl, fun _ => u,
    fun _ => reservedLegalChoice_addressV9 D H.skeleton b hb, fun _ => hu.1,
    fun _ => hu.2.2.1, ?_, fun _ _ _ _ => Subsingleton.elim _ _⟩
  · intro a ha
    rcases ha with rfl | rfl
    · exact ⟨.inl i,hu.2.1.symm⟩
    · exact ⟨.inr 0,rfl⟩
  · change OnlyAppendVertices B (List.ofFn (fun _ : Fin 1 => choiceAddress D H.skeleton b))
      (List.ofFn (fun _ : Fin 1 => B.after.skeleton.terminal B.second))
    simpa [List.ofFn_succ] using hu.2.2.2.1

private def layoutTwoFresh {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (a b : TreeAddress H.vertices) (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (u v : Fin (B.after.vertices+1)) (hu : Located B a u) (hv : Located B b v)
    (hf : FreshExit B u B.first) (hg : FreshExit B v B.second) (hd : DistinctExitFields B u v)
    (hc : OnlyAppendVertices B [a,b]
      [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second]) :
    AppendLayout B (![a,b] : Fin 2 → TreeAddress H.vertices) (.inr 0) (.inr 1) := by
  let η : Fin 2 → Fin B.arity := ![B.first,B.second]
  have inj : Function.Injective η := by
    intro n p h
    fin_cases n <;> fin_cases p
    · rfl
    · exact (B.distinct h).elim
    · exact (B.distinct h.symm).elim
    · rfl
  let e := appendLabels B η inj (fun t n => by fin_cases n; exact hf.1 t; exact hg.1 t)
    (fun t ht => by
      rcases ht with rfl | rfl
      · exact ⟨.inr 0,rfl⟩
      · exact ⟨.inr 1,rfl⟩)
  refine ⟨e,fun _ => rfl,rfl,rfl,![u,v],?_,?_,?_,?_,?_⟩
  · intro n
    fin_cases n
    · exact ha
    · exact hb
  · intro n
    fin_cases n
    · exact hu
    · exact hv
  · intro n
    fin_cases n
    · exact hf
    · exact hg
  · exact hc
  · intro n p ho he
    fin_cases n <;> fin_cases p
    · rfl
    · have h := hf.2
      rw [ite_eq_left (hd he).2] at h
      exact (ho a ha (h.symm ▸ hu)).elim
    · have h := hg.2
      have top : B.after.skeleton.level v = 1 := (hd he.symm).1 ▸ (hd he.symm).2
      rw [ite_eq_left top] at h
      exact (ho b hb (h.symm ▸ hv)).elim
    · rfl

private theorem retimed_outside {k : ℕ} {H : HistoryTree k} {A : AddressedAppend H}
    (e : Level ≃o Level) {i : Fin (A.after.vertices+1)} (h : OutsideOld A i) :
    OutsideOld (retimedAppend e A) i := by
  intro b hb hl
  let c := mapAddress e.symm b
  have he : mapAddress e c = b := Prod.ext rfl (e.apply_symm_apply _)
  have hc := (retimed_legalAddress e H.skeleton c).1 (he.symm ▸ hb)
  apply h c hc
  apply mapAddress_injective e
  exact hl

private theorem retimed_located {k : ℕ} {H : HistoryTree k} {A : AddressedAppend H}
    (e : Level ≃o Level) {a : TreeAddress H.vertices} {i : Fin (A.after.vertices+1)}
    (h : Located A a i) : Located (retimedAppend e A) (mapAddress e a) i := by
  change mapAddress e (A.keep.point (a.1, e.symm (e a.2))) = _
  rw [e.symm_apply_apply]
  exact congrArg (mapAddress e) h

private def AppendLayout.retime {k m : ℕ} {H : HistoryTree k} {A : AddressedAppend H}
    {a : Fin m → TreeAddress H.vertices} {i j} (L : AppendLayout A a i j)
    (e : Level ≃o Level) :
    AppendLayout (retimedAppend e A) (mapAddress e ∘ a) i j := by
  refine ⟨L.spin,L.keep,L.first,L.second,L.vertex,fun n => (retimed_legalAddress e _ _).2 (L.legal n),
    fun n => retimed_located e (L.located n), ?_, ?_, ?_⟩
  · intro n
    have h := L.exit n
    refine ⟨h.1,?_⟩
    have htop : e (A.after.skeleton.level (L.vertex n)) = 1 ↔
        A.after.skeleton.level (L.vertex n) = 1 :=
      ⟨fun ht => e.injective (ht.trans (clockOne e).symm),
        fun ht => (congrArg e ht).trans (clockOne e)⟩
    change (if e (A.after.skeleton.level (L.vertex n)) = 1 then _ else _)
    by_cases hn : A.after.skeleton.level (L.vertex n) = 1
    · rw [ite_eq_left (htop.2 hn)]
      simpa only [hn, ite_true] using h.2
    · rw [ite_eq_right (htop.not.mpr hn)]
      have hh := h.2
      rw [ite_eq_right hn] at hh
      exact ⟨hh.1,hh.2.1,retimed_outside e hh.2.2⟩
  · intro t
    rcases L.cover t with h | ⟨b,hb,h⟩ | h
    · exact Or.inl h
    · obtain ⟨n,rfl⟩ := List.mem_ofFn.mp hb
      exact Or.inr (Or.inl ⟨_,List.mem_ofFn.mpr ⟨n,rfl⟩,retimed_located e h⟩)
    · exact Or.inr (Or.inr h)
  · intro n p h he
    apply L.distinct n p _ he
    intro b hb hl
    exact h _ ((retimed_legalAddress e _ _).2 hb) (retimed_located e hl)

private def AppendLayout.relabel {k l m : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {A : AddressedAppend H} {B : AddressedAppend J}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    {a : Fin m → TreeAddress H.vertices} {i j}
    (L : AppendLayout A a i j)
    (M : AppendLayout B (R.address ∘ a) (Sum.map R.spin id i) (Sum.map R.spin id j)) :
    ReservedAppendRelabelV8 R A B := by
  let t (n : Fin m) := A.after.skeleton.terminal (L.spin (.inr n))
  let u (n : Fin m) := B.after.skeleton.terminal (M.spin (.inr n))
  have level (n) : A.after.skeleton.level (L.vertex n) = B.after.skeleton.level (M.vertex n) :=
    (reservedLocated_levelV8 (L.legal n) (L.located n)).trans
      (reservedLocated_levelV8 (M.legal n) (M.located n)).symm
  have exits (n) :
      (t n = L.vertex n ∧ u n = M.vertex n) ∨
      (A.after.skeleton.parent (t n) = L.vertex n ∧
        B.after.skeleton.parent (u n) = M.vertex n ∧ OutsideOld A (t n) ∧ OutsideOld B (u n)) := by
    have hl := (L.exit n).2
    have hr := (M.exit n).2
    by_cases ht : A.after.skeleton.level (L.vertex n) = 1
    · rw [ite_eq_left ht] at hl
      rw [ite_eq_left ((level n).symm.trans ht)] at hr
      exact Or.inl ⟨hl,hr⟩
    · rw [ite_eq_right ht] at hl
      rw [ite_eq_right ((level n) ▸ ht)] at hr
      exact Or.inr ⟨hl.2.1,hr.2.1,hl.2.2,hr.2.2⟩
  let K : ReservedAppendCandidateCoverV9 R A B :=
    { sites := List.ofFn a
      legal := by
        intro b hb
        obtain ⟨n,rfl⟩ := List.mem_ofFn.mp hb
        exact L.legal n
      leftSite := by
        intro b hb
        obtain ⟨n,rfl⟩ := List.mem_ofFn.mp hb
        exact ⟨_,L.located n⟩
      rightSite := by
        intro b hb
        obtain ⟨n,rfl⟩ := List.mem_ofFn.mp hb
        exact ⟨_,M.located n⟩
      count := m
      leftExtra := t
      rightExtra := u
      coverLeft := L.cover
      coverRight := by simpa only [List.map_ofFn] using M.cover
      siteOrOutside := fun n => by
        rcases exits n with ⟨hl,hr⟩ | ⟨_,_,hl,hr⟩
        · exact Or.inl ⟨a n,List.mem_ofFn.mpr ⟨n,rfl⟩,hl.symm ▸ L.located n,hr.symm ▸ M.located n⟩
        · exact Or.inr ⟨hl,hr⟩
      repeats := fun n p hn _ => by
        refine ⟨fun h => congrArg u (L.distinct n p hn h),?_⟩
        rcases exits n with ⟨hl,_⟩ | ⟨_,_,_,hr⟩
        · exact (hn _ (L.legal n) (hl.symm ▸ L.located n)).elim
        · exact fun h => congrArg t (M.distinct n p hr h) }
  let e := L.spin.symm.trans ((R.spin.sumCongr (Equiv.refl (Fin m))).trans M.spin)
  have em (b : Fin k ⊕ Fin m) : e (L.spin b) = M.spin (Sum.map R.spin id b) := by
    cases b <;> simp [e]
  have keep (x : Fin k) : e (A.keep.spin x) = B.keep.spin (R.spin x) := by
    simpa only [Sum.map_inl,L.keep,M.keep] using em (.inl x)
  have ht (x : Fin A.arity) :
      K.Rel (A.after.skeleton.terminal x) (B.after.skeleton.terminal (e x)) := by
    obtain ⟨b,rfl⟩ := L.spin.surjective x
    rw [em]
    cases b with
    | inl x =>
      simp only [Sum.map_inl,L.keep,M.keep,← A.keep.terminals,← B.keep.terminals,← R.terminal]
      exact Or.inl ⟨_,Or.inl rfl,A.keep.keep_vertex _,by rw [R.address_vertex_eq]; exact B.keep.keep_vertex _⟩
    | inr n => exact Or.inr ⟨n,rfl,rfl⟩
  refine ⟨K.relabel e (fun n _ => (A.after.skeleton.ends _).trans (B.after.skeleton.ends _).symm)
    (fun n hn => ?_) ht, ?_, keep, ?_, ?_⟩
  · change OutsideOld A (t n) at hn
    rcases exits n with ⟨hl,_⟩ | ⟨hl,hr,_,_⟩
    · exact (hn _ (L.legal n) (hl.symm ▸ L.located n)).elim
    · exact Or.inl ⟨a n,L.legal n,hl.symm ▸ L.located n,hr.symm ▸ M.located n⟩
  · intro x
    exact K.reduced.vertices_of_rel (K.reduced.kept x)
  · change e A.first = B.first
    exact (congrArg e L.first.symm).trans ((em i).trans M.first)
  · change e A.second = B.second
    exact (congrArg e L.second.symm).trans ((em j).trans M.second)

private def stretch {ι : Type*} [Fintype ι] (f g : ι → ℝ) : ℝ :=
  1 + ∑ p : ι × ι, |(g p.2 - g p.1) / (f p.2 - f p.1)|

private theorem stretch_pos {ι : Type*} [Fintype ι] (f g : ι → ℝ) : 0 < stretch f g := by
  unfold stretch
  positivity

private theorem stretch_covers {ι : Type*} [Fintype ι] (f g : ι → ℝ) (i j : ι)
    (hi : f i < f j) : g j - g i ≤ stretch f g * (f j - f i) := by
  apply (div_le_iff₀ (sub_pos.mpr hi)).mp
  apply (le_abs_self _).trans
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (ι × ι)))
    (f := fun p => |(g p.2 - g p.1) / (f p.2 - f p.1)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,j))
  exact h.trans (le_add_of_nonneg_left zero_le_one)

private theorem interpolateLevels {α ι : Type*} [MeasurableSpace α] [Fintype ι] [Nonempty ι]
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

private theorem measurable_fibers {I C B : Type*} [MeasurableSpace I] [MeasurableSpace C]
    [MeasurableSpace B]
    [Countable C] [MeasurableSingletonClass C] {g : I → C} (hg : Measurable g)
    {f : I → B} (hf : ∀ c : C, Measurable (fun x : {x | g x = c} => f x)) :
    Measurable f := by
  intro t ht
  have he : f ⁻¹' t = ⋃ c : C, Subtype.val '' ((fun x : {x | g x = c} => f x) ⁻¹' t) := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨g x, ⟨⟨x,rfl⟩,hx,rfl⟩⟩
    · intro hx
      obtain ⟨c,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact hy
  rw [he]
  exact MeasurableSet.iUnion fun c => (hg (measurableSet_singleton c)).subtype_image (hf c ht)

private def relabelSymm {v w k l : ℕ} {T : MarkedSkeleton v k} {U : MarkedSkeleton w l}
    (R : ReservedSkeletonRelabelV7 T U) : ReservedSkeletonRelabelV7 U T where
  vertex := R.vertex.symm
  spin := R.spin.symm
  root := R.vertex.symm_apply_eq.mpr R.root.symm
  parent i := R.vertex.symm_apply_eq.mpr (by rw [R.parent, R.vertex.apply_symm_apply])
  level i := by simpa only [Equiv.apply_symm_apply] using (R.level (R.vertex.symm i)).symm
  terminal i := R.vertex.symm_apply_eq.mpr (by rw [R.terminal, R.spin.apply_symm_apply])

private def relabelTrans {v w u k l n : ℕ}
    {T : MarkedSkeleton v k} {U : MarkedSkeleton w l} {V : MarkedSkeleton u n}
    (R : ReservedSkeletonRelabelV7 T U) (S : ReservedSkeletonRelabelV7 U V) :
    ReservedSkeletonRelabelV7 T V where
  vertex := R.vertex.trans S.vertex
  spin := R.spin.trans S.spin
  root := (congrArg S.vertex R.root).trans S.root
  parent i := (congrArg S.vertex (R.parent i)).trans (S.parent (R.vertex i))
  level i := (R.level i).trans (S.level (R.vertex i))
  terminal i := (congrArg S.vertex (R.terminal i)).trans (S.terminal (R.spin i))

private structure HistoryChart {I : Type*} [MeasurableSpace I] {n : I → ℕ}
    (H : (x : I) → HistoryTree (n x)) {ι : Type*} (name : (x : I) → ι → Fin (n x)) where
  arity : ℕ
  model : HistoryTree arity
  pick : ι → Fin arity
  time : I → Level ≃o Level
  measurable_time : ∀ q, Measurable (fun x => time x q)
  rel : ∀ x, ReservedSkeletonRelabelV7 (retimedHistory (time x) model).skeleton (H x).skeleton
  names : ∀ x i, (rel x).spin (pick i) = name x i
  marks : ∀ x j, TaggedEarlierV3.hasOriginalMark model j ↔
    TaggedEarlierV3.hasOriginalMark (H x) ((rel x).vertex j)

private def HistoryChart.comp {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    {n : I → ℕ} {H : (x : I) → HistoryTree (n x)} {ι : Type*}
    {name : (x : I) → ι → Fin (n x)} (C : HistoryChart H name) {g : J → I} (hg : Measurable g) :
    HistoryChart (fun x => H (g x)) (fun x => name (g x)) :=
  ⟨C.arity,C.model,C.pick,C.time ∘ g,fun q => (C.measurable_time q).comp hg,
    fun x => C.rel (g x),fun x => C.names (g x),fun x => C.marks (g x)⟩

private def HistoryChart.const {I : Type*} [MeasurableSpace I] {k : ℕ} (H : HistoryTree k)
    {ι : Type*} (p : ι → Fin k) : HistoryChart (fun _ : I => H) (fun _ => p) :=
  ⟨k,H,p,fun _ => OrderIso.refl _,fun _ => measurable_const,
    fun _ => ⟨Equiv.refl _,Equiv.refl _,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
    fun _ _ => rfl,fun _ _ => Iff.rfl⟩

private def addedNames {k : ℕ} {H : HistoryTree k} {ι : Type*}
    (A : AddressedAppend H) (p : ι → Fin k) : ι ⊕ Bool → Fin A.arity :=
  Sum.elim (A.keep.spin ∘ p) (fun b => if b then A.second else A.first)

private def HistoryChart.link {I : Type*} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    (C : HistoryChart H p) (x y : I) (e : Level ≃o Level)
    (he : ∀ j, e (C.time x (C.model.skeleton.level j)) = C.time y (C.model.skeleton.level j)) :
    ReservedSkeletonRelabelV7 (retimedHistory e (H x)).skeleton (H y).skeleton :=
  let R := C.rel x
  let R' : ReservedSkeletonRelabelV7 (retimedHistory (C.time y) C.model).skeleton
      (retimedHistory e (H x)).skeleton :=
    ⟨R.vertex,R.spin,R.root,R.parent,
      fun j => (he j).symm.trans (congrArg e (R.level j)),R.terminal⟩
  relabelTrans (relabelSymm R') (C.rel y)

set_option maxHeartbeats 700000 in
private theorem measurable_append {I : Type*} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    (C : HistoryChart H p) (B : ∀ x, AddressedAppend (H x))
    {m : ℕ} (a : I → Fin m → TreeAddress C.model.vertices)
    (ha : ∀ j, Measurable (fun x => a x j))
    (i j : Fin C.arity ⊕ Fin m)
    (layout : ∀ x, AppendLayout (B x) ((C.rel x).address ∘ a x)
      (Sum.map (C.rel x).spin id i) (Sum.map (C.rel x).spin id j))
    (marks : ∀ x, ∃ ms, AppendMarks (B x) ms ∧ ∀ b ∈ ms, b.rank ≠ none)
    {f : I → ℝ}
    (test : ∀ (s : Set I), HistoryChart (fun x : s => (B x).after)
      (fun x => addedNames (B x) (p x)) → Measurable (fun x : s => f x)) :
    Measurable f := by
  let N := Fin (C.model.vertices+1) ⊕ (Fin m ⊕ Bool)
  let levels (x : I) : N → Level := Sum.elim (C.time x ∘ C.model.skeleton.level)
    (Sum.elim (fun j => (a x j).2) (fun b => if b then 1 else 0))
  have ml (i : N) : Measurable (fun x => levels x i) := by
    rcases i with i | (j | b)
    · exact C.measurable_time _
    · exact (ha j).snd
    · exact measurable_const
  let code (x : I) := ((fun j => (a x j).1), fun (i j : N) => if levels x i ≤ levels x j then true else false)
  have mc : Measurable code := by
    apply Measurable.prodMk
    · exact Measurable.of_eval fun j => (ha j).fst
    · refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      exact Measurable.ite (measurableSet_le (ml i) (ml j)) measurable_const measurable_const
  apply measurable_fibers mc
  intro c
  let s : Set I := {x | code x = c}
  by_cases hs : Nonempty s
  · let x₀ : s := hs.some
    have hc (x : s) : code x₀ = code x := x₀.property.trans x.property.symm
    have order (x : s) (i j : N) : levels x₀ i ≤ levels x₀ j ↔ levels x i ≤ levels x j := by
      have h := congrArg (fun c => c.2 i j) (hc x)
      by_cases h0 : levels x₀ i ≤ levels x₀ j <;> by_cases hx : levels x i ≤ levels x j <;>
        simp [code, h0, hx] at h ⊢
    obtain ⟨φ,hφ,mφ⟩ := interpolateLevels (α := s) (ι := N) (levels x₀) (fun x : s => levels x.val)
      (fun i => (ml i).comp measurable_subtype_coe) order
      (.inr (.inr false)) (.inr (.inr true)) rfl rfl (fun _ => rfl) (fun _ => rfl)
    let R (x : s) := C.link x₀ x (φ x) (fun j => hφ x (.inl j))
    have vtx (x : s) (j : Fin (C.model.vertices+1)) :
        (R x).vertex ((C.rel x₀).vertex j) = (C.rel x).vertex j := by
      change (C.rel x).vertex ((C.rel x₀).vertex.symm ((C.rel x₀).vertex j)) = _
      rw [Equiv.symm_apply_apply]
    have spin (x : s) (j : Fin C.arity) :
        (R x).spin ((C.rel x₀).spin j) = (C.rel x).spin j := by
      change (C.rel x).spin ((C.rel x₀).spin.symm ((C.rel x₀).spin j)) = _
      rw [Equiv.symm_apply_apply]
    have site (x : s) :
        (R x).address ∘ mapAddress (φ x) ∘ (C.rel x₀).address ∘ a x₀ =
        (C.rel x).address ∘ a x := by
      funext j
      have hj := congrArg (fun c => c.1 j) (hc x)
      exact Prod.ext ((vtx x _).trans (congrArg (C.rel x).vertex hj)) (hφ x (.inr (.inl j)))
    have name (x : s) (d : Fin C.arity ⊕ Fin m) :
        Sum.map (R x).spin id (Sum.map (C.rel x₀).spin id d) = Sum.map (C.rel x).spin id d := by
      cases d with
      | inl i => exact congrArg Sum.inl (spin x i)
      | inr i => rfl
    let L (x : s) : AppendLayout (B x)
        ((R x).address ∘ (mapAddress (φ x) ∘ (C.rel x₀).address ∘ a x₀))
        (Sum.map (R x).spin id (Sum.map (C.rel x₀).spin id i))
        (Sum.map (R x).spin id (Sum.map (C.rel x₀).spin id j)) := by
      rw [name, name, site]
      exact layout x
    let S (x : s) := AppendLayout.relabel (R x) ((layout x₀).retime (φ x)) (L x)
    apply test s
    refine ⟨(B x₀).arity, (B x₀).after, addedNames (B x₀) (p x₀),φ,mφ,
      fun x => (S x).geometry, ?_, ?_⟩
    · intro x d
      change (S x).geometry.spin (addedNames (B x₀) (p x₀) d) = addedNames (B x) (p x) d
      rcases d with d | (_|_)
      · change (S x).geometry.spin ((B x₀).keep.spin (p x₀ d)) = (B x).keep.spin (p x d)
        rw [← C.names x₀ d, ← C.names x d]
        exact ((S x).keepSpin _).trans (congrArg (B x).keep.spin (spin x _))
      · exact (S x).first
      · exact (S x).second
    · intro x d
      obtain ⟨m₀,hm₀,he₀⟩ := marks x₀
      obtain ⟨m₁,hm₁,he₁⟩ := marks x
      change TaggedEarlierV3.hasOriginalMark (B x₀).after d ↔
        TaggedEarlierV3.hasOriginalMark (B x).after ((S x).geometry.vertex d)
      rw [oldMark_append hm₀ he₀, oldMark_append hm₁ he₁]
      have mk (t : Fin ((H x₀).vertices+1)) :
          TaggedEarlierV3.hasOriginalMark (H x₀) t ↔
          TaggedEarlierV3.hasOriginalMark (H x) ((R x).vertex t) := by
        obtain ⟨j,rfl⟩ := (C.rel x₀).vertex.surjective t
        rw [vtx]
        exact (C.marks x₀ j).symm.trans (C.marks x j)
      constructor
      · rintro ⟨t,rfl,ht⟩
        exact ⟨(R x).vertex t,((S x).keepVertex t).symm,(mk t).1 ht⟩
      · rintro ⟨t,ht,hm⟩
        obtain ⟨y,rfl⟩ := (R x).vertex.surjective t
        exact ⟨y,(S x).geometry.vertex.injective (((S x).keepVertex y).trans ht),(mk y).2 hm⟩
  · let _ : IsEmpty s := not_nonempty_iff.mp hs
    exact measurable_of_empty _

private theorem measurable_at_fin {I : Type*} [MeasurableSpace I] {n : ℕ}
    {a : I → Fin n} (ha : Measurable a) {f : Fin n → I → Level}
    (hf : ∀ j, Measurable (f j)) : Measurable (fun x => f (a x) x) := by
  apply measurable_fibers ha
  intro j
  have e (x : {x | a x = j}) : f (a x) x = f j x := by rw [x.property]
  simp_rw [e]
  exact (hf j).comp measurable_subtype_coe

private abbrev HistoryChart.history {I : Type*} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    (C : HistoryChart H p) (x : I) : HistoryTree C.arity := retimedHistory (C.time x) C.model

private theorem measurable_rankAddress {I : Type*} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    (C : HistoryChart H p) (D : Trial) :
    Measurable (fun z : I × AddressChoice C.model.vertices =>
      choiceAddress D (C.history z.1).skeleton z.2) := by
  let v := C.model.vertices
  let E := MeasurableEquiv.prodSumDistrib I (Fin (v+1)) (Fin (v+1) × ℝ)
  let f : (I × Fin (v+1)) ⊕ (I × (Fin (v+1) × ℝ)) → TreeAddress v :=
    Sum.elim (fun z : I × Fin (v+1) => (z.2, (C.history z.1).skeleton.level z.2))
      (fun z : I × (Fin (v+1) × ℝ) => (z.2.1, freeQuantile D z.2.2))
  have hf : Measurable f := by
    apply measurable_fun_sum
    · exact measurable_snd.prodMk
        (measurable_at_fin measurable_snd (fun j => (C.measurable_time _).comp measurable_fst))
    · exact measurable_snd.fst.prodMk ((measurable_quantile D).comp measurable_snd.snd)
  convert hf.comp E.measurable using 1
  funext ⟨x,b⟩
  cases b <;> rfl

private theorem measurable_rankLegal {I : Type*} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    (C : HistoryChart H p) (D : Trial) :
    MeasurableSet {z : I × AddressChoice C.model.vertices |
      legalChoice D (C.history z.1).skeleton z.2} := by
  let v := C.model.vertices
  let U := I × (Fin (v+1) × ℝ)
  let E := MeasurableEquiv.prodSumDistrib I (Fin (v+1)) (Fin (v+1) × ℝ)
  let S : Set ((I × Fin (v+1)) ⊕ U) :=
    {z | Sum.elim (fun _ => True) (fun z : U =>
      z.2.2 ∈ Ioo 0 (1-D.s) ∧ legalAddress (C.history z.1).skeleton (z.2.1, freeQuantile D z.2.2)) z}
  have hS : MeasurableSet S := by
    rw [measurableSet_sum_iff]
    refine ⟨MeasurableSet.univ, ?_⟩
    have lo : Measurable (fun z : U => (C.history z.1).skeleton.level
        (C.model.skeleton.parent z.2.1)) :=
      measurable_at_fin ((measurable_of_finite C.model.skeleton.parent).comp measurable_snd.fst)
        (fun j => (C.measurable_time _).comp measurable_fst)
    have hi : Measurable (fun z : U => (C.history z.1).skeleton.level z.2.1) :=
      measurable_at_fin measurable_snd.fst (fun j => (C.measurable_time _).comp measurable_fst)
    have q : Measurable (fun z : U => freeQuantile D z.2.2) :=
      (measurable_quantile D).comp measurable_snd.snd
    exact (measurable_snd.snd measurableSet_Ioo).inter
      ((measurableSet_eq_fun q hi).union
        ((measurableSet_lt (α := Level) lo q).inter (measurableSet_lt (α := Level) q hi)))
  convert E.measurable hS using 1
  ext ⟨x,b⟩
  cases b <;> rfl

private theorem measurable_on_cut {I : Type*} [MeasurableSpace I] {s : Set I}
    (hs : MeasurableSet s) [DecidablePred (· ∈ s)] {f : I → ℝ} (hf : Measurable (fun x : s => f x)) :
    Measurable (fun x => if x ∈ s then f x else 0) := by
  apply measurable_of_restrict_of_restrict_compl hs
  · change Measurable (fun x : s => if x.val ∈ s then f x else 0)
    simpa only [Subtype.coe_prop, ite_true] using hf
  · change Measurable (fun x : (sᶜ : Set I) => if x.val ∈ s then f x else 0)
    have e (x : (sᶜ : Set I)) : (if x.val ∈ s then f x else 0) = 0 :=
      ite_eq_right x.property
    simp only [e]
    exact measurable_const

private abbrev HistoryChart.move {I : Type*} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    (C : HistoryChart H p) (x : I) (u : WithinMove C.model.vertices C.arity) :
    WithinMove (H x).vertices (n x) :=
  u.mapNamesV6 (C.rel x).spin (C.rel x).rankEquiv

private theorem move_legal_iff {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (u : WithinMove H.vertices k) :
    legalWithinMove D J (u.mapNamesV6 R.spin R.rankEquiv) ↔ legalWithinMove D H u := by
  cases u with
  | oldPair i j h => rfl
  | oldFresh i a => exact R.legal_rank_iff D a
  | separate a b => exact and_congr (R.legal_rank_iff D a) (R.legal_rank_iff D b)
  | same a => exact R.legal_rank_iff D a
  | branch a w =>
    change (legalChoice D J.skeleton (R.rankEquiv a) ∧ w ∈ Ioo 0 (1-D.s) ∧
      (choiceAddress D J.skeleton (R.rankEquiv a)).2 < freeQuantile D w) ↔ _
    rw [R.legal_rank_iff, ← R.rankLevel D a]
    rfl

universe u

private def AppendTestMeasurable {I : Type u} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} (p : (x : I) → ι → Fin (n x))
    {D : Trial} (A : ∀ x, AddressedSource D (H x))
    (F : ∀ x, WithinMove (H x).vertices (n x) → ℝ) : Prop :=
  ∀ {J : Type u} [MeasurableSpace J] {g : J → I}, Measurable g →
    ∀ v : (x : J) → WithinMove (H (g x)).vertices (n (g x)),
      HistoryChart (fun x => ((v x).apply (A (g x))).after)
        (fun x => addedNames ((v x).apply (A (g x))) (p (g x))) →
      Measurable (fun x => F (g x) (v x))

private theorem measurable_current_row {I J : Type u} [MeasurableSpace I] [MeasurableSpace J]
    {n : I → ℕ} {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    {D : Trial} (C : HistoryChart H p) (A : ∀ x, AddressedSource D (H x))
    (hA : ∀ x, CanonicalAppendGeometry (A x))
    {F : ∀ x, WithinMove (H x).vertices (n x) → ℝ} (hf : AppendTestMeasurable p A F)
    {g : J → I} (hg : Measurable g)
    (v : J → WithinMove C.model.vertices C.arity)
    (hv : ∀ x, legalWithinMove D (C.history (g x)) (v x))
    {m : ℕ} (a : J → Fin m → TreeAddress C.model.vertices) (ha : ∀ j, Measurable (fun x => a x j))
    (i j : Fin C.arity ⊕ Fin m)
    (layout : ∀ x, AppendLayout ((C.move (g x) (v x)).apply (A (g x)))
      ((C.rel (g x)).address ∘ a x) (Sum.map (C.rel (g x)).spin id i) (Sum.map (C.rel (g x)).spin id j)) :
    Measurable (fun x => F (g x) (C.move (g x) (v x))) := by
  apply measurable_append (C.comp hg) (fun x => (C.move (g x) (v x)).apply (A (g x))) a ha i j layout
  · intro x
    exact move_marks (hA (g x)) _ ((move_legal_iff (C.rel (g x)) (v x)).2 (hv x))
  · intro s c
    exact hf (hg.comp measurable_subtype_coe) (fun x : s => C.move (g x) (v x)) c

private structure BorelRows {I : Type*} [MeasurableSpace I] {v k : ℕ}
    (F : I → RankedSourceTests v k) : Prop where
  old : ∀ i j, Measurable (fun x => (F x).oldPair i j)
  fresh : ∀ i, Measurable (fun z : I × AddressChoice v => (F z.1).oldFresh i z.2)
  separate : Measurable (fun z : I × AddressChoice v × AddressChoice v => (F z.1).separate z.2.1 z.2.2)
  same : Measurable (fun z : I × AddressChoice v => (F z.1).same z.2)

private def HistoryChart.current {I : Type*} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    (D : Trial) (C : HistoryChart H p) (F : ∀ x, WithinMove (H x).vertices (n x) → ℝ)
    (x : I) : WithinMove C.model.vertices C.arity → ℝ
  | .oldPair i j h => F x (C.move x (.oldPair i j h))
  | .branch _ _ => 0
  | v => if legalWithinMove D (C.history x) v then F x (C.move x v) else 0

set_option maxHeartbeats 1000000 in
private theorem borel_current {I : Type u} [MeasurableSpace I]
    {n : I → ℕ} {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    {D : Trial} (C : HistoryChart H p) (A : ∀ x, AddressedSource D (H x))
    (hA : ∀ x, CanonicalAppendGeometry (A x))
    {F : ∀ x, WithinMove (H x).vertices (n x) → ℝ} (hf : AppendTestMeasurable p A F) :
    BorelRows (fun x => withinMoveReadoutV6 (C.current D F x)) := by
  let V := AddressChoice C.model.vertices
  let legal : Set (I × V) := {z | legalChoice D (C.history z.1).skeleton z.2}
  have hlegal : MeasurableSet legal := measurable_rankLegal C D
  have had := measurable_rankAddress C D
  constructor
  · intro i j
    by_cases ne : i ≠ j
    · simp only [withinMoveReadoutV6, dite_eq_left ne, HistoryChart.current]
      apply measurable_current_row C A hA hf (g := fun x : I => x) measurable_id
        (fun _ => .oldPair i j ne) (fun _ => trivial) (fun _ => Fin.elim0)
        (fun j => j.elim0) (.inl i) (.inl j)
      intro x
      have e : (C.rel x).address ∘ (Fin.elim0 : Fin 0 → TreeAddress C.model.vertices) =
          Fin.elim0 := funext (fun n => n.elim0)
      rw [e]
      exact layoutOldPair (hA x) _ _ _
    · simp only [withinMoveReadoutV6, dite_eq_right ne]
      exact measurable_const
  · intro i
    change Measurable (fun z : I × V => if z ∈ legal then F z.1 (C.move z.1 (.oldFresh i z.2)) else 0)
    apply measurable_on_cut hlegal
    apply measurable_current_row C A hA hf (g := fun z : legal => z.val.1)
      (measurable_fst.comp measurable_subtype_coe) (fun z => .oldFresh i z.val.2)
      (fun z => z.property) (fun z (_ : Fin 1) => choiceAddress D (C.history z.val.1).skeleton z.val.2)
      (fun _ => had.comp measurable_subtype_coe) (.inl i) (.inr 0)
    intro z
    have e := (C.rel z.val.1).address_choice D z.val.2
    change AppendLayout ((A z.val.1).oldFresh ((C.rel z.val.1).spin i)
      ((C.rel z.val.1).rankEquiv z.val.2)) (fun _ : Fin 1 =>
      (C.rel z.val.1).address (choiceAddress D (C.history z.val.1).skeleton z.val.2))
      (.inl ((C.rel z.val.1).spin i)) (.inr 0)
    rw [e]
    exact layoutOldFresh (hA _) _ _ (((C.rel z.val.1).legal_rank_iff D z.val.2).2 z.property)
  · let U := I × V × V
    let f (z : U) := (z.1,z.2.1)
    let g (z : U) := (z.1,z.2.2)
    have mf : Measurable f := measurable_fst.prodMk measurable_snd.fst
    have mg : Measurable g := measurable_fst.prodMk measurable_snd.snd
    let cut : Set U := f ⁻¹' legal ∩ g ⁻¹' legal
    have eval (z : U) : (withinMoveReadoutV6 (C.current D F z.1)).separate z.2.1 z.2.2 =
        if z ∈ cut then F z.1 (C.move z.1 (.separate z.2.1 z.2.2)) else 0 := by
      have same : z ∈ cut ↔ legalWithinMove D (C.history z.1) (.separate z.2.1 z.2.2) := Iff.rfl
      by_cases h : z ∈ cut
      · simp only [withinMoveReadoutV6, HistoryChart.current, ite_eq_left h, ite_eq_left (same.1 h)]
      · simp only [withinMoveReadoutV6, HistoryChart.current, ite_eq_right h, ite_eq_right (same.not.1 h)]
    simp_rw [eval]
    have hcut : MeasurableSet cut := (mf hlegal).inter (mg hlegal)
    apply measurable_on_cut hcut
    let a (z : cut) := (C.rel z.val.1).rankEquiv z.val.2.1
    let b (z : cut) := (C.rel z.val.1).rankEquiv z.val.2.2
    let sites (z : cut) : Fin 2 → TreeAddress C.model.vertices :=
      ![choiceAddress D (C.history z.val.1).skeleton z.val.2.1,
        choiceAddress D (C.history z.val.1).skeleton z.val.2.2]
    have hm (i : Fin 2) : Measurable (fun z => sites z i) := by
      fin_cases i
      · exact had.comp (mf.comp measurable_subtype_coe)
      · exact had.comp (mg.comp measurable_subtype_coe)
    apply measurable_current_row C A hA hf (g := fun z : cut => z.val.1)
      (measurable_fst.comp measurable_subtype_coe) (fun z => .separate z.val.2.1 z.val.2.2)
      (fun z => z.property) sites hm (.inr 0) (.inr 1)
    intro z
    let T := (H z.val.1).skeleton
    have ha : legalChoice D T (a z) := ((C.rel z.val.1).legal_rank_iff D _).2 z.property.1
    have hb : legalChoice D T (b z) := ((C.rel z.val.1).legal_rank_iff D _).2 z.property.2
    have ea : (C.rel z.val.1).address ∘ sites z = ![choiceAddress D T (a z),choiceAddress D T (b z)] := by
      funext i
      fin_cases i <;> exact (C.rel z.val.1).address_choice D _
    rw [ea]
    let B := (A z.val.1).separate (a z) (b z)
    let L := (hA z.val.1).2.2.1 (a z) (b z) ha hb
    have h := L.choose_spec.choose_spec
    exact layoutTwoFresh B _ _ (reservedLegalChoice_addressV9 D T _ ha)
      (reservedLegalChoice_addressV9 D T _ hb) L.choose L.choose_spec.choose
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
  · change Measurable (fun z : I × V => if z ∈ legal then F z.1 (C.move z.1 (.same z.2)) else 0)
    apply measurable_on_cut hlegal
    let sites (z : legal) (_ : Fin 2) := choiceAddress D (C.history z.val.1).skeleton z.val.2
    apply measurable_current_row C A hA hf (g := fun z : legal => z.val.1)
      (measurable_fst.comp measurable_subtype_coe) (fun z => .same z.val.2) (fun z => z.property)
      sites (fun _ => had.comp measurable_subtype_coe) (.inr 0) (.inr 1)
    intro z
    let T := (H z.val.1).skeleton
    let a := (C.rel z.val.1).rankEquiv z.val.2
    let b := choiceAddress D T a
    have hb : legalChoice D T a := ((C.rel z.val.1).legal_rank_iff D _).2 z.property
    have eb : (C.rel z.val.1).address ∘ sites z = ![b,b] := by
      funext i
      fin_cases i <;> exact (C.rel z.val.1).address_choice D _
    rw [eb]
    let B := (A z.val.1).same a
    let L := (hA z.val.1).2.2.2.1 a hb
    have h := L.choose_spec
    have hl := reservedLegalChoice_addressV9 D T _ hb
    exact layoutTwoFresh B _ _ hl hl L.choose L.choose h.1 h.1 h.2.1 h.2.2.1
      h.2.2.2.1 (onlyAppendVertices_repeatSiteV9 h.2.2.2.2.1)

private theorem chart_tag {I : Type*} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    (C : HistoryChart H p) (i j : ι) (r : Level) :
    MeasurableSet {x | atOriginalTag (H x) (p x i,p x j) r} := by
  let i₀ := C.pick i
  let j₀ := C.pick j
  let q := pairMeet C.model.original (i₀,j₀)
  let v := C.model.testedVertex (i₀,j₀)
  have e (x : I) : atOriginalTag (H x) (p x i,p x j) r ↔
      C.time x q = r ∧ TaggedEarlierV3.hasOriginalMark C.model v := by
    have nm (b : ι) := C.names x b
    rw [← nm i, ← nm j, TaggedEarlierV3.atOriginalTag_iff]
    rw [← relabel_pairMeet (C.rel x) i₀ j₀, ← (C.rel x).testedVertex_eq i₀ j₀]
    change C.time x q = r ∧ TaggedEarlierV3.hasOriginalMark (H x) ((C.rel x).vertex v) ↔ _
    exact and_congr Iff.rfl (C.marks x v).symm
  simp_rw [e]
  by_cases h : TaggedEarlierV3.hasOriginalMark C.model v
  · simpa only [h, and_true] using measurableSet_eq_fun (C.measurable_time q) measurable_const
  · simp [h]

private def clockedOriginal {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} (G : OriginalTree k) :
    OriginalTree k :=
  let h := varianceMap_order D hρ
  { G with level := varianceMap D ∘ G.level
           schedule := ⟨h.1.monotone.comp_antitone G.schedule.1,
             (congrArg (varianceMap D) G.schedule.2.1).trans h.2.2,
             (congrArg (varianceMap D) G.schedule.2.2).trans h.2.1⟩ }

private def spinRead {d : ℕ} {T : FiniteTerminalGenealogy d} {k : ℕ}
    (labels : Fin k → SpinAddress T) (z : RawSample 1 T) : Fin k → Configuration 1 :=
  fun i => spinAt (E := VectorBrownianSample 1) (labels i) z.2

private theorem measurable_spinRead {d : ℕ} {T : FiniteTerminalGenealogy d} {k : ℕ}
    (labels : Fin k → SpinAddress T) : Measurable (spinRead labels) :=
  Measurable.of_eval fun i => (measurable_observationLeafSpin T (labels i)).comp measurable_snd

private def blockTest {k : ℕ} (pairs : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3))
    (σ : Fin k → Configuration 1) : ℝ :=
  ∏ b ∈ B, Paper.spinSign (σ (pairs b).1 0) * Paper.spinSign (σ (pairs b).2 0)

private def spinMoment (D : Trial) {k : ℕ} (G : OriginalTree k)
    (pairs : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) : ℝ :=
  ∫ z, blockTest pairs B (spinRead G.labels z)
    ∂rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree

private theorem spinMoment_relabel {D : Trial} (hρ : 0 < D.ρ)
    (matched : MatchLabelledAncestorLevelsStatement)
    {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (hk : 0 < k)
    (pairs : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) :
    spinMoment D H.original pairs B =
      spinMoment D J.original (fun b => (R.spin (pairs b).1,R.spin (pairs b).2)) B := by
  let G := clockedOriginal hρ H.original
  let K := clockedOriginal hρ J.original
  let L : OriginalTree k := ⟨K.depth,K.tree,K.level,K.schedule,R.spin.trans K.labels⟩
  have equal : ∀ i j, meetLevel G.level (G.labels i) (G.labels j) =
      meetLevel L.level (L.labels i) (L.labels j) :=
    fun i j => congrArg (varianceMap D) (relabel_pairMeet R i j)
  have h := matched 1 k _ (responseScalarRow_admissible D hρ) hk G L equal
  change (rawLaw _ G.level G.tree).map (spinRead G.labels) =
    (rawLaw _ L.level L.tree).map (spinRead L.labels) at h
  have m := measurable_of_finite (blockTest pairs B)
  unfold spinMoment
  change (∫ z, blockTest pairs B (spinRead G.labels z) ∂rawLaw _ G.level G.tree) =
    ∫ z, blockTest pairs B (spinRead L.labels z) ∂rawLaw _ L.level L.tree
  rw [← integral_map (measurable_spinRead G.labels).aemeasurable m.aestronglyMeasurable,
    ← integral_map (measurable_spinRead L.labels).aemeasurable m.aestronglyMeasurable, h]

private theorem chart_moment {I : Type} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    (C : HistoryChart H p) {D : Trial} (hρ : 0 < D.ρ) (matched : MatchLabelledAncestorLevelsStatement)
    (pairs : Fin 3 → ι × ι) (B : Finset (Fin 3)) :
    Measurable (fun x => spinMoment D (H x).original
      (fun b => (p x (pairs b).1,p x (pairs b).2)) B) := by
  let c := fun b => (C.pick (pairs b).1,C.pick (pairs b).2)
  have eq (x : I) : spinMoment D (C.history x).original c B =
      spinMoment D (H x).original (fun b => (p x (pairs b).1,p x (pairs b).2)) B := by
    have h := spinMoment_relabel hρ matched (C.rel x) (Nat.zero_lt_of_lt (C.pick (pairs 0).1).isLt) c B
    simpa only [c, C.names] using h
  simp_rw [← eq]
  exact Marked.scheduledRecordIntegral _ (responseScalarRow_admissible D hρ)
    (fun x j => varianceMap D (C.time x (C.model.original.level j)))
    (fun j => (varianceMap_order D hρ).1.monotone.measurable.comp (C.measurable_time _))
    C.model.original.tree
    ((measurable_of_finite (blockTest c B)).comp (measurable_spinRead C.model.original.labels))

private theorem spinMoment_bound {D : Trial} (rows : RowKernelStatement) (hρ : 0 < D.ρ)
    {k : ℕ} (G : OriginalTree k) (pairs : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) :
    |spinMoment D G pairs B| ≤ 1 := by
  let J := clockedOriginal hρ G
  let μ := rawLaw (responseScalarRow D) J.level J.tree
  let _ : IsProbabilityMeasure μ :=
    (rows 1 _ (responseScalarRow_admissible D hρ)).2.2.2.2.2.2.2
      J.depth J.level J.tree J.schedule.2.1 J.schedule.1 J.schedule.2.2
  have hb (z : RawSample 1 J.tree) : |blockTest pairs B (spinRead J.labels z)| ≤ 1 := by
    simp [blockTest, Finset.abs_prod, abs_mul, Paper.abs_spinSign]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun z => blockTest pairs B (spinRead J.labels z))
    (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)
  change |∫ z, blockTest pairs B (spinRead J.labels z) ∂μ| ≤ 1
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

private theorem rankKernel {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hT : ∀ j, Measurable (fun x => (T x).level j))
    (hP : ∀ j, Measurable (fun x => (T x).parent j))
    (hO : ∀ j, Measurable (fun x => outgoingCount (T x) j)) :
    ∃ K : Kernel I (AddressChoice v), IsSFiniteKernel K ∧ ∀ x, K x = addressRankMeasure D (T x) := by
  let _ : IsFiniteMeasure (freeRanks D.s) := Marked.freeRanks_finite D
  let emb (j : Fin (v+1)) (w : ℝ) : AddressChoice v := Sum.inr (j,w)
  have hEmb (j : Fin (v+1)) : Measurable (emb j) :=
    measurable_inr.comp (measurable_const.prodMk measurable_id)
  let weight (j : Fin (v+1)) (x : I) : ℝ≥0∞ :=
    ENNReal.ofReal (((outgoingCount (T x) j : ℝ)-1) * cdf D ((T x).level j))
  have hw (j : Fin (v+1)) : Measurable (weight j) :=
    (((((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hO j)).sub measurable_const)).mul
      ((measurable_cdf D).comp (hT j))).ennreal_ofReal
  let atVertex (j : Fin (v+1)) := (Kernel.const I (Measure.dirac (Sum.inl j : AddressChoice v))).withDensity
    (fun x _ => weight j x)
  let (j : Fin (v+1)) : IsSFiniteKernel (atVertex j) :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun _ _ => ENNReal.ofReal_ne_top)
  let L (j : Fin (v+1)) (x : I) : Set ℝ := {w | legalAddress (T x) (j,freeQuantile D w)}
  let density (j : Fin (v+1)) (x : I) (w : ℝ) : ℝ≥0∞ := (L j x).indicator (fun _ => 1) w
  have hden (j : Fin (v+1)) : Measurable (Function.uncurry (density j)) := by
    let U := I × ℝ
    have lo : Measurable (fun z : U => (T z.1).level ((T z.1).parent j)) :=
      measurable_at_fin ((hP j).comp measurable_fst) (fun i => (hT i).comp measurable_fst)
    have hi : Measurable (fun z : U => (T z.1).level j) := (hT j).comp measurable_fst
    have hq : Measurable (fun z : U => freeQuantile D z.2) := (measurable_quantile D).comp measurable_snd
    exact (measurable_const (a := (1 : ℝ≥0∞))).indicator
      ((measurableSet_eq_fun hq hi).union ((measurableSet_lt (α := Level) lo hq).inter (measurableSet_lt (α := Level) hq hi)))
  let ranks (j : Fin (v+1)) := (Kernel.const I (freeRanks D.s)).withDensity (density j)
  let (j : Fin (v+1)) : IsSFiniteKernel (ranks j) :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun x w => by
      by_cases h : w ∈ L j x <;> simp [density, h])
  let μ (j : Fin (v+1)) := atVertex j + (ranks j).map (emb j)
  let K := Kernel.sum μ
  let (j : Fin (v+1)) : IsSFiniteKernel (μ j) := by dsimp only [μ]; infer_instance
  refine ⟨K, inferInstance, fun x => ?_⟩
  change Kernel.sum μ x = _
  rw [Kernel.sum_apply, Measure.sum_fintype, addressRankMeasure]
  apply Finset.sum_congr rfl
  intro j _
  have hm (x : I) : MeasurableSet (L j x) :=
    (measurable_quantile D) (show MeasurableSet
      ({(T x).level j} ∪ Ioo ((T x).level ((T x).parent j)) ((T x).level j)) from
      (measurableSet_singleton _).union measurableSet_Ioo)
  dsimp only [μ, atVertex, ranks, density]
  have hWh : Measurable (Function.uncurry (fun (x : I) (_ : AddressChoice v) => weight j x)) :=
    (hw j).comp measurable_fst
  have hr : (freeRanks D.s).withDensity (density j x) = (freeRanks D.s).restrict (L j x) := by
    change (freeRanks D.s).withDensity ((L j x).indicator (1 : ℝ → ℝ≥0∞)) = _
    exact withDensity_indicator_one (hm x)
  rw [add_apply, Kernel.map_apply _ (hEmb j),
    Kernel.withDensity_apply _ hWh, Kernel.const_apply, withDensity_const,
    Kernel.withDensity_apply _ (hden j), Kernel.const_apply, hr]

private theorem BorelRows.slice {I : Type*} [MeasurableSpace I] {v k : ℕ}
    {F : I → RankedSourceTests v k} (hF : BorelRows F)
    (zero : ∀ x, (F x).branch = fun _ _ => 0) (x : I) : RankedSourceReadoutBorelV6 (F x) := by
  refine ⟨fun i => (hF.fresh i).comp (measurable_const.prodMk measurable_id),
    hF.separate.comp (measurable_const.prodMk measurable_id),
    hF.same.comp (measurable_const.prodMk measurable_id), ?_⟩
  rw [zero]
  exact measurable_const

private theorem chart_eval {I : Type} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    {D : Trial} (C : HistoryChart H p)
    {F : ∀ x, WithinMove (H x).vertices (n x) → ℝ}
    (hF : BorelRows (fun x => withinMoveReadoutV6 (C.current D F x))) :
    Measurable (fun x => withinMoveIntegral (D := D) (C.history x) (C.current D F x)) := by
  let v := C.model.vertices
  let T (x : I) := (C.history x).skeleton
  let X (x : I) := withinMoveReadoutV6 (C.current D F x)
  obtain ⟨K,hK,eK⟩ := rankKernel D T (fun j => C.measurable_time _)
    (fun _ => measurable_const) (fun j => by
      change Measurable (fun _ : I => outgoingCount C.model.skeleton j)
      exact measurable_const)
  let _ : IsSFiniteKernel K := hK
  have hp : Measurable (fun x => ∑ i : Fin C.arity, ∑ j : Fin C.arity,
      if i = j then 0 else (X x).oldPair i j) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => by
      by_cases e : i = j
      · simp only [ite_eq_left e]
        exact measurable_const
      · simp only [ite_eq_right e]
        exact hF.old i j
  have hf (i : Fin C.arity) : Measurable (fun x => ∫ a, (X x).oldFresh i a ∂K x) :=
    ((hF.fresh i).stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  let V := AddressChoice v
  let K' : Kernel (I × V) V := K.comap Prod.fst measurable_fst
  have hs₁ : Measurable (fun z : I × V => ∫ b, (X z.1).separate z.2 b ∂K' z) :=
    ((hF.separate.comp (show Measurable (fun z : (I × V) × V => (z.1.1,z.1.2,z.2)) by
      fun_prop)).stronglyMeasurable.integral_kernel_prod_right' (κ := K')).measurable
  have hs : Measurable (fun x => ∫ a, (∫ b, (X x).separate a b ∂K x) ∂K x) :=
    (hs₁.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have hw : Measurable (fun z : I × V => cdf D (choiceAddress D (T z.1) z.2).2 *
      (X z.1).same z.2) :=
    ((measurable_cdf D).comp (measurable_rankAddress C D).snd).mul hF.same
  have hd : Measurable (fun x => ∫ a, cdf D (choiceAddress D (T x) a).2 * (X x).same a ∂K x) :=
    (hw.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have h := ((hp.sub ((Finset.measurable_sum Finset.univ (fun i _ => hf i)).const_mul 2)).add hs).add hd
  simp only [withinMoveIntegral, rankedSourceEvaluation, ← eK, T,
    HistoryChart.current, integral_zero, mul_zero, add_zero]
  convert h using 1
  funext x
  rfl

private theorem current_congr {I : Type*} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    {D : Trial} (C : HistoryChart H p)
    {F : ∀ x, WithinMove (H x).vertices (n x) → ℝ}
    (zero : ∀ x a w, legalWithinMove D (H x) (.branch a w) → F x (.branch a w) = 0)
    (x : I) (v : WithinMove C.model.vertices C.arity) (hv : legalWithinMove D (C.history x) v) :
    C.current D F x v = F x (C.move x v) := by
  cases v with
  | oldPair i j h => rfl
  | oldFresh i a => exact ite_eq_left hv
  | same a => exact ite_eq_left hv
  | separate a b => exact ite_eq_left hv
  | branch a w =>
    exact (zero x _ _ ((move_legal_iff (C.rel x) (.branch a w)).2 hv)).symm

private theorem reversible_move {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (v : WithinMove J.vertices l) :
    (v.mapNamesV6 (relabelSymm R).spin (relabelSymm R).rankEquiv).mapNamesV6 R.spin R.rankEquiv = v := by
  have hr (b : AddressChoice J.vertices) : R.rankEquiv ((relabelSymm R).rankEquiv b) = b := by
    rcases b with b | ⟨b,w⟩
    · change Sum.inl (R.vertex (R.vertex.symm b)) = _
      rw [Equiv.apply_symm_apply]
    · change Sum.inr (R.vertex (R.vertex.symm b),w) = _
      rw [Equiv.apply_symm_apply]
  have hn (i : Fin l) : R.spin ((relabelSymm R).spin i) = i := R.spin.apply_symm_apply i
  cases v
  all_goals simp only [WithinMove.mapNamesV6, hr, hn]

private theorem chart_actual_integral {I : Type} [MeasurableSpace I] {n : I → ℕ}
    {H : (x : I) → HistoryTree (n x)} {ι : Type*} {p : (x : I) → ι → Fin (n x)}
    {D : Trial} (C : HistoryChart H p) (positive : ∀ x, 0 < n x)
    {F : ∀ x, WithinMove (H x).vertices (n x) → ℝ}
    (hF : BorelRows (fun x => withinMoveReadoutV6 (C.current D F x)))
    (zero : ∀ x a w, legalWithinMove D (H x) (.branch a w) → F x (.branch a w) = 0) :
    Measurable (fun x => withinMoveIntegral (D := D) (H x) (F x)) := by
  have h (x : I) : withinMoveIntegral (D := D) (H x) (F x) =
      withinMoveIntegral (D := D) (C.history x) (C.current D F x) := by
    let R := relabelSymm (C.rel x)
    let M : ReservedMoveTransportV6 D (H x) (C.history x) := R.moveTransport
    apply M.within_eq_ae (F x) (C.current D F x) (C.current D F x)
      (hF.slice (fun _ => rfl) x)
    · exact ⟨fun _ _ _ => rfl, fun _ => .of_forall (fun _ => rfl),
        .of_forall (fun _ => .of_forall (fun _ => rfl)), .of_forall (fun _ _ => rfl),
        .of_forall (fun _ => .of_forall (fun _ => rfl))⟩
    · apply (reservedWithinMove_ae_legalV9 D (H x) (positive x)).mono
      intro v hv
      let w := M.move v
      have ht : legalWithinMove D (H x) v := by cases v <;> exact hv
      have hw : legalWithinMove D (C.history x) w := (move_legal_iff R v).2 ht
      exact ((current_congr C zero x w hw).trans (congrArg (F x) (reversible_move (C.rel x) v))).symm
  simp_rw [h]
  exact chart_eval C hF

private theorem bounded_integral {I : Type*} [MeasurableSpace I] (μ : Measure I)
    [IsFiniteMeasure μ] {f : I → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C * μ.real univ := by
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
      (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x))

private theorem within_integrable_of_borel {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hk : 0 < k) {F G : WithinMove H.vertices k → ℝ}
    (mG : RankedSourceReadoutBorelV6 (withinMoveReadoutV6 G))
    (eq : ∀ u, legalWithinMove D H u → G u = F u)
    (zero : ∀ a w, legalWithinMove D H (.branch a w) → F (.branch a w) = 0)
    (C : ℝ) (hb : ∀ u, |G u| ≤ C) :
    WithinMoveIntegrable D H F := by
  let V := AddressChoice H.vertices
  let μ := addressRankMeasure D H.skeleton
  let ν (a : V) := (freeRanks D.s).restrict
    {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  let _ : IsFiniteMeasure μ := Marked.finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure (freeRanks D.s) := Marked.freeRanks_finite D
  have law := reservedWithinMove_ae_legalV9 D H hk
  have legal : ∀ᵐ a ∂μ, legalChoice D H.skeleton a :=
    (addressRankMeasureLaw D H.vertices k H.skeleton hk).2.1
  have branch : ∀ᵐ a ∂μ, (fun w => F (.branch a w)) =ᵐ[ν a] fun _ => 0 :=
    law.branch.mono fun a h => h.mono fun w hw => zero a w hw
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact (integrable_bounded μ (mG.oldFresh i) C (fun a => hb (.oldFresh i a))).congr
      (legal.mono fun a ha => eq (.oldFresh i a) ha)
  · filter_upwards [legal] with a ha
    have m : Measurable (fun b => G (.separate a b)) :=
      mG.separate.comp measurable_prodMk_left
    exact (integrable_bounded μ m C (fun b => hb (.separate a b))).congr
      (legal.mono fun b h => eq (.separate a b) ⟨ha,h⟩)
  · have m : Measurable (fun a => ∫ b, G (.separate a b) ∂μ) :=
      mG.separate.stronglyMeasurable.integral_prod_right'.measurable
    apply (integrable_bounded μ m (C * μ.real univ)
      (fun a => bounded_integral μ (fun b => hb (.separate a b)))).congr
    exact legal.mono fun a ha => integral_congr_ae (legal.mono fun b h => eq (.separate a b) ⟨ha,h⟩)
  · have m : Measurable (fun a => cdf D (choiceAddress D H.skeleton a).2 * G (.same a)) :=
      ((measurable_cdf D).comp (measurable_choiceAddress D H.skeleton).snd).mul mG.same
    have bound (a : V) : |cdf D (choiceAddress D H.skeleton a).2 * G (.same a)| ≤ C := by
      have hc : 0 ≤ cdf D (choiceAddress D H.skeleton a).2 := Paper.parisiCDF_nonneg _ _
      rw [abs_mul, abs_of_nonneg hc]
      exact (mul_le_mul_of_nonneg_right (Paper.parisiCDF_le_one _ _) (abs_nonneg _)).trans
        (by simpa only [one_mul] using hb (.same a))
    exact (integrable_bounded μ m C bound).congr
      (legal.mono fun a ha => congrArg (cdf D (choiceAddress D H.skeleton a).2 * ·) (eq (.same a) ha))
  · exact branch.mono fun a ha => (integrable_const (μ := ν a) (0 : ℝ)).congr ha.symm
  · apply (integrable_const (μ := μ) (0 : ℝ)).congr
    exact branch.mono fun a ha => by
      change 0 = ∫ w, F (.branch a w) ∂ν a
      rw [integral_congr_ae ha, integral_zero]

private theorem within_integrable_of_chart {D : Trial} {k : ℕ} {H : HistoryTree k} (hk : 0 < k)
    {ι : Type*} (p : ι → Fin k) (A : AddressedSource D H) (hA : CanonicalAppendGeometry A)
    {F : WithinMove H.vertices k → ℝ}
    (hf : AppendTestMeasurable (I := Unit) (fun _ => p) (fun _ => A) (fun _ => F))
    (zero : ∀ a w, legalWithinMove D H (.branch a w) → F (.branch a w) = 0)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ u, |F u| ≤ C) :
    WithinMoveIntegrable D H F := by
  let T : HistoryChart (fun _ : Unit => H) (fun _ => p) := HistoryChart.const H p
  let G := T.current D (fun _ => F) ()
  have meas := (borel_current T (fun _ => A) (fun _ => hA)
    (F := fun _ => F) hf).slice (fun _ => rfl) ()
  refine within_integrable_of_borel hk meas ?_ zero C ?_
  · intro u hu
    have h := current_congr T (fun _ => zero) () u hu
    have rank (x : AddressChoice H.vertices) : (T.rel ()).rankEquiv x = x := by
      cases x <;> rfl
    have move : T.move () u = u := by
      have spin (i : Fin k) : (T.rel ()).spin i = i := rfl
      change u.mapNamesV6 (T.rel ()).spin (T.rel ()).rankEquiv = u
      cases u <;> simp only [WithinMove.mapNamesV6, rank, spin]
    exact h.trans (congrArg F move)
  · intro u
    cases u <;> simp only [HistoryChart.current]
    · exact hb _
    · split_ifs
      · exact hb _
      · simpa only [abs_zero] using hC
    · split_ifs
      · exact hb _
      · simpa only [abs_zero] using hC
    · split_ifs
      · exact hb _
      · simpa only [abs_zero] using hC
    · simpa only [abs_zero] using hC

private def pairNames {k : ℕ} (a b : Fin k) (side : Bool) : Fin k := if side then b else a

private def triplePairs : Fin 3 → ((Bool ⊕ Bool) ⊕ Bool) × ((Bool ⊕ Bool) ⊕ Bool)
  | 0 => (.inl (.inl false), .inl (.inl true))
  | 1 => (.inl (.inr false), .inl (.inr true))
  | _ => (.inr false, .inr true)

private theorem selected_chart {I : Type} [MeasurableSpace I] {D : Trial} (hρ : 0 < D.ρ)
    (matched : MatchLabelledAncestorLevelsStatement) {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (r s : Level) (B : Finset (Fin 3)) (u : I → A.FirstChoice) :
    AppendTestMeasurable (fun x => addedNames ((u x).apply A.first) (pairNames a b))
      (fun x => A.second (u x)) (fun x => selectedMoment A a b r s B (u x)) := by
  intro J _ g _ v C
  have hr := chart_tag C (.inl (.inr false)) (.inl (.inr true)) r
  have hs := chart_tag C (.inr false) (.inr true) s
  have mask : MeasurableSet {x | selectedTags A r s (u (g x)) (v x)} := hr.inter hs
  have hm := chart_moment C hρ matched triplePairs B
  have moment : Measurable (fun x => scalarPairMoment D (A.summand (u (g x)) (v x)) a b B) := by
    convert hm using 1
    funext x
    let U := (u (g x)).apply A.first
    let V := (v x).apply (A.second (u (g x)))
    let p := addedNames V (addedNames U (pairNames a b))
    let X := A.summand (u (g x)) (v x)
    have h : X.pair a b = fun d => (p (triplePairs d).1,p (triplePairs d).2) := by
      funext d
      fin_cases d <;> rfl
    exact congrArg (fun z => spinMoment D V.after.original z B) h
  exact Measurable.ite mask moment measurable_const

private theorem selected_branch {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (r s : Level) (B : Finset (Fin 3)) (u : A.FirstChoice)
    (z : AddressChoice (u.apply A.first).after.vertices) (w : ℝ)
    (h : legalWithinMove D (u.apply A.first).after (.branch z w)) :
    selectedMoment A a b r s B u (.branch z w) = 0 := by
  apply ite_eq_right
  intro tag
  exact branch_no_tag (A.secondGeometry u) h s tag.2

private theorem firstWeight_chart {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (r : Level) :
    AppendTestMeasurable (I := Unit) (fun _ => pairNames a b) (fun _ => A.first)
      (fun _ => firstTagWeight A r) := by
  intro J _ g _ v C
  exact Measurable.ite (chart_tag C (.inr false) (.inr true) r) measurable_const measurable_const

private theorem firstWeight_branch {D : Trial} {k : ℕ} (A : ConnectedAppends D k) (r : Level)
    (z : AddressChoice A.base.vertices) (w : ℝ)
    (h : legalWithinMove D A.base (.branch z w)) :
    firstTagWeight A r (.branch z w) = 0 :=
  ite_eq_right (branch_no_tag A.firstGeometry h r)

private theorem selected_bound {D : Trial} (rows : RowKernelStatement) (hρ : 0 < D.ρ)
    {k : ℕ} (A : ConnectedAppends D k) (a b : Fin k) (r s : Level) (B : Finset (Fin 3))
    (u : A.FirstChoice) (v : A.SecondChoice u) :
    |selectedMoment A a b r s B u v| ≤ 1 := by
  unfold selectedMoment
  split_ifs
  · exact spinMoment_bound rows hρ _ _ _
  · simp

private theorem outer_chart {D : Trial} (hρ : 0 < D.ρ) (matched : MatchLabelledAncestorLevelsStatement)
    {k : ℕ} (A : ConnectedAppends D k) (a b : Fin k) (r s : Level) (B : Finset (Fin 3)) :
    AppendTestMeasurable (I := Unit) (fun _ => pairNames a b) (fun _ => A.first)
      (fun _ u => withinMoveIntegral (D := D) (u.apply A.first).after
        (selectedMoment A a b r s B u)) := by
  intro J _ g _ u C
  have h := borel_current C (fun x => A.second (u x)) (fun x => A.secondGeometry (u x))
    (F := fun x => selectedMoment A a b r s B (u x)) (selected_chart hρ matched A a b r s B u)
  exact chart_actual_integral C (fun x => Nat.zero_lt_of_lt ((u x).apply A.first).first.isLt) h
    (fun x => selected_branch A a b r s B (u x))

private theorem outer_branch {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (r s : Level) (B : Finset (Fin 3))
    (z : AddressChoice A.base.vertices) (w : ℝ) (hu : legalWithinMove D A.base (.branch z w)) :
    withinMoveIntegral (D := D) ((WithinMove.branch z w).apply A.first).after
      (selectedMoment A a b r s B (.branch z w)) = 0 := by
  let u : A.FirstChoice := .branch z w
  let U := u.apply A.first
  have h : withinMoveIntegral (D := D) U.after (selectedMoment A a b r s B u) =
      withinMoveIntegral (D := D) U.after (fun _ => 0) := by
    apply withinMoveIntegral_congr_legal D U.after (Nat.zero_lt_of_lt U.first.isLt)
    intro v hv
    apply ite_eq_right
    intro tags
    exact branch_no_tag A.firstGeometry hu r ((first_tag_kept hv r).1 tags.1)
  exact h.trans (TaggedEarlierV3.withinMoveIntegral_zero U.after)

private def sectionBound (k : ℕ) : ℝ := 4 * (k+2 : ℝ)^2 + 2 * (k+2 : ℝ) + 1

private theorem outer_bound {D : Trial} (rows : RowKernelStatement) (hρ : 0 < D.ρ)
    {k : ℕ} (A : ConnectedAppends D k) (a b : Fin k) (r s : Level) (B : Finset (Fin 3))
    (u : A.FirstChoice) :
    |withinMoveIntegral (D := D) (u.apply A.first).after (selectedMoment A a b r s B u)| ≤
      sectionBound k := by
  let U := u.apply A.first
  let F := selectedMoment A a b r s B u
  have hb := selected_bound rows hρ A a b r s B u
  have bound := Marked.abs_rankedSourceEvaluation_le D U.after.skeleton
    (Nat.zero_lt_of_lt U.first.isLt) (withinMoveReadoutV6 F) 1 zero_le_one
    (fun i j => by
      change |if ne : i ≠ j then F (.oldPair i j ne) else 0| ≤ 1
      split_ifs
      · exact hb _
      · simp)
    (fun i z => hb _) (fun z t => hb _) (fun z => hb _) (fun z w => hb _) (fun _ => by simp [withinMoveReadoutV6])
  refine bound.trans ?_
  have arity : (U.arity : ℝ) ≤ k + 2 := by
    exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
  unfold sectionBound
  rw [mul_one]
  gcongr

private theorem packet_sections {D : Trial} (rows : RowKernelStatement) (hρ : 0 < D.ρ)
    (matched : MatchLabelledAncestorLevelsStatement) {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (r s : Level) :
    (∀ u, legalWithinMove D A.base u → let H := (u.apply A.first).after
      WithinMoveIntegrable D H (selectedMoment A a b r s {2} u) ∧
      WithinMoveIntegrable D H (selectedMoment A a b r s {1, 2} u) ∧
      WithinMoveIntegrable D H (selectedMoment A a b r s {0, 2} u) ∧
      WithinMoveIntegrable D H (selectedMoment A a b r s {0, 1, 2} u)) ∧
    WithinMoveIntegrable D A.base (fun u =>
      withinMoveIntegral (D := D) (u.apply A.first).after (selectedMoment A a b r s {0, 1, 2} u)) ∧
    WithinMoveIntegrable D A.base (firstTagWeight A r) := by
  have hk : 0 < k := Nat.zero_lt_of_lt a.isLt
  refine ⟨?_,?_,?_⟩
  · intro u _
    let U := u.apply A.first
    have one (B : Finset (Fin 3)) : WithinMoveIntegrable D U.after (selectedMoment A a b r s B u) :=
      within_integrable_of_chart (Nat.zero_lt_of_lt U.first.isLt)
        (addedNames U (pairNames a b)) (A.second u) (A.secondGeometry u)
        (selected_chart hρ matched A a b r s B (fun _ : Unit => u))
        (selected_branch A a b r s B u) 1 zero_le_one (selected_bound rows hρ A a b r s B u)
    exact ⟨one _,one _,one _,one _⟩
  · exact within_integrable_of_chart hk (pairNames a b) A.first A.firstGeometry
      (outer_chart hρ matched A a b r s _) (outer_branch A a b r s _)
      (sectionBound k) (by unfold sectionBound; positivity) (outer_bound rows hρ A a b r s _)
  · apply within_integrable_of_chart hk (pairNames a b) A.first A.firstGeometry
      (firstWeight_chart A a b r) (firstWeight_branch A r) 1 zero_le_one
    intro u
    dsimp only [firstTagWeight]
    split_ifs <;> simp

public theorem main : SKUpper.RowKernelStatement → SKUpper.OldObservationLawStatement →
    SKUpper.MatchLabelledAncestorLevelsStatement → SKUpper.TaggedDisconnectedV3.MaskedSectionsV3Statement := by
  intro rows _old matched D K t ht hD p hp
  have hρ := sectionFive_pos hD ht
  refine ⟨fun A => packet_sections rows hρ matched A.val 0 1 p p, ?_⟩
  intro q hq hqp A r s hr hs
  exact packet_sections rows hρ matched A.val 0 1 r s

end SKUpper.W.K_III_6_tagged_masked_sections_V3_7ce1b60fd66f
