module
public import SKUpper.Marked.SubdivisionAncestry
public import SKUpper.Marked.GenealogyRanks
public import SKUpper.Joint.ContractedMeets

@[expose] public section
noncomputable section

open MeasureTheory Set

set_option maxHeartbeats 900000

namespace SKUpper.Marked.FiveScore

private theorem ancestryLevel_le {v k : ℕ} (T : MarkedSkeleton v k) {a b : Fin (v + 1)}
    (h : onAncestry T a b) : T.level a ≤ T.level b := by
  obtain ⟨n, hbound, hn⟩ := h
  rw [← hn]
  clear hbound hn
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change T.level (T.parent (ascend T b n)) ≤ T.level b
    by_cases hroot : ascend T b n = 0
    · simpa only [hroot, T.rootParent] using ih
    · exact (T.parentEarlier _ hroot).2.le.trans ih

private theorem ancestryLevel_lt {v k : ℕ} (T : MarkedSkeleton v k) {a b : Fin (v + 1)}
    (h : onAncestry T a b) (hne : a ≠ b) : T.level a < T.level b := by
  have hb : b ≠ 0 := by
    intro e
    subst b
    obtain ⟨n, _, hn⟩ := h
    exact hne (hn.symm.trans (T.ascend_eq_root 0 n (by simp)))
  exact (ancestryLevel_le T (Subdivision.ancestry_parent_of_ne T h hne)).trans_lt
    (T.parentEarlier b hb).2

private theorem ancestorsComparable {v k : ℕ} (T : MarkedSkeleton v k) {a b w : Fin (v + 1)}
    (ha : onAncestry T a w) (hb : onAncestry T b w) :
    onAncestry T a b ∨ onAncestry T b a := by
  obtain ⟨u, _, hu⟩ := ha
  obtain ⟨n, _, hn⟩ := hb
  rcases le_total u n with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    right
    rw [Subdivision.ascend_add, hu] at hn
    exact Subdivision.ancestry_of_iterate T hn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    left
    rw [Subdivision.ascend_add, hn] at hu
    exact Subdivision.ancestry_of_iterate T hu

private def vertexAddress {v k : ℕ} (T : MarkedSkeleton v k) (a : Fin (v + 1)) : TreeAddress v :=
  (a, T.level a)

private def commonLevels {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v + 1)) : Set ℝ :=
  {r | ∃ i, onAncestry T i a ∧ onAncestry T i b ∧ r = (T.level i : ℝ)}

private theorem commonLevels_nonempty {v k : ℕ} (T : MarkedSkeleton v k)
    (a b : Fin (v + 1)) : (commonLevels T a b).Nonempty :=
  ⟨T.level 0, 0, Subdivision.ancestry_root T a, Subdivision.ancestry_root T b, rfl⟩

private theorem commonLevels_upperBound {v k : ℕ} (T : MarkedSkeleton v k)
    (a b : Fin (v + 1)) : BddAbove (commonLevels T a b) := by
  refine ⟨1, ?_⟩
  rintro r ⟨i, _, _, rfl⟩
  exact (T.level i).property.2

private theorem commonLevels_swap {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v + 1)) :
    commonLevels T a b = commonLevels T b a := by
  ext r
  change (∃ i, onAncestry T i a ∧ onAncestry T i b ∧ r = (T.level i : ℝ)) ↔ _
  constructor <;> rintro ⟨i, hi, hj, hr⟩ <;> exact ⟨i, hj, hi, hr⟩

private theorem commonSup_eq_of_ancestry {v k : ℕ} (T : MarkedSkeleton v k)
    {a b : Fin (v + 1)} (h : onAncestry T a b) :
    sSup (commonLevels T a b) = (T.level a : ℝ) := by
  have hmem : (T.level a : ℝ) ∈ commonLevels T a b := ⟨a, Subdivision.ancestry_refl T _, h, rfl⟩
  apply le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup (commonLevels_upperBound T a b) hmem)
  rintro r ⟨i, hi, _, rfl⟩
  exact ancestryLevel_le T hi

private theorem vertexMeet_eq_commonSup {v k : ℕ} (T : MarkedSkeleton v k)
    (a b : Fin (v + 1)) :
    addressMeet T (vertexAddress T a) (vertexAddress T b) =
      projIcc 0 1 (by norm_num) (sSup (commonLevels T a b)) := by
  by_cases e : a = b
  · subst b
    rw [commonSup_eq_of_ancestry T (Subdivision.ancestry_refl T a),
      projIcc_of_mem _ (T.level a).property]
    simp [addressMeet, vertexAddress]
  by_cases h : onAncestry T a b
  · rw [commonSup_eq_of_ancestry T h, projIcc_of_mem _ (T.level a).property]
    simp [addressMeet, vertexAddress, e, h]
  by_cases g : onAncestry T b a
  · rw [commonLevels_swap T a b, commonSup_eq_of_ancestry T g, projIcc_of_mem _ (T.level b).property]
    simp [addressMeet, vertexAddress, e, h, g]
  simp [addressMeet, vertexAddress, e, h, g, commonLevels]

private theorem vertexMeet_swap {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v + 1)) :
    addressMeet T (vertexAddress T a) (vertexAddress T b) =
      addressMeet T (vertexAddress T b) (vertexAddress T a) := by
  rw [vertexMeet_eq_commonSup, vertexMeet_eq_commonSup, commonLevels_swap]

private theorem vertexMeet_parent_left {v k : ℕ} (T : MarkedSkeleton v k) {a b : Fin (v + 1)}
    (h : ¬ onAncestry T a b) :
    addressMeet T (vertexAddress T a) (vertexAddress T b) =
      addressMeet T (vertexAddress T (T.parent a)) (vertexAddress T b) := by
  have eq : commonLevels T a b = commonLevels T (T.parent a) b := by
    ext r
    constructor
    · rintro ⟨i, hi, hj, hr⟩
      have ne : i ≠ a := fun e => h (e ▸ hj)
      exact ⟨i, Subdivision.ancestry_parent_of_ne T hi ne, hj, hr⟩
    · rintro ⟨i, hi, hj, hr⟩
      exact ⟨i, Subdivision.ancestry_trans T hi (Subdivision.ancestry_parent T a), hj, hr⟩
  rw [vertexMeet_eq_commonSup, vertexMeet_eq_commonSup, eq]

private theorem vertexMeet_parent_right {v k : ℕ} (T : MarkedSkeleton v k) {a b : Fin (v + 1)}
    (h : ¬ onAncestry T b a) :
    addressMeet T (vertexAddress T a) (vertexAddress T b) =
      addressMeet T (vertexAddress T a) (vertexAddress T (T.parent b)) := by
  rw [vertexMeet_swap T a b, vertexMeet_parent_left T h, vertexMeet_swap T (T.parent b) a]

theorem measurable_addressMeetV4 {v k : ℕ} (T : MarkedSkeleton v k) :
    Measurable (Function.uncurry (addressMeet T)) := by
  classical
  let index := fun z : TreeAddress v × TreeAddress v => (z.1.1, z.2.1)
  have hIndex : Measurable index := measurable_fst.fst.prodMk measurable_snd.fst
  have hAB : MeasurableSet {z : TreeAddress v × TreeAddress v | onAncestry T z.1.1 z.2.1} :=
    hIndex (show MeasurableSet {p : Fin (v + 1) × Fin (v + 1) | onAncestry T p.1 p.2} from
      (Set.toFinite _).countable.measurableSet)
  have hBA : MeasurableSet {z : TreeAddress v × TreeAddress v | onAncestry T z.2.1 z.1.1} :=
    hIndex (show MeasurableSet {p : Fin (v + 1) × Fin (v + 1) | onAncestry T p.2 p.1} from
      (Set.toFinite _).countable.measurableSet)
  have hOther : Measurable (fun z : TreeAddress v × TreeAddress v =>
      projIcc 0 1 (by norm_num) (sSup (commonLevels T z.1.1 z.2.1))) :=
    (measurable_of_finite (fun p : Fin (v + 1) × Fin (v + 1) =>
      projIcc 0 1 (by norm_num) (sSup (commonLevels T p.1 p.2)))).comp hIndex
  exact Measurable.ite (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst)
    (measurable_fst.snd.min measurable_snd.snd)
    (Measurable.ite hAB measurable_fst.snd (Measurable.ite hBA measurable_snd.snd hOther))

private theorem terminal_not_ancestor {v k : ℕ} (T : MarkedSkeleton v k)
    {a b : Fin (v + 1)} (ha : T.level a = 1) (hne : a ≠ b) :
    ¬ onAncestry T a b := by
  intro h
  have lt := ancestryLevel_lt T h hne
  rw [ha] at lt
  exact ((T.level b).property.2.not_gt) lt

private theorem legal_choice_on_path {v k : ℕ} (T : MarkedSkeleton v k) (q : Level)
    (w : Fin (v + 1)) (hq : q ≤ T.level w) :
    ∃ b : TreeAddress v, legalAddress T b ∧ onAncestry T b.1 w ∧ b.2 = q := by
  have aux (n : ℕ) : ∀ u : Fin (v + 1), u.val = n → q ≤ T.level u →
      ∃ b : TreeAddress v, legalAddress T b ∧ onAncestry T b.1 u ∧ b.2 = q := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hn hq
      obtain e | lt := eq_or_lt_of_le hq
      · exact ⟨(u,q), Or.inl e, Subdivision.ancestry_refl T u, rfl⟩
      have hu : u ≠ 0 := by
        intro hu
        subst u
        rw [T.rootLevel] at lt
        exact q.property.1.not_gt lt
      by_cases hparent : q ≤ T.level (T.parent u)
      · obtain ⟨b, hb, ha, e⟩ := ih (T.parent u).val (hn ▸ (T.parentEarlier u hu).1)
          (T.parent u) rfl hparent
        exact ⟨b, hb, Subdivision.ancestry_trans T ha (Subdivision.ancestry_parent T u), e⟩
      · exact ⟨(u,q), Or.inr ⟨lt_of_not_ge hparent, lt⟩,
          Subdivision.ancestry_refl T u, rfl⟩
  exact aux w.val w rfl hq

private theorem address_eq_vertex_on_path {v k : ℕ} (T : MarkedSkeleton v k)
    (b : TreeAddress v) {z w : Fin (v + 1)} (hb : legalAddress T b)
    (hbp : onAncestry T b.1 w) (hzp : onAncestry T z w) (ht : b.2 = T.level z) :
    b = vertexAddress T z := by
  by_cases e : b.1 = z
  · exact Prod.ext e ht
  have htLe : b.2 ≤ T.level b.1 := hb.elim Eq.le fun h => h.2.le
  rcases ancestorsComparable T hbp hzp with h | h
  · exact (not_lt_of_ge (ht ▸ htLe) (ancestryLevel_lt T h e)).elim
  · rcases hb with he | hb
    · exact ((ancestryLevel_lt T h (Ne.symm e)).ne (ht.symm.trans he)).elim
    · have := ancestryLevel_le T (Subdivision.ancestry_parent_of_ne T h (Ne.symm e))
      exact (not_lt_of_ge (ht ▸ this) hb.1).elim

private theorem meet_to_terminal_of_path {v k : ℕ} (T : MarkedSkeleton v k)
    (b : TreeAddress v) (w : Fin (v + 1)) (hb : onAncestry T b.1 w) :
    addressMeet T b (w, 1) = b.2 := by
  by_cases eq : b.1 = w
  · simp [addressMeet, eq, min_eq_left (show b.2 ≤ (1 : Level) from b.2.property.2)]
  · simp [addressMeet, eq, hb]

private theorem path_of_meet_to_terminal {v k : ℕ} (T : MarkedSkeleton v k)
    (b : TreeAddress v) (w : Fin (v + 1)) (hw : T.level w = 1)
    (hb : legalAddress T b) (hmeet : addressMeet T b (w, 1) = b.2) :
    onAncestry T b.1 w := by
  by_contra hn
  have he : b.1 ≠ w := fun e => hn (e ▸ Subdivision.ancestry_refl T b.1)
  have hr : b.1 ≠ 0 := fun e => hn (e.symm ▸ Subdivision.ancestry_root T w)
  have hrev := terminal_not_ancestor T hw he.symm
  have hp : T.level (T.parent b.1) < b.2 :=
    hb.elim (fun eq => eq ▸ (T.parentEarlier _ hr).2) (fun hh => hh.1)
  have hsup : sSup (commonLevels T b.1 w) ≤ (T.level (T.parent b.1) : ℝ) := by
    apply csSup_le (commonLevels_nonempty T b.1 w)
    rintro r ⟨i, hi, hj, rfl⟩
    have hi_ne : i ≠ b.1 := fun e => hn (e ▸ hj)
    exact ancestryLevel_le T (Subdivision.ancestry_parent_of_ne T hi hi_ne)
  have hm : addressMeet T b (w, 1) ≤ T.level (T.parent b.1) := by
    simp only [addressMeet, he, hn, hrev, ite_false]
    change projIcc 0 1 _ (sSup (commonLevels T b.1 w)) ≤ _
    exact (monotone_projIcc (by norm_num : (0 : ℝ) ≤ 1) hsup).trans_eq
      (projIcc_of_mem _ (T.level (T.parent b.1)).property)
  exact (hmeet ▸ hm).not_gt hp

private theorem keep_terminal_address {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (S : KeepsHistory H J) (i : Fin k) :
    S.point (H.skeleton.terminal i, 1) = (J.skeleton.terminal (S.spin i), 1) := by
  simpa only [H.skeleton.ends, S.terminals, J.skeleton.ends] using
    S.keep_vertex (H.skeleton.terminal i)

private theorem settledOutside_not_ancestor {k : ℕ} {H : HistoryTree k}
    (A : AddressedAppend H) {z : Fin (A.after.vertices + 1)} (outside : OutsideOld A z) (i : Fin k) :
    ¬ onAncestry A.after.skeleton z (A.after.skeleton.terminal (A.keep.spin i)) := by
  intro h
  let T := H.skeleton
  let J := A.after.skeleton
  let r := J.level z
  let old := T.terminal i
  let new := J.terminal (A.keep.spin i)
  have hr : r ≤ T.level old := by rw [T.ends]; exact r.property.2
  obtain ⟨b, hb, hPath, hTime⟩ := legal_choice_on_path T r old hr
  have ht : legalAddress T (old,1) := Or.inl (T.ends i).symm
  have newTime : (A.keep.point b).2 = r := (A.keep.same_time b hb).trans hTime
  have hMeet : addressMeet J (A.keep.point b) (new,1) = (A.keep.point b).2 := by
    rw [← keep_terminal_address A.keep i, A.keep.ancestry b (old,1) hb ht,
      meet_to_terminal_of_path T b old hPath, A.keep.same_time b hb]
  have hNew := path_of_meet_to_terminal J (A.keep.point b) new (J.ends _) (A.keep.legality b hb) hMeet
  exact outside b hb (address_eq_vertex_on_path J (A.keep.point b) (A.keep.legality b hb) hNew h newTime)

private theorem freshExit_meet_left {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {v : Fin (A.after.vertices+1)} {l : Fin A.arity} (fresh : FreshExit A v l)
    (w : Fin (A.after.vertices+1))
    (distinct : A.after.skeleton.level v ≠ 1 → A.after.skeleton.terminal l ≠ w) :
    let J := A.after.skeleton
    addressMeet J (vertexAddress J (J.terminal l)) (vertexAddress J w) =
      addressMeet J (vertexAddress J v) (vertexAddress J w) := by
  let J := A.after.skeleton
  change addressMeet J (vertexAddress J (J.terminal l)) (vertexAddress J w) =
      addressMeet J (vertexAddress J v) (vertexAddress J w)
  by_cases hi : J.level v = 1
  · have he : J.terminal l = v := by simpa [FreshExit, hi, J] using fresh.2
    rw [he]
  · obtain ⟨_, he, _⟩ : J.terminal l ≠ 0 ∧ J.parent (J.terminal l) = v ∧
        OutsideOld A (J.terminal l) := by simpa [hi, J] using fresh.2
    rw [vertexMeet_parent_left J (terminal_not_ancestor J (J.ends l) (distinct hi)), he]

private theorem freshExit_meet_right {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {v : Fin (A.after.vertices+1)} {l : Fin A.arity} (fresh : FreshExit A v l)
    (w : Fin (A.after.vertices+1))
    (distinct : A.after.skeleton.level v ≠ 1 → A.after.skeleton.terminal l ≠ w) :
    let J := A.after.skeleton
    addressMeet J (vertexAddress J w) (vertexAddress J (J.terminal l)) =
      addressMeet J (vertexAddress J w) (vertexAddress J v) := by
  dsimp only
  rw [vertexMeet_swap _ w, freshExit_meet_left A fresh w distinct, vertexMeet_swap _ v w]

private theorem freshTerminal_ne_old {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {v : Fin (A.after.vertices+1)} {l : Fin A.arity} (fresh : FreshExit A v l)
    (i : Fin k) (hv : A.after.skeleton.level v ≠ 1) :
    A.after.skeleton.terminal l ≠ A.after.skeleton.terminal (A.keep.spin i) := by
  intro e
  have h : A.after.skeleton.terminal l ≠ 0 ∧ A.after.skeleton.parent (A.after.skeleton.terminal l) = v ∧
      OutsideOld A (A.after.skeleton.terminal l) := by simpa [hv] using fresh.2
  apply settledOutside_not_ancestor A h.2.2 i
  rw [e]
  exact Subdivision.ancestry_refl _ _

private theorem twoFresh_vertexMeet {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {v w : Fin (A.after.vertices+1)} (f₁ : FreshExit A v A.first) (f₂ : FreshExit A w A.second)
    (hc : DistinctExitFields A v w) :
    let J := A.after.skeleton
    addressMeet J (vertexAddress J (J.terminal A.first)) (vertexAddress J (J.terminal A.second)) =
      addressMeet J (vertexAddress J v) (vertexAddress J w) := by
  dsimp only
  let J := A.after.skeleton
  by_cases eq : J.terminal A.first = J.terminal A.second
  · have hr := hc eq
    have hv : J.terminal A.first = v := by simpa [J, hr.2] using f₁.2
    have hw : J.terminal A.second = w := eq.symm.trans (hv.trans hr.1)
    rw [hv, hw]
  · rw [freshExit_meet_left A f₁ _ (fun _ => eq)]
    apply freshExit_meet_right A f₂
    intro _ hw
    have hv : J.level v = 1 := hw ▸ J.ends A.second
    have e₁ : J.terminal A.first = v := by simpa [J, hv] using f₁.2
    exact eq (e₁.trans hw.symm)

private theorem vertexMeet_old_left_at_location {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (i : Fin k) {b : TreeAddress H.vertices} {v : Fin (A.after.vertices+1)}
    (hb : legalAddress H.skeleton b) (located : Located A b v) :
    let J := A.after.skeleton
    addressMeet J (vertexAddress J (J.terminal (A.keep.spin i))) (vertexAddress J v) =
      addressMeet H.skeleton (H.skeleton.terminal i, 1) b := by
  dsimp only
  have ho : legalAddress H.skeleton (H.skeleton.terminal i,1) := Or.inl (H.skeleton.ends i).symm
  have he : A.keep.point (H.skeleton.terminal i,1) =
      vertexAddress A.after.skeleton (A.after.skeleton.terminal (A.keep.spin i)) := by
    simpa only [vertexAddress, A.after.skeleton.ends] using keep_terminal_address A.keep i
  rw [← he, ← show A.keep.point b = vertexAddress A.after.skeleton v from located]
  exact A.keep.ancestry _ _ ho hb

private theorem vertexMeet_old_right_at_location {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (i : Fin k) {b : TreeAddress H.vertices} {v : Fin (A.after.vertices+1)}
    (hb : legalAddress H.skeleton b) (located : Located A b v) :
    let J := A.after.skeleton
    addressMeet J (vertexAddress J v) (vertexAddress J (J.terminal (A.keep.spin i))) =
      addressMeet H.skeleton b (H.skeleton.terminal i, 1) := by
  dsimp only
  have ho : legalAddress H.skeleton (H.skeleton.terminal i,1) := Or.inl (H.skeleton.ends i).symm
  have he : A.keep.point (H.skeleton.terminal i,1) =
      vertexAddress A.after.skeleton (A.after.skeleton.terminal (A.keep.spin i)) := by
    simpa only [vertexAddress, A.after.skeleton.ends] using keep_terminal_address A.keep i
  rw [← he, ← show A.keep.point b = vertexAddress A.after.skeleton v from located]
  exact A.keep.ancestry _ _ hb ho

private theorem vertexMeet_old_pair {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H) (i j : Fin k) :
    let J := A.after.skeleton
    addressMeet J (vertexAddress J (J.terminal (A.keep.spin i)))
      (vertexAddress J (J.terminal (A.keep.spin j))) =
      addressMeet H.skeleton (H.skeleton.terminal i, 1) (H.skeleton.terminal j, 1) := by
  dsimp only
  have loc : Located A (H.skeleton.terminal j, 1) (A.after.skeleton.terminal (A.keep.spin j)) := by
    simpa only [Located, A.after.skeleton.ends] using keep_terminal_address A.keep j
  exact vertexMeet_old_left_at_location A i (Or.inl (H.skeleton.ends j).symm) loc

private theorem nativeMeet_eq_vertexMeet {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    meetLevel H.original.level (H.original.labels i) (H.original.labels j) =
      addressMeet H.skeleton (vertexAddress H.skeleton (H.skeleton.terminal i))
        (vertexAddress H.skeleton (H.skeleton.terminal j)) := by
  simpa only [vertexAddress, H.skeleton.ends] using
    sameOriginalTerminal_of_contraction _ _ H.skeleton H.original ⟨H.contraction⟩ i j

end SKUpper.Marked.FiveScore
