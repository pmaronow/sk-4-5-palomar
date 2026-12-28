module
public import SKUpper.Statements.III.ClassifySignedTermsParts
public import SKUpper.Marked.ComparisonJetMass
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

@[expose] public section
noncomputable section
open Set FourPapersCommon MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SKUpper

theorem firstCrossingRanks {D : Trial} {k : ℕ} {A : ConnectedAppends D k} (p q : Level)
    (u : A.FirstChoice) :
    isCrossing D p q u.creationRanks ↔
      match u with
      | .oldPair _ _ _ => False
      | .oldFresh _ b | .same b => isCrossing D p q (choiceRanks b)
      | .separate b c => isCrossing D p q (choiceRanks b) ∨ isCrossing D p q (choiceRanks c)
      | .branch b w => isCrossing D p q (choiceRanks b) ∨ freeQuantile D w ∈ Icc q p := by
  cases u <;> simp [WithinMove.creationRanks, isCrossing, or_and_right, exists_or]

def legalMove {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (u : WithinMove v k) : Prop :=
  match u with
  | .oldPair _ _ _ => True
  | .oldFresh _ b | .same b => legalChoice D T b
  | .separate b c => legalChoice D T b ∧ legalChoice D T c
  | .branch b w => legalChoice D T b ∧ w ∈ Ioo 0 (1 - D.s) ∧
      (choiceAddress D T b).2 < freeQuantile D w

theorem testedVertex_level {k : ℕ} (H : HistoryTree k) (ab : Fin k × Fin k) :
    H.skeleton.level (H.testedVertex ab) = pairMeet H.original ab := by
  rcases ab with ⟨a,b⟩
  exact (congrArg Prod.snd (commonPoint_endpoint H a b)).symm.trans (commonPoint_time H a b)

theorem sameOriginalTerminal_of_contraction : SameOriginalTerminalStatement := by
  intro v k T G h i j
  obtain ⟨C⟩ := h
  let H : HistoryTree k := ⟨G, v, T, C, Fin.val, Fin.val_injective, 0, [], by simp,
    by simp, by simp⟩
  have hi := (commonPoint_ancestry H i j).1
  have hj := (commonPoint_ancestry H i j).2
  have hpoint := commonPoint_time H i j
  have hit : T.level (T.terminal i) = 1 := T.ends i
  have hjt : T.level (T.terminal j) = 1 := T.ends j
  change (pairMeet G (i,j)) = addressMeet T (T.terminal i, 1) (T.terminal j, 1)
  by_cases he : T.terminal i = T.terminal j
  · simp only [addressMeet, he, ite_true, min_self]
    exact hpoint ▸ le_antisymm (show (commonPoint H i j).2 ≤ 1 from (commonPoint H i j).2.property.2)
      (hit ▸ commonPoint_max H (anc_refl T (T.terminal i)) (he ▸ anc_refl T (T.terminal i)))
  have hn₁ : ¬ onAncestry T (T.terminal i) (T.terminal j) := fun h => by
    have := anc_lt T h he
    simp only [hit, hjt, lt_self_iff_false] at this
  have hn₂ : ¬ onAncestry T (T.terminal j) (T.terminal i) := fun h => by
    have := anc_lt T h (Ne.symm he)
    simp only [hit, hjt, lt_self_iff_false] at this
  apply Subtype.ext
  rw [← hpoint, meet_incomparable T _ _ hn₁ hn₂]
  have hl := congrArg Prod.snd (commonPoint_endpoint H i j)
  change (commonPoint H i j).2 = T.level (commonPoint H i j).1 at hl
  exact le_antisymm
    (le_csSup (common_bdd T _ _) ⟨(commonPoint H i j).1, hi, hj, congrArg Subtype.val hl⟩)
    (csSup_le (common_nonempty T _ _) (by rintro _ ⟨m, hm₁, hm₂, rfl⟩; exact commonPoint_max H hm₁ hm₂))

private theorem pairMeet_keep {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (a b : Fin k) :
    pairMeet B.after.original (B.keep.spin a, B.keep.spin b) = pairMeet H.original (a,b) := by
  have hkeep (i : Fin k) : B.keep.point (H.skeleton.terminal i, 1) =
      (B.after.skeleton.terminal (B.keep.spin i), 1) := by
    calc
      _ = B.keep.point (H.skeleton.terminal i, H.skeleton.level (H.skeleton.terminal i)) := by
        rw [H.skeleton.ends]
      _ = _ := by rw [B.keep.keep_vertex, B.keep.terminals, B.after.skeleton.ends]
  rw [show pairMeet B.after.original (B.keep.spin a, B.keep.spin b) = _ from
      sameOriginalTerminal_of_contraction _ _ _ _ ⟨B.after.contraction⟩ _ _,
    show pairMeet H.original (a,b) = _ from sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ _ _,
    ← hkeep a, ← hkeep b]
  exact B.keep.ancestry _ _ (Or.inl (H.skeleton.ends a).symm) (Or.inl (H.skeleton.ends b).symm)

theorem protectedAppend_pairMeet {D : Trial} {p q : Level} (A : protectedAppendsChoice D p q)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u) :
    let X := A.val.summand u v
    pairMeet X.history.original (X.original 2, X.original 3) = q := by
  obtain ⟨h, hbase⟩ := A.property.1
  change pairMeet (v.apply (A.val.second u)).after.original
    ((v.apply (A.val.second u)).keep.spin ((u.apply A.val.first).keep.spin 2),
     (v.apply (A.val.second u)).keep.spin ((u.apply A.val.first).keep.spin 3)) = q
  rw [pairMeet_keep, pairMeet_keep, hbase]
  rfl

private theorem newChoiceMark_rank_level {D : Trial} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {name : ℕ} {i : Fin (B.after.vertices+1)} {b : AddressChoice H.vertices}
    (hL : Located B (choiceAddress D H.skeleton b) i) (hb : legalChoice D H.skeleton b)
    {m : HistoryMark B.after.vertices} {w : ℝ}
    (hm : m ∈ newChoiceMark name i b) (hw : m.rank = some w) :
    w ∈ choiceRanks b ∧ B.after.skeleton.level m.vertex = freeQuantile D w := by
  rcases b with j | ⟨j,r⟩
  · simp [newChoiceMark] at hm
  · simp only [newChoiceMark, List.mem_singleton] at hm
    subst m
    change some r = some w at hw
    cases Option.some.inj hw
    refine ⟨by simp [choiceRanks], ?_⟩
    have ht := B.keep.same_time _ hb.2
    change B.keep.point (j, freeQuantile D w) = (i, B.after.skeleton.level i) at hL
    rw [hL] at ht
    exact ht

private theorem appendMarks_rank_level {D : Trial} {k : ℕ} {H : HistoryTree k} {B : AddressedAppend H}
    {extra : List (HistoryMark B.after.vertices)} {L : List ℝ} (hB : AppendMarks B extra)
    (hextra : ∀ m ∈ extra, ∀ w, m.rank = some w →
      w ∈ L ∧ B.after.skeleton.level m.vertex = freeQuantile D w)
    {m : HistoryMark B.after.vertices} {w : ℝ} (hm : m ∈ B.after.marks) (hw : m.rank = some w) :
    (∃ n ∈ H.marks, n.rank = some w ∧ B.after.skeleton.level m.vertex = H.skeleton.level n.vertex) ∨
      (w ∈ L ∧ B.after.skeleton.level m.vertex = freeQuantile D w) := by
  rw [hB.2, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
    exact Or.inl ⟨n, hn, hw, keep_level B n.vertex⟩
  · exact Or.inr (hextra m hm w hw)

private theorem append_rank_level_mem {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (hu : legalMove D H.skeleton u)
    {m : HistoryMark (u.apply A).after.vertices} {w : ℝ}
    (hm : m ∈ (u.apply A).after.marks) (hw : m.rank = some w) :
    (∃ n ∈ H.marks, n.rank = some w ∧ (u.apply A).after.skeleton.level m.vertex = H.skeleton.level n.vertex) ∨
      (w ∈ u.creationRanks ∧ (u.apply A).after.skeleton.level m.vertex = freeQuantile D w) := by
  cases u with
  | oldPair a b hab =>
    exact appendMarks_rank_level (hA.1 a b hab).2.2.2 (by simp) hm hw
  | oldFresh a b =>
    obtain ⟨i, hi, _, _, _, h⟩ := hA.2.1 a b hu
    exact appendMarks_rank_level h (fun _ hj _ hq => newChoiceMark_rank_level hi hu hj hq) hm hw
  | separate b c =>
    obtain ⟨i, j, hi, hj, _, _, _, _, h⟩ := hA.2.2.1 b c hu.1 hu.2
    refine appendMarks_rank_level h (fun n hn r hr => ?_) hm hw
    rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨hx, ht⟩ := newChoiceMark_rank_level hi hu.1 hn hr
      exact ⟨List.mem_append.2 (Or.inl hx), ht⟩
    · obtain ⟨hx, ht⟩ := newChoiceMark_rank_level hj hu.2 hn hr
      exact ⟨List.mem_append.2 (Or.inr hx), ht⟩
  | same b =>
    obtain ⟨i, hi, _, _, _, _, h⟩ := hA.2.2.2.1 b hu
    exact appendMarks_rank_level h (fun _ hj _ hq => newChoiceMark_rank_level hi hu hj hq) hm hw
  | branch b r =>
    obtain ⟨i, j, hi, _, hj, _, _, _, _, _, _, h⟩ := hA.2.2.2.2.1 b r hu.1 hu.2.1 hu.2.2
    refine appendMarks_rank_level h (fun n hn x hx => ?_) hm hw
    rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨hm, ht⟩ := newChoiceMark_rank_level hi hu.1 hn hx
      exact ⟨List.mem_append.2 (Or.inl hm), ht⟩
    · simp only [List.mem_singleton] at hn
      subst n
      change some r = some x at hx
      cases Option.some.inj hx
      exact ⟨List.mem_append.2 (Or.inr (by simp)), hj⟩

private theorem testedOrigin_mark {k : ℕ} {H : HistoryTree k} {ab : Fin k × Fin k}
    {label : ℕ} {w : ℝ} (h : H.testedOrigin ab = .drawn label w) :
    ∃ m ∈ H.marks, m.name = label ∧ m.rank = some w ∧ m.vertex = H.testedVertex ab := by
  cases hm : H.marks.find? (fun m => decide (m.vertex = H.testedVertex ab)) with
  | none => simp [HistoryTree.testedOrigin, hm] at h
  | some m =>
    have hv := List.find?_some hm
    refine ⟨m, List.mem_of_find?_eq_some hm, ?_, ?_, of_decide_eq_true hv⟩
    all_goals cases hr : m.rank with
    | none => by_cases h₀ : m.name = 0 <;> simp [HistoryTree.testedOrigin, hm, hr, h₀] at h
    | some r =>
      have he : m.name = label ∧ r = w := by
        simpa [HistoryTree.testedOrigin, hm, hr] using h
      first | exact he.1 | simp [he.2]

theorem protectedAppend_reusedRank {D : Trial} {p q : Level} (A : protectedAppendsChoice D p q)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : legalMove D A.val.base.skeleton u)
    (hv : legalMove D (u.apply A.val.first).after.skeleton v)
    (h : let X := A.val.summand u v
      repeatedCreation (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)) :
    let X := A.val.summand u v
    ∃ w ∈ u.creationRanks ++ v.creationRanks,
      pairMeet X.history.original X.first = freeQuantile D w ∧
      pairMeet X.history.original X.second = freeQuantile D w := by
  let X := A.val.summand u v
  change repeatedCreation (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) at h
  cases h₁ : X.history.testedOrigin X.first <;>
    cases h₂ : X.history.testedOrigin X.second <;> simp [h₁, h₂, repeatedCreation] at h
  rename_i a w b r
  obtain ⟨m, hm, hma, hmw, hmv⟩ := testedOrigin_mark h₁
  obtain ⟨n, hn, hnb, _, hnv⟩ := testedOrigin_mark h₂
  have hmn := X.history.marksNamed m hm n hn (hma.trans (h.trans hnb.symm))
  have hmark₁ : pairMeet X.history.original X.first = X.history.skeleton.level m.vertex := by
    rw [hmv, testedVertex_level]
  have hmark₂ : pairMeet X.history.original X.second = X.history.skeleton.level m.vertex := by
    rw [hmn, hnv, testedVertex_level]
  suffices hw : w ∈ u.creationRanks ++ v.creationRanks ∧
      X.history.skeleton.level m.vertex = freeQuantile D w by
    exact ⟨w, hw.1, hmark₁.trans hw.2, hmark₂.trans hw.2⟩
  rcases append_rank_level_mem (A.val.secondGeometry u) v hv hm hmw with ⟨m', hm', hr, hl⟩ | ⟨hw, hl⟩
  · rcases append_rank_level_mem A.val.firstGeometry u hu hm' hr with ⟨o, ho, hr', _⟩ | ⟨hw, hl'⟩
    · have hn := A.val.base.marksBelow o ho
      rw [A.property.2.2.2] at hn
      have hn' : o.name = 0 ∨ o.name = 1 := by omega
      obtain ⟨a, ha, haName, haRank, _⟩ := A.property.2.1
      obtain ⟨b, hb, hbName, hbRank, _⟩ := A.property.2.2.1
      rcases hn' with h₀ | h₁
      · rw [A.val.base.marksNamed o ho a ha (h₀.trans haName.symm), haRank] at hr'
        cases hr'
      · rw [A.val.base.marksNamed o ho b hb (h₁.trans hbName.symm), hbRank] at hr'
        cases hr'
    · exact ⟨List.mem_append.2 (Or.inl hw), hl.trans hl'⟩
  · exact ⟨List.mem_append.2 (Or.inr hw), hl⟩

def rankPay {v : ℕ} (g : ℝ → ℝ) : AddressChoice v → ℝ
  | .inl _ => 0
  | .inr (_,w) => g w

theorem measurable_rankPay {v : ℕ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (rankPay (v := v) g) :=
  measurable_fun_sum measurable_const (hg.comp measurable_snd)

private theorem terminalAbove {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v + 1)) :
    ∃ a, onAncestry T i (T.terminal a) := by
  refine (measure (fun j : Fin (v+1) => v-j.val)).wf.induction
    (C := fun j => ∃ a, onAncestry T j (T.terminal a)) i ?_
  intro j ih
  by_cases h : T.level j = 1
  · obtain ⟨a, rfl⟩ := T.occupied j h
    exact ⟨a, anc_refl T _⟩
  · obtain ⟨b, hb, hp⟩ := T.continues j (lt_of_le_of_ne
      (show T.level j ≤ (1 : Level) from (T.level j).2.2) h)
    have hh := (T.parentEarlier b hb).1
    rw [hp] at hh
    have hmeasure : v-b.val < v-j.val := by omega
    obtain ⟨a, ha⟩ := ih b hmeasure
    exact ⟨a, anc_trans T (hp ▸ anc_parent T b) ha⟩

private theorem legalAddress_card {v k : ℕ} (T : MarkedSkeleton v k) (r : Level) :
    (Finset.univ.filter (fun i : Fin (v+1) => legalAddress T (i,r))).card ≤ k := by
  classical
  let S := Finset.univ.filter (fun i : Fin (v+1) => legalAddress T (i,r))
  let a := fun i : S => (terminalAbove T i).choose
  rw [← Fintype.card_coe S]
  suffices Function.Injective a by simpa using Fintype.card_le_of_injective a this
  intro i j h
  apply Subtype.ext
  by_contra hn
  have hlegal (m : S) : legalAddress T ((m : Fin (v+1)),r) :=
    (Finset.mem_filter.mp m.property).2
  have hi := (terminalAbove T i).choose_spec
  have hj := (terminalAbove T j).choose_spec
  change onAncestry T i (T.terminal (a i)) at hi
  change onAncestry T j (T.terminal (a j)) at hj
  rw [h] at hi
  rcases anc_linear T hi hj with hij | hji
  · exact (not_lt_of_ge (addr_le T (hlegal i)))
      (proper_ancestor_lt_addr T (q := i.val) (a := (j.val,r)) (hlegal j) hij hn)
  · exact (not_lt_of_ge (addr_le T (hlegal j)))
      (proper_ancestor_lt_addr T (q := j.val) (a := (i.val,r)) (hlegal i) hji (Ne.symm hn))

set_option maxHeartbeats 1000000 in

theorem integral_rankPay_le (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    {g : ℝ → ℝ} (hg : Measurable g) (hgi : Integrable g (freeRanks D.s)) (hgn : ∀ r, 0 ≤ g r) :
    Integrable (rankPay g) (addressRankMeasure D T) ∧
      (∫ b, rankPay g b ∂addressRankMeasure D T) ≤ (k : ℝ) * ∫ r, g r ∂freeRanks D.s := by
  classical
  let ν := freeRanks D.s
  let fiber := fun i : Fin (v+1) => {w | legalAddress T (i, freeQuantile D w)}
  let c := fun i : Fin (v+1) => ENNReal.ofReal (((outgoingCount T i : ℝ)-1) * cdf D (T.level i))
  let insert := fun (i : Fin (v+1)) (w : ℝ) => (Sum.inr (i,w) : AddressChoice v)
  let h := rankPay (v := v) g
  have hh : Measurable h := measurable_rankPay hg
  have hfiber (i : Fin (v+1)) : MeasurableSet (fiber i) := by
    change MeasurableSet (freeQuantile D ⁻¹' ({T.level i} ∪ Ioo (T.level (T.parent i)) (T.level i)))
    exact (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
      ((measurableSet_singleton (T.level i)).union measurableSet_Ioo)
  have hinsert (i : Fin (v+1)) : Measurable (insert i) :=
    measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hai (i : Fin (v+1)) : Integrable h (c i • Measure.dirac (.inl i)) :=
    (integrable_dirac' (a := Sum.inl i) hh.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hbi (i : Fin (v+1)) : Integrable h ((ν.restrict (fiber i)).map (insert i)) :=
    (integrable_map_measure hh.aestronglyMeasurable (hinsert i).aemeasurable).2 hgi.restrict
  have hf : ∀ i : Fin (v+1), Integrable h
      (c i • Measure.dirac (.inl i) + (ν.restrict (fiber i)).map (insert i)) :=
    fun i => (hai i).add_measure (hbi i)
  have hpart (i : Fin (v+1)) :
      (∫ b, h b ∂(c i • Measure.dirac (.inl i) + (ν.restrict (fiber i)).map (insert i))) =
        ∫ r, (fiber i).indicator g r ∂ν := by
    rw [integral_add_measure (hai i) (hbi i), integral_smul_measure, integral_dirac' _ _ hh.stronglyMeasurable,
      integral_map (hinsert i).aemeasurable hh.aestronglyMeasurable, integral_indicator (hfiber i)]
    simp [h, rankPay, insert]
  have haddr : addressRankMeasure D T =
      ∑ i : Fin (v+1), (c i • Measure.dirac (.inl i) + (ν.restrict (fiber i)).map (insert i)) := rfl
  rw [haddr]
  change Integrable h _ ∧ _
  constructor
  · exact integrable_finsetSum_measure.mpr fun i _ => hf i
  rw [integral_finsetSum_measure (fun i _ => hf i)]
  simp_rw [hpart]
  rw [← integral_finsetSum _ (fun i _ => hgi.indicator (hfiber i)), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun i _ => hgi.indicator (hfiber i)))
    (hgi.const_mul _) (fun r => ?_)
  have hc : (Finset.univ.filter (fun i : Fin (v+1) => r ∈ fiber i)).card ≤ k :=
    legalAddress_card T (freeQuantile D r)
  calc
    _ = (↑(Finset.univ.filter (fun i : Fin (v+1) => r ∈ fiber i)).card : ℝ) * g r := by
      simp only [indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hgn r)

end SKUpper
