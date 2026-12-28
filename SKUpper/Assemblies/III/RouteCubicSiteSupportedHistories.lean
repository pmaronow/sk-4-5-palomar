module
public import SKUpper.Assemblies.III.RouteCubicSiteJet
public import SKUpper.Marked.NativeScheduleSelection
import all SKUpper.W.K_III_3_2_pure_native_cells_0cdbbbf7af2b.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Route.CubicSite

open Marked.NativeSchedule (history_arity_pos)
open private W.K_III_3_2_pure_native_cells_0cdbbbf7af2b.Contracted.meet_at_one
  W.K_III_3_2_pure_native_cells_0cdbbbf7af2b.terminal_injective_of_exits
  from SKUpper.W.K_III_3_2_pure_native_cells_0cdbbbf7af2b.Main
open W.K_III_3_2_pure_native_cells_0cdbbbf7af2b
open W.K_III_3_2_pure_native_cells_0cdbbbf7af2b.Contracted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem freeQuantile_supported (D : Trial) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s)) :
    freeQuantile D w ∈ freeSupport D :=
  QuantitativeFollowup.parisiFreeQuantile_mem_support D.profile.val D.s
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩ ⟨hw.1, hw.2.le⟩

def supportedVertices (D : Trial) {k : ℕ} (H : HistoryTree k) : Prop :=
  ∀ i, H.skeleton.level i = 1 ∨ H.skeleton.level i = 0 ∨ H.skeleton.level i ∈ freeSupport D

private theorem supportedVertices_of_schedule {D : Trial} {k : ℕ} (H : HistoryTree k)
    (h : ∀ j, H.original.level j = 1 ∨ H.original.level j = 0 ∨
      H.original.level j ∈ freeSupport D) : supportedVertices D H := by
  intro i
  obtain ⟨path, d, hd, hpath⟩ := H.contraction.onto i
  have heq := (H.contraction.location path d hd).2
  rw [hpath] at heq
  change H.skeleton.level i = H.original.level d at heq
  rw [heq]
  exact h d

private theorem supportedVertices_single {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : prescribedOriginal D p) :
    supportedVertices D A.val.base := by
  apply supportedVertices_of_schedule
  obtain ⟨_, hG⟩ := A.property.1
  intro j
  rw [hG]
  match j with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inr hp.2)
  | j + 2 => exact Or.inr (Or.inl rfl)

private theorem supportedVertices_protected {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (hpq : orderedOriginals D p q) :
    supportedVertices D A.val.base := by
  apply supportedVertices_of_schedule
  obtain ⟨_, hG⟩ := A.property.1
  intro j
  rw [hG]
  match j with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inr hpq.1.2)
  | 2 => exact Or.inr (Or.inr hpq.2.1.2)
  | j + 3 => exact Or.inr (Or.inl rfl)

private theorem supportedVertices_after_append {D : Trial} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (hH : supportedVertices D H)
    {attached : List (TreeAddress H.vertices)} {extra : List (Fin (B.after.vertices + 1))}
    (ha : ∀ b ∈ attached, legalAddress H.skeleton b ∧ (b.2 = 0 ∨ b.2 ∈ freeSupport D))
    (he : ∀ i ∈ extra, B.after.skeleton.level i = 1 ∨ B.after.skeleton.level i = 0 ∨
      B.after.skeleton.level i ∈ freeSupport D)
    (hv : OnlyAppendVertices B attached extra) : supportedVertices D B.after := by
  intro i
  rcases hv i with ⟨j, rfl⟩ | ⟨b, hb, hl⟩ | hi
  · have hm := B.keep.same_time (j, H.skeleton.level j) (Or.inl rfl)
    rw [B.keep.keep_vertex] at hm
    change B.after.skeleton.level (B.keep.vertex j) = H.skeleton.level j at hm
    rw [hm]
    exact hH j
  · have hm := B.keep.same_time b (ha b hb).1
    rw [show B.keep.point b = _ from hl] at hm
    change B.after.skeleton.level i = b.2 at hm
    rw [hm]
    exact Or.inr (ha b hb).2
  · exact he i hi

private theorem terminal_charge_zero {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (hinj : Function.Injective T.terminal) (i : Fin (v + 1)) (hi : T.level i = 1) :
    addressCoefficient D T (.inl i) = 0 := by
  obtain ⟨a, ha⟩ := T.occupied i hi
  have hn : (Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hj, hji⟩
    have hlt := (T.parentEarlier j hj).2
    rw [hji, hi] at hlt
    exact (not_lt_of_ge (T.level j).property.2) hlt
  have hs : (Finset.univ.filter (fun b => T.terminal b = i)) = {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [← ha, hinj.eq_iff]
  simp [addressCoefficient, legalChoice, outgoingCount, hn, hs]

private theorem meet_paid_of_supportedVertices {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hs : supportedVertices D H) (ht : Function.Injective H.skeleton.terminal)
    {i j : Fin k} (hij : i ≠ j) :
    pairMeet H.original (i,j) = 0 ∨ pairMeet H.original (i,j) ∈ freeSupport D := by
  let v := H.testedVertex (i,j)
  have hv : pairMeet H.original (i,j) = H.skeleton.level v := (testedVertex_level H (i,j)).symm
  rw [hv]
  refine (hs v).resolve_left (fun h => ?_)
  exact hij (ht ((meet_at_one H i j).1 (hv.trans h)))

private theorem single_terminal_injective {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : prescribedOriginal D p) :
    Function.Injective A.val.base.skeleton.terminal := by
  intro i j h
  have hm := (meet_at_one A.val.base i j).2 h
  obtain ⟨_, hG⟩ := A.property.1
  rw [hG] at hm
  have hp1 : p ≠ 1 := fun heq => (ne_of_lt hp.1.2) (congrArg Subtype.val heq)
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hp1 hm).elim

private theorem protected_terminal_injective {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (hpq : orderedOriginals D p q) :
    Function.Injective A.val.base.skeleton.terminal := by
  intro i j h
  have hm := (meet_at_one A.val.base i j).2 h
  obtain ⟨_, hG⟩ := A.property.1
  rw [hG] at hm
  have hp1 : p ≠ 1 := fun heq => (ne_of_lt hpq.1.1.2) (congrArg Subtype.val heq)
  have hq1 : q ≠ 1 := fun heq => (ne_of_lt hpq.2.1.1.2) (congrArg Subtype.val heq)
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hp1 hm).elim | exact (hq1 hm).elim

private def paidChoice (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (b : AddressChoice v) : Prop :=
  legalChoice D T b ∧ ((choiceAddress D T b).2 = 0 ∨ (choiceAddress D T b).2 ∈ freeSupport D)

private def paidMove (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) : WithinMove v k → Prop
  | .oldPair _ _ _ => True
  | .oldFresh _ b | .same b => paidChoice D T b
  | .separate b c => paidChoice D T b ∧ paidChoice D T c
  | .branch b w => paidChoice D T b ∧ w ∈ Ioo 0 (1 - D.s) ∧ (choiceAddress D T b).2 < freeQuantile D w

private theorem legal_paidChoice {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    {b : AddressChoice v} (hb : paidChoice D T b) :
    legalAddress T (choiceAddress D T b) := by
  cases b with
  | inl i => exact Or.inl rfl
  | inr z => exact hb.1.2

private theorem paid_level_ne_one {D : Trial} (hterminal : (1 : Level) ∉ freeSupport D)
    {q : Level} (hq : q = 0 ∨ q ∈ freeSupport D) : q ≠ 1 := by
  rintro rfl
  exact hq.elim (fun h => zero_ne_one h.symm) hterminal

private theorem located_level {k : ℕ} {H : HistoryTree k} {B : AddressedAppend H}
    {x : TreeAddress H.vertices} (hx : legalAddress H.skeleton x) {i : Fin (B.after.vertices + 1)}
    (hi : Located B x i) : B.after.skeleton.level i = x.2 := by
  have hm := B.keep.same_time x hx
  unfold Located at hi
  rw [hi] at hm
  exact hm

private theorem outside_of_fresh_exit {k : ℕ} {H : HistoryTree k} {B : AddressedAppend H}
    {v : Fin (B.after.vertices + 1)} {l : Fin B.arity} (h : FreshExit B v l)
    (hne : B.after.skeleton.level v ≠ 1) : OutsideOld B (B.after.skeleton.terminal l) := by
  have he := h.2
  dsimp only at he
  rw [ite_eq_right hne] at he
  exact he.2.2

private theorem append_with_two_fresh_exits {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (hH : Function.Injective H.skeleton.terminal)
    {v w : Fin (B.after.vertices + 1)} (hf : FreshExit B v B.first)
    (hg : FreshExit B w B.second) (hd : DistinctExitFields B v w)
    (hv : B.after.skeleton.level v ≠ 1) (hw : B.after.skeleton.level w ≠ 1) :
    Function.Injective B.after.skeleton.terminal := by
  refine terminal_injective_of_exits B hH ?_ (fun _ _ h => hv (hd h).2)
  intro l h
  rcases (B.exhaustive l).resolve_left h with rfl | rfl
  · exact outside_of_fresh_exit hf hv
  · exact outside_of_fresh_exit hg hw

private theorem paid_move_preserves_vertices {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hN : (1 : Level) ∉ freeSupport D)
    (hH : supportedVertices D H) (hT : Function.Injective H.skeleton.terminal)
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : paidMove D H.skeleton u) :
    supportedVertices D (u.apply A).after ∧ Function.Injective (u.apply A).after.skeleton.terminal := by
  let x := choiceAddress D H.skeleton
  cases u with
  | oldPair i j hij =>
    obtain ⟨hf, hg, hv, _⟩ := hA.1 i j hij
    let B := A.oldPair i j hij
    change supportedVertices D B.after ∧ Function.Injective B.after.skeleton.terminal
    constructor
    · exact supportedVertices_after_append B hH (by simp) (by simp) hv
    · refine terminal_injective_of_exits B hT ?_ (fun h _ => (h ⟨i,hf.symm⟩).elim)
      intro l hl
      rcases (B.exhaustive l).resolve_left hl with rfl | rfl
      · exact (hl ⟨i,hf.symm⟩).elim
      · exact (hl ⟨j,hg.symm⟩).elim
  | oldFresh i b =>
    change paidChoice D H.skeleton b at hu
    obtain ⟨v, hv, hf, hg, hvertices, _⟩ := hA.2.1 i b hu.1
    let B := A.oldFresh i b
    change supportedVertices D B.after ∧ Function.Injective B.after.skeleton.terminal
    have hb := legal_paidChoice hu
    have hv1 : B.after.skeleton.level v ≠ 1 :=
      (located_level hb hv).trans_ne (paid_level_ne_one hN hu.2)
    constructor
    · refine supportedVertices_after_append B hH ?_ ?_ hvertices
      · intro a ha
        obtain rfl : a = x b := List.mem_singleton.mp ha
        exact ⟨hb, hu.2⟩
      · intro a ha
        obtain rfl : a = B.after.skeleton.terminal B.second := List.mem_singleton.mp ha
        exact Or.inl (B.after.skeleton.ends B.second)
    · refine terminal_injective_of_exits B hT ?_ (fun h _ => (h ⟨i,hf.symm⟩).elim)
      intro l hl
      rcases (B.exhaustive l).resolve_left hl with rfl | rfl
      · exact (hl ⟨i,hf.symm⟩).elim
      · exact outside_of_fresh_exit hg hv1
  | separate b c =>
    have hb := legal_paidChoice hu.1
    have hc := legal_paidChoice hu.2
    obtain ⟨v, w, hv, hw, hf, hg, hdistinct, hvertices, _⟩ := hA.2.2.1 b c hu.1.1 hu.2.1
    let B := A.separate b c
    change supportedVertices D B.after ∧ Function.Injective B.after.skeleton.terminal
    refine ⟨supportedVertices_after_append B hH ?_ ?_ hvertices,
      append_with_two_fresh_exits B hT hf hg hdistinct
        ((located_level hb hv).trans_ne (paid_level_ne_one hN hu.1.2))
        ((located_level hc hw).trans_ne (paid_level_ne_one hN hu.2.2))⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨hb, hu.1.2⟩
      obtain rfl : a = x c := List.mem_singleton.mp ha
      exact ⟨hc, hu.2.2⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl (B.after.skeleton.ends B.first)
      obtain rfl : a = B.after.skeleton.terminal B.second := List.mem_singleton.mp ha
      exact Or.inl (B.after.skeleton.ends B.second)
  | same b =>
    change paidChoice D H.skeleton b at hu
    obtain ⟨v, hv, hf, hg, hdistinct, hvertices, _⟩ := hA.2.2.2.1 b hu.1
    let B := A.same b
    change supportedVertices D B.after ∧ Function.Injective B.after.skeleton.terminal
    have hb := legal_paidChoice hu
    have hv1 : B.after.skeleton.level v ≠ 1 :=
      (located_level hb hv).trans_ne (paid_level_ne_one hN hu.2)
    refine ⟨supportedVertices_after_append B hH ?_ ?_ hvertices,
      append_with_two_fresh_exits B hT hf hg hdistinct hv1 hv1⟩
    · intro a ha
      obtain rfl : a = x b := List.mem_singleton.mp ha
      exact ⟨hb, hu.2⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl (B.after.skeleton.ends B.first)
      obtain rfl : a = B.after.skeleton.terminal B.second := List.mem_singleton.mp ha
      exact Or.inl (B.after.skeleton.ends B.second)
  | branch b w =>
    obtain ⟨v, z, _, _, hz, _, _, hf, hg, hdistinct, hvertices, _⟩ :=
      hA.2.2.2.2.1 b w hu.1.1 hu.2.1 hu.2.2
    let B := A.branch b w
    change supportedVertices D B.after ∧ Function.Injective B.after.skeleton.terminal
    have hq := freeQuantile_supported D hu.2.1
    have hz1 : B.after.skeleton.level z ≠ 1 := hz.trans_ne (paid_level_ne_one hN (Or.inr hq))
    refine ⟨supportedVertices_after_append B hH ?_ ?_ hvertices,
      append_with_two_fresh_exits B hT hf hg hdistinct hz1 hz1⟩
    · intro a ha
      obtain rfl : a = x b := List.mem_singleton.mp ha
      exact ⟨legal_paidChoice hu.1, hu.1.2⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr (Or.inr (hz.symm ▸ hq))
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl (B.after.skeleton.ends B.first)
      obtain rfl : a = B.after.skeleton.terminal B.second := List.mem_singleton.mp ha
      exact Or.inl (B.after.skeleton.ends B.second)

private theorem paid_independent_history {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    (hterminal : (1 : Level) ∉ freeSupport D) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s)) :
    let J := A.independent w
    supportedVertices D J ∧ Function.Injective J.skeleton.terminal ∧
      pairMeet J.original (0, 1) ∈ freeSupport D := by
  let J := A.independent w
  obtain ⟨z, hz, hMeet, hvertices, _, _⟩ := hA.2.2.2.2.2 w hw
  have hsupport := freeQuantile_supported D hw
  have hq : pairMeet J.original (0, 1) = freeQuantile D w :=
    (sameOriginalTerminal_of_contraction J.vertices 2 J.skeleton J.original ⟨J.contraction⟩ 0 1).trans hMeet
  refine ⟨?_, ?_, hq.symm ▸ hsupport⟩
  · intro i
    rcases hvertices i with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl J.skeleton.rootLevel)
    · exact Or.inr (Or.inr (hz.symm ▸ hsupport))
    · exact Or.inl (J.skeleton.ends 0)
    · exact Or.inl (J.skeleton.ends 1)
  · have hne : J.skeleton.terminal 0 ≠ J.skeleton.terminal 1 := by
      intro heq
      have hOne := (meet_at_one J 0 1).2 heq
      rw [hq] at hOne
      exact hterminal (hOne ▸ hsupport)
    intro i j heq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hne heq).elim | exact (hne heq.symm).elim

def SupportedHistory (D : Trial) {k : ℕ} (H : HistoryTree k) : Prop :=
  supportedVertices D H ∧ Function.Injective H.skeleton.terminal

theorem single_supportedHistory {D : Trial} {p : Level}
    (hp : prescribedOriginal D p) (A : singleForkAppendsChoice D p) :
    SupportedHistory D A.val.base :=
  ⟨supportedVertices_single A hp, single_terminal_injective A hp⟩

theorem protected_supportedHistory {D : Trial} {p q : Level}
    (hpq : orderedOriginals D p q) (A : protectedAppendsChoice D p q) :
    SupportedHistory D A.val.base :=
  ⟨supportedVertices_protected A hpq, protected_terminal_injective A hpq⟩

private theorem paidChoice_of_coefficient {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hH : SupportedHistory D H) (b : AddressChoice H.vertices)
    (hb : addressCoefficient D H.skeleton b ≠ 0)
    (hr : ∀ r ∈ choiceRanks b, freeQuantile D r ∈ freeSupport D) :
    paidChoice D H.skeleton b := by
  have hlegal : legalChoice D H.skeleton b := by
    by_contra h
    exact hb (by simp [addressCoefficient,h])
  refine ⟨hlegal,?_⟩
  cases b with
  | inl i =>
    exact (hH.1 i).resolve_left (fun hi => hb (terminal_charge_zero D _ hH.2 i hi))
  | inr b =>
    exact Or.inr (hr b.2 (by cases b; simp [choiceRanks]))

private theorem paidMove_of_coefficient {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hH : SupportedHistory D H) (u : WithinMove H.vertices k)
    (hu : PaidWithin D H u) : paidMove D H.skeleton u := by
  obtain ⟨coef,support⟩ := hu
  cases u with
  | oldPair => trivial
  | oldFresh i b =>
    exact paidChoice_of_coefficient hH b (right_ne_zero_of_mul coef) support
  | separate b c =>
    refine ⟨paidChoice_of_coefficient hH b (left_ne_zero_of_mul coef) ?_,
      paidChoice_of_coefficient hH c (right_ne_zero_of_mul coef) ?_⟩
    · intro r hr
      exact support r (List.mem_append_left _ hr)
    · intro r hr
      exact support r (List.mem_append_right _ hr)
  | same b =>
    exact paidChoice_of_coefficient hH b (right_ne_zero_of_mul coef) support
  | branch b w =>
    change (if w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D H.skeleton b).2 < freeQuantile D w
      then addressCoefficient D H.skeleton b else 0) ≠ 0 at coef
    split_ifs at coef with hw
    · exact ⟨paidChoice_of_coefficient hH b coef (fun r hr => support r (List.mem_append_left _ hr)), hw⟩
    · exact (coef rfl).elim

theorem SupportedHistory.after {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hterminal : (1 : Level) ∉ freeSupport D) (hH : SupportedHistory D H)
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : PaidWithin D H u) :
    SupportedHistory D (u.apply A).after :=
  paid_move_preserves_vertices hterminal hH.1 hH.2 hA u (paidMove_of_coefficient hH u hu)

theorem SupportedHistory.meet {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hH : SupportedHistory D H) {i j : Fin k} (hne : i ≠ j) :
    pairMeet H.original (i,j) = 0 ∨ pairMeet H.original (i,j) ∈ freeSupport D :=
  meet_paid_of_supportedVertices hH.1 hH.2 hne

theorem supportedHistory_independent {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hterminal : (1 : Level) ∉ freeSupport D) {A : AddressedSource D H}
    (hA : CanonicalAppendGeometry A) {w : ℝ} (hw : w ∈ Ioo 0 (1-D.s)) :
    SupportedHistory D (A.independent w) :=
  ⟨(paid_independent_history hA hterminal hw).1, (paid_independent_history hA hterminal hw).2.1⟩

private theorem reach_supported {D : Trial} {A : SourceChoices D}
    (hterminal : (1 : Level) ∉ freeSupport D) (realized : RealizedSourceChoices D A)
    {colors : List (Fin 2)} {start : List (Factor D)}
    (base : ∀ X ∈ start, SupportedHistory D X.history) {moves : List (Fin 2)}
    {xs : List (Factor D)} (reach : Reach A colors start moves xs) :
    ∀ X ∈ xs, SupportedHistory D X.history := by
  induction reach with
  | root => exact base
  | @within c moves pre X post h u hu ih =>
    have hX := ih X (by simp)
    intro Y hy
    simp only [List.mem_append,List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact ih Y (List.mem_append_left _ hy)
    · exact hX.after hterminal (realized _ _ (history_arity_pos X.history)).1 u hu
    · exact ih Y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  | @independent c moves pre X post h w hw ih =>
    intro Y hy
    simp only [List.mem_append,List.mem_cons] at hy
    rcases hy with hy | rfl | rfl | hy
    · exact ih Y (List.mem_append_left _ hy)
    · exact ih _ (by simp)
    · exact supportedHistory_independent hterminal (realized _ _ (history_arity_pos X.history)).1 hw
    · exact ih Y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))

theorem supportedMeets_of_supportedHistories {D : Trial} {A : SourceChoices D}
    (hterminal : (1 : Level) ∉ freeSupport D) (realized : RealizedSourceChoices D A)
    {colors : List (Fin 2)} {start : List (Factor D)}
    (base : ∀ X ∈ start, SupportedHistory D X.history) :
    SupportedMeets A colors start := by
  intro c moves pre X post reach u hu
  let U := u.apply (A X.arity X.history)
  have hX := reach_supported hterminal realized base reach X (by simp)
  exact (hX.after hterminal (realized _ _ (history_arity_pos X.history)).1 u hu).meet U.distinct

end SKUpper.Route.CubicSite
