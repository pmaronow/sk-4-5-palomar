module
public import URawSourceTape
public import SKUpper.Route.Marked.ThirdNativeTerminalHistory
import SKUpper.Marked.NativeScheduleSelection
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set FourPapersCommon QuantitativePaper SKUpper SKUpper.Route
open scoped Classical

namespace SKSharp.RawTape
noncomputable section
open MarkedHeat.ThirdNative
open private anc_lt from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

structure PairRankState (D : Trial) (p q : Level) {n : ℕ} (r : Fin n → ℝ)
    (used : Finset (Fin n)) {k : ℕ} (H : HistoryTree k) : Prop where
  distinctFields : Function.Injective H.skeleton.terminal
  interior : ∀ i, H.skeleton.level i ≠ 0 → H.skeleton.level i ≠ 1 →
    H.skeleton.level i = p ∨ H.skeleton.level i = q ∨ TapeDrawAt D r used (H.skeleton.level i)
  zero : (¬ TapeDrawAt D r used 0) → PositiveRootMeets H

theorem PairRankState.mono {D : Trial} {p q : Level} {n : ℕ} {r : Fin n → ℝ}
    {s t : Finset (Fin n)} {k : ℕ} {H : HistoryTree k}
    (h : PairRankState D p q r s H) (hst : s ⊆ t) : PairRankState D p q r t H := by
  have draw (z : Level) (hz : TapeDrawAt D r s z) : TapeDrawAt D r t z := by
    obtain ⟨i,hi,hx⟩ := hz
    exact ⟨i,hst hi,hx⟩
  exact ⟨h.distinctFields,fun i h0 h1 => (h.interior i h0 h1).imp_right
    (Or.imp_right (draw _)),fun hn => h.zero (fun h0 => hn (draw _ h0))⟩

private theorem terminalFields_injective {k : ℕ} (H : HistoryTree k)
    (h : ∀ i j, i ≠ j → pairMeet H.original (i,j) ≠ 1) : Function.Injective H.skeleton.terminal := by
  intro i j e
  by_contra hn
  apply h i j hn
  rw [show pairMeet H.original (i,j) = addressMeet H.skeleton
      (H.skeleton.terminal i,1) (H.skeleton.terminal j,1) from
    sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ i j, e]
  simp [addressMeet]

theorem PairRankState.pair {D : Trial} {p q : Level} {n : ℕ} {r : Fin n → ℝ}
    {used : Finset (Fin n)} {k : ℕ} {H : HistoryTree k}
    (h : PairRankState D p q r used H) {i j : Fin k} (hij : i ≠ j) :
    let z := pairMeet H.original (i,j)
    z = p ∨ z = q ∨ TapeDrawAt D r used z := by
  let z := pairMeet H.original (i,j)
  let v := H.testedVertex (i,j)
  have hv : H.skeleton.level v = z := testedVertex_level H (i,j)
  have noTop : z ≠ 1 := by
    intro he
    have h1 : H.skeleton.level v = 1 := hv.trans he
    obtain ⟨ha,hb⟩ := commonPoint_ancestry H i j
    have eq (a : Fin k) (anc : onAncestry H.skeleton v (H.skeleton.terminal a)) :
        v = H.skeleton.terminal a := by
      by_contra ne
      have hh := anc_lt H.skeleton anc ne
      rw [h1,H.skeleton.ends a] at hh
      exact (lt_irrefl _ hh).elim
    exact hij (h.distinctFields ((eq i ha).symm.trans (eq j hb)))
  change z = p ∨ z = q ∨ TapeDrawAt D r used z
  by_cases h0 : z = 0
  · rw [h0]
    refine Or.inr (Or.inr ?_)
    classical
    by_contra none
    exact (h.zero none i j).ne' h0
  · rw [← hv]
    exact h.interior v (hv.trans_ne h0) (hv.trans_ne noTop)

theorem PairRankState.within {D : Trial} {p q : Level} {n : ℕ} {r : Fin n → ℝ}
    {used : Finset (Fin n)} {k : ℕ} {H : HistoryTree k}
    (h : PairRankState D p q r used H) (hk : 0 < k)
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (occ : occupiedMove D H.skeleton u) (charged : moveCDF D H.skeleton u ≠ 0)
    (slot : Fin 2 ↪ Fin n)
    (reads : ∀ i, r (slot i) = moveSlots (moveRankPair u) i)
    (noTop : ∀ i, r (slot i) ∈ Ioo 0 (1-D.s) → freeQuantile D (r (slot i)) ≠ 1) :
    PairRankState D p q r (used ∪ Finset.univ.map slot) (u.apply A).after := by
  let used' := used ∪ Finset.univ.map slot
  have old : used ⊆ used' := Finset.subset_union_left
  have found (i : Fin 2) : slot i ∈ used' :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  have recorded (w : ℝ) (hw : w ∈ u.creationRanks) :
      ∃ i : Fin 2, r (slot i) = w ∧ r (slot i) ∈ Ioo 0 (1-D.s) := by
    obtain ⟨i,he,ha⟩ := occupiedMove_creation_slot occ hw
    exact ⟨i,(reads i).trans he,by rwa [reads i,he]⟩
  have hLegal := occupiedMove_legal occ
  refine ⟨occupiedMove_terminal_injective A geo u occ h.distinctFields (fun w hw => ?_),?_,?_⟩
  · obtain ⟨i,he,ha⟩ := recorded w hw
    exact he ▸ noTop i ha
  · intro i h0 h1
    rcases within_level_provenance A geo u hLegal i h1 with ⟨j,he⟩ | ⟨w,hw,he⟩
    · rw [← he]
      exact (h.interior j (he.trans_ne h0) (he.trans_ne h1)).imp_right
        (Or.imp_right (fun ⟨i,hi,hx⟩ => ⟨i,old hi,hx⟩))
    · obtain ⟨i,hi,ha⟩ := recorded w hw
      exact Or.inr (Or.inr ⟨slot i,found i,ha,(congrArg (freeQuantile D) hi).trans he⟩)
  · intro noZero
    have hOld := h.zero (fun ⟨i,hi,hx⟩ => noZero ⟨i,old hi,hx⟩)
    apply positiveRootMeets_after_within A geo hk u hLegal (occupiedMove_coefficient_ne occ charged) hOld
    intro w hw hw₀
    obtain ⟨i,he,ha⟩ := recorded w hw
    exact noZero ⟨slot i,found i,ha,(congrArg (freeQuantile D) he).trans hw₀⟩

theorem pairRankState_independent {D : Trial} {p q : Level} {n : ℕ} {r : Fin n → ℝ}
    {used : Finset (Fin n)} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (i : Fin n) (hi : i ∈ used)
    (active : r i ∈ Ioo 0 (1-D.s)) (noTop : freeQuantile D (r i) ≠ 1) :
    PairRankState D p q r used (A.independent (r i)) := by
  let w := r i
  let J := A.independent w
  have hv (i : Fin 2) (j : Fin 2) (h : i ≠ j) : pairMeet J.original (i,j) = freeQuantile D w := by
    have eq : pairMeet J.original (0,1) = freeQuantile D w :=
      (sameOriginalTerminal_of_contraction _ _ _ _ ⟨J.contraction⟩ 0 1).trans
        (geo.2.2.2.2.2 w active).choose_spec.2.1
    have rev : pairMeet J.original (1,0) = freeQuantile D w :=
      (show pairMeet J.original (1,0) = pairMeet J.original (0,1) from Marked.meetLevel_commV3 _ _ _ _).trans eq
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact eq | exact rev
  refine ⟨terminalFields_injective J (fun a b h => (hv a b h).trans_ne noTop),?_,?_⟩
  · intro j h0 h1
    exact Or.inr (Or.inr ⟨i,hi,active,(independent_nonterminal_level A geo active j h0 h1).symm⟩)
  · intro noZero
    have hp : 0 < freeQuantile D w := lt_of_le_of_ne bot_le (fun e => noZero ⟨i,hi,active,e.symm⟩)
    exact independent_positiveRootMeets A geo w active hp

theorem pairRankState_single {D : Trial} {p q : Level} {n : ℕ} {r : Fin n → ℝ}
    {used : Finset (Fin n)} {H : HistoryTree 2}
    (shape : IsSingleForkOriginal p H.original) (hp : 0 < p) (hp1 : p < 1) :
    PairRankState D p q r used H := by
  have hPair (a b : Fin 2) (ne : a ≠ b) : pairMeet H.original (a,b) = p := by
    obtain ⟨_,e⟩ := shape
    rw [e]
    fin_cases a <;> fin_cases b <;> first | exact (ne rfl).elim | rfl
  refine ⟨terminalFields_injective H (fun a b ne => (hPair a b ne).trans_ne hp1.ne),?_,
    fun _ => singleFork_positiveRootMeets shape hp⟩
  · intro i h0 h1
    obtain ⟨m,he⟩ := has_vertex_original_level (show ∃ a, H.skeleton.level a = H.skeleton.level i from ⟨i,rfl⟩)
    obtain ⟨_,hs⟩ := shape
    rw [hs] at he
    obtain _ | _ | m := m
    · exact (h1 he.symm).elim
    · exact Or.inl he.symm
    · exact (h0 he.symm).elim

private theorem unit_mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    a*b ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

theorem RawTerminalStep.unit {D : Trial} {A : SourceChoices D} {c : Fin 2}
    {xs ys : List (RawTreeTest D)} {r : ℝ × ℝ} {C : ℝ}
    (h : RawTerminalStep A c xs r C ys) : C ∈ Icc (0 : ℝ) 1 := by
  cases h with
  | within _ X _ u _ _ => exact moveCDF_unit D X.history.skeleton u
  | independent _ _ _ _ _ => exact ⟨zero_le_one,le_rfl⟩

theorem RawTerminalPath.unit {D : Trial} {A : SourceChoices D} {cs : List (Fin 2)}
    {xs ys : List (RawTreeTest D)} {r : Fin (rankSlots cs) → ℝ} {C : ℝ}
    (h : RawTerminalPath A cs xs r C ys) : C ∈ Icc (0 : ℝ) 1 := by
  induction h with
  | nil _ => exact ⟨zero_le_one,le_rfl⟩
  | cons first _ ih => exact unit_mul first.unit ih

set_option maxHeartbeats 900000 in

theorem RawTerminalStep.rankState {D : Trial} {A : SourceChoices D} {c : Fin 2}
    {xs ys : List (RawTreeTest D)} {stepRanks : ℝ × ℝ} {C : ℝ}
    (step : RawTerminalStep A c xs stepRanks C ys) (geo : RealizedSourceChoices D A)
    {p q : Level} {n : ℕ} {r : Fin n → ℝ} {used : Finset (Fin n)}
    (slot : Fin 2 ↪ Fin n)
    (reads : ∀ i, r (slot i) = moveSlots stepRanks i)
    (noTop : ∀ i, r i ∈ Ioo 0 (1-D.s) → freeQuantile D (r i) ≠ 1)
    (initial : ∀ X ∈ xs, PairRankState D p q r used X.history) :
    ∀ Y ∈ ys, PairRankState D p q r (used ∪ Finset.univ.map slot) Y.history := by
  have carried (X : RawTreeTest D) (hX : X ∈ xs) :
      PairRankState D p q r (used ∪ Finset.univ.map slot) X.history :=
    (initial X hX).mono Finset.subset_union_left
  cases step with
  | within pre X post u occ charged =>
    have hk := Marked.NativeSchedule.history_arity_pos X.history
    have hGeo := (geo _ X.history hk).1
    intro Y hY
    rw [List.mem_append, List.mem_cons] at hY
    rcases hY with left | eq | right
    · exact carried Y (List.mem_append_left _ left)
    · subst Y
      exact (initial X (List.mem_append_right _ List.mem_cons_self)).within hk
        _ hGeo u occ charged slot reads (fun i => noTop (slot i))
    · exact carried Y (List.mem_append_right _ (List.mem_cons_of_mem _ right))
  | independent pre X post w active =>
    have hGeo := (geo _ X.history (Marked.NativeSchedule.history_arity_pos X.history)).1
    intro Y hY
    rw [List.mem_append, List.mem_cons, List.mem_cons] at hY
    rcases hY with left | eq | new | right
    · exact carried Y (List.mem_append_left _ left)
    · exact carried Y (List.mem_append_right _ (List.mem_cons.mpr (Or.inl eq)))
    · subst Y
      have e : r (slot 0) = w := reads 0
      have here : slot 0 ∈ used ∪ Finset.univ.map slot := Finset.mem_union.mpr
        (Or.inr (Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩))
      have hr : r (slot 0) ∈ Ioo 0 (1-D.s) := e.symm ▸ active
      change PairRankState D p q r (used ∪ Finset.univ.map slot)
        ((A X.arity X.history).independent w)
      rw [← e]
      exact pairRankState_independent _ hGeo (slot 0) here hr (noTop _ hr)
    · exact carried Y (List.mem_append_right _ (List.mem_cons_of_mem _ right))

private def headSlots (n : ℕ) : Fin 2 ↪ Fin (n+2) :=
  ⟨fun i => ⟨i.val,by omega⟩, fun _ _ e => Fin.ext (congrArg (fun j : Fin (n+2) => j.val) e)⟩

private def tailSlots (n : ℕ) : Fin n ↪ Fin (n+2) :=
  ⟨fun i => i.succ.succ,fun _ _ e => Fin.succ_injective _ (Fin.succ_injective _ e)⟩

private theorem head_prepend {n : ℕ} (r : ℝ × ℝ) (s : Fin n → ℝ) (i : Fin 2) :
    prependPair r s (headSlots n i) = moveSlots r i := by
  rw [prependPair_cons]
  fin_cases i <;> rfl

private theorem tail_prepend {n : ℕ} (r : ℝ × ℝ) (s : Fin n → ℝ) (i : Fin n) :
    prependPair r s (tailSlots n i) = s i := by
  rw [prependPair_cons]
  rfl

set_option maxHeartbeats 1100000 in

theorem RawTerminalPath.rankState_on {D : Trial} {A : SourceChoices D} {cs : List (Fin 2)}
    {xs ys : List (RawTreeTest D)} {steps : Fin (rankSlots cs) → ℝ} {C : ℝ}
    (path : RawTerminalPath A cs xs steps C ys) (geo : RealizedSourceChoices D A)
    {p q : Level} {n : ℕ} (r : Fin n → ℝ)
    (noTop : ∀ i, r i ∈ Ioo 0 (1-D.s) → freeQuantile D (r i) ≠ 1)
    {used : Finset (Fin n)}
    (slot : Fin (rankSlots cs) ↪ Fin n)
    (reads : ∀ i, r (slot i) = steps i)
    (initial : ∀ X ∈ xs, PairRankState D p q r used X.history) :
    ∀ Y ∈ ys, PairRankState D p q r (used ∪ Finset.univ.map slot) Y.history := by
  induction path generalizing used with
  | nil xs =>
    intro Y hY
    exact (initial Y hY).mono Finset.subset_union_left
  | @cons c cs xs us ys a b u v first next ih =>
    let h := (headSlots (rankSlots cs)).trans slot
    let t := (tailSlots (rankSlots cs)).trans slot
    have hh (i : Fin 2) : r (h i) = moveSlots a i :=
      (reads (headSlots _ i)).trans (head_prepend a b i)
    have ht (i : Fin (rankSlots cs)) : r (t i) = b i :=
      (reads (tailSlots _ i)).trans (tail_prepend a b i)
    have stepped := first.rankState geo h hh noTop initial
    have rest := ih t ht stepped
    have hSub : (used ∪ Finset.univ.map h) ∪ Finset.univ.map t ⊆ used ∪ Finset.univ.map slot := by
      intro i hi
      rcases Finset.mem_union.mp hi with prior | latest
      · rcases Finset.mem_union.mp prior with hu | hh
        · exact Finset.mem_union.mpr (Or.inl hu)
        · obtain ⟨j,_,e⟩ := Finset.mem_map.mp hh
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨headSlots _ j,Finset.mem_univ _,e⟩))
      · obtain ⟨j,_,e⟩ := Finset.mem_map.mp latest
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨tailSlots _ j,Finset.mem_univ _,e⟩))
    intro Y hY
    exact (rest Y hY).mono hSub

theorem RawTerminalPath.rankState {D : Trial} {A : SourceChoices D} {cs : List (Fin 2)}
    {xs ys : List (RawTreeTest D)} {r : Fin (rankSlots cs) → ℝ} {C : ℝ}
    (path : RawTerminalPath A cs xs r C ys) (geo : RealizedSourceChoices D A) {p q : Level}
    (noTop : ∀ i, r i ∈ Ioo 0 (1-D.s) → freeQuantile D (r i) ≠ 1)
    (initial : ∀ X ∈ xs, PairRankState D p q r ∅ X.history) :
    ∀ Y ∈ ys, PairRankState D p q r Finset.univ Y.history := by
  intro Y hY
  have reached := path.rankState_on geo r noTop
    (Function.Embedding.refl _) (fun _ => rfl) initial Y hY
  exact reached.mono (Finset.subset_univ _)

end
end SKSharp.RawTape
