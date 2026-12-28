module
public import SKUpper.Route.Marked.ThirdNativeTerminalState
public import SKUpper.Route.Marked.ThirdNativeTerminalPath
import SKUpper.Marked.NativeScheduleSelection

@[expose] public section
noncomputable section
open Set FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

private theorem unit_mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    a*b ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

theorem TerminalStep.unit {D : Trial} {A : SourceChoices D} {c : Fin 2}
    {xs ys : List (SplitRawTreeTest D)} {r : ℝ × ℝ} {C : ℝ}
    (h : TerminalStep A c xs r C ys) : C ∈ Icc (0 : ℝ) 1 := by
  cases h with
  | within _ X _ u _ _ => exact moveCDF_unit D X.history.skeleton u
  | independent _ _ _ _ _ => exact ⟨zero_le_one,le_rfl⟩

theorem TerminalPath.unit {D : Trial} {A : SourceChoices D} {cs : List (Fin 2)}
    {xs ys : List (SplitRawTreeTest D)} {r : Fin (rankSlots cs) → ℝ} {C : ℝ}
    (h : TerminalPath A cs xs r C ys) : C ∈ Icc (0 : ℝ) 1 := by
  induction h with
  | nil _ => exact ⟨zero_le_one,le_rfl⟩
  | cons first _ ih => exact unit_mul first.unit ih

set_option maxHeartbeats 900000 in

theorem TerminalStep.rankState {D : Trial} {A : SourceChoices D} {c : Fin 2}
    {xs ys : List (SplitRawTreeTest D)} {stepRanks : ℝ × ℝ} {C : ℝ}
    (step : TerminalStep A c xs stepRanks C ys) (geo : RealizedSourceChoices D A)
    {p q : Level} {n : ℕ} {r : Fin n → ℝ} {used : Finset (Fin n)} {W : ℝ}
    (weight : W ∈ Icc (0 : ℝ) 1) (slot : Fin 2 ↪ Fin n) (fresh : ∀ i, slot i ∉ used)
    (reads : ∀ i, r (slot i) = moveSlots stepRanks i)
    (noTop : ∀ i, r i ∈ Ioo 0 (1-D.s) → freeQuantile D (r i) ≠ 1)
    (initial : ∀ X ∈ xs, NativeRankState D p q r used W X.history) :
    ∀ Y ∈ ys, NativeRankState D p q r (used ∪ Finset.univ.map slot) (W*C) Y.history := by
  have hc := step.unit
  have carried (X : SplitRawTreeTest D) (hX : X ∈ xs) :
      NativeRankState D p q r (used ∪ Finset.univ.map slot) (W*C) X.history :=
    (initial X hX).mono Finset.subset_union_left (mul_le_of_le_one_right weight.1 hc.2)
  cases step with
  | within pre X post u occ charged =>
    have hk := Marked.NativeSchedule.history_arity_pos X.history
    have hGeo := (geo _ X.history hk).1
    intro Y hY
    rw [List.mem_append, List.mem_cons] at hY
    rcases hY with left | eq | right
    · exact carried Y (List.mem_append_left _ left)
    · subst Y
      exact (initial X (List.mem_append_right _ List.mem_cons_self)).within hk weight
        _ hGeo u occ charged slot fresh reads (fun i => noTop (slot i))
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
      change NativeRankState D p q r (used ∪ Finset.univ.map slot) (W * 1)
        ((A X.arity X.history).independent w)
      rw [← e]
      exact nativeRankState_independent _ hGeo (slot 0) here hr (noTop _ hr)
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

theorem TerminalPath.rankState_on {D : Trial} {A : SourceChoices D} {cs : List (Fin 2)}
    {xs ys : List (SplitRawTreeTest D)} {steps : Fin (rankSlots cs) → ℝ} {C : ℝ}
    (path : TerminalPath A cs xs steps C ys) (geo : RealizedSourceChoices D A)
    {p q : Level} {n : ℕ} (r : Fin n → ℝ)
    (noTop : ∀ i, r i ∈ Ioo 0 (1-D.s) → freeQuantile D (r i) ≠ 1)
    {used : Finset (Fin n)} {W : ℝ} (weight : W ∈ Icc (0 : ℝ) 1)
    (slot : Fin (rankSlots cs) ↪ Fin n) (fresh : ∀ i, slot i ∉ used)
    (reads : ∀ i, r (slot i) = steps i)
    (initial : ∀ X ∈ xs, NativeRankState D p q r used W X.history) :
    ∀ Y ∈ ys, NativeRankState D p q r (used ∪ Finset.univ.map slot) (W*C) Y.history := by
  induction path generalizing used W with
  | nil xs =>
    intro Y hY
    rw [mul_one]
    exact (initial Y hY).mono Finset.subset_union_left le_rfl
  | @cons c cs xs us ys a b u v first next ih =>
    let h := (headSlots (rankSlots cs)).trans slot
    let t := (tailSlots (rankSlots cs)).trans slot
    have hh (i : Fin 2) : r (h i) = moveSlots a i :=
      (reads (headSlots _ i)).trans (head_prepend a b i)
    have ht (i : Fin (rankSlots cs)) : r (t i) = b i :=
      (reads (tailSlots _ i)).trans (tail_prepend a b i)
    have hFresh (i : Fin (rankSlots cs)) : t i ∉ used ∪ Finset.univ.map h := by
      intro ni
      rcases Finset.mem_union.mp ni with old | current
      · exact fresh (tailSlots _ i) old
      · obtain ⟨j,_,e⟩ := Finset.mem_map.mp current
        have bad := congrArg Fin.val (slot.injective e)
        change j.val = i.val + 1 + 1 at bad
        omega
    have stepped := first.rankState geo weight h (fun i => fresh (headSlots _ i)) hh noTop initial
    have rest := ih (unit_mul weight first.unit) t hFresh ht stepped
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
    rw [← mul_assoc]
    exact (rest Y hY).mono hSub le_rfl

theorem TerminalPath.rankState {D : Trial} {A : SourceChoices D} {cs : List (Fin 2)}
    {xs ys : List (SplitRawTreeTest D)} {r : Fin (rankSlots cs) → ℝ} {C : ℝ}
    (path : TerminalPath A cs xs r C ys) (geo : RealizedSourceChoices D A) {p q : Level}
    (noTop : ∀ i, r i ∈ Ioo 0 (1-D.s) → freeQuantile D (r i) ≠ 1)
    (initial : ∀ X ∈ xs, NativeRankState D p q r ∅ 1 X.history) :
    ∀ Y ∈ ys, NativeRankState D p q r Finset.univ C Y.history := by
  intro Y hY
  have reached := path.rankState_on geo r noTop ⟨zero_le_one,le_rfl⟩
    (Function.Embedding.refl _) (by simp) (fun _ => rfl) initial Y hY
  exact (reached.mono (Finset.subset_univ _) (by rw [one_mul]))

end SKUpper.Route.MarkedHeat.ThirdNative
