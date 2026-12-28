module
public import SKUpper.Marked.GenealogyAttach

@[expose] public section
noncomputable section
namespace SKUpper
namespace MarkedSkeleton

theorem attachTerminal_keep_root {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    (T.attachTerminal i).keep 0 = 0 := by
  let P (A : TerminalAttachment T i) : Prop := A.keep 0 = 0
  change P (T.attachTerminal i)
  unfold attachTerminal
  by_cases h : T.level i = (1 : Level)
  · rw [dite_eq_left h]
    rfl
  · rw [dite_eq_right h]
    rfl

theorem attachTerminal_keep_parent {v k : ℕ} (T : MarkedSkeleton v k) (i j : Fin (v+1)) :
    (T.attachTerminal i).after.parent ((T.attachTerminal i).keep j) =
      (T.attachTerminal i).keep (T.parent j) := by
  let P (A : TerminalAttachment T i) : Prop := A.after.parent (A.keep j) = A.keep (T.parent j)
  change P (T.attachTerminal i)
  unfold attachTerminal
  by_cases h : T.level i = (1 : Level)
  · rw [dite_eq_left h]
    rfl
  · rw [dite_eq_right h]
    exact appendArm_parent_old T i (lt_of_le_of_ne (show T.level i ≤ (1 : Level) from
      (T.level i).property.2) h) j

def attachTerminalOldPoint {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (p : TreeAddress v) : TreeAddress (T.attachTerminal i).vertices :=
  ((T.attachTerminal i).keep p.1, p.2)

theorem attachTerminalOldPoint_injective {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    Function.Injective (T.attachTerminalOldPoint i) := by
  intro a b h
  refine Prod.ext ((T.attachTerminal i).keep.injective (congrArg Prod.fst h)) ?_
  exact congrArg (fun z : TreeAddress (T.attachTerminal i).vertices => z.2) h

theorem attachTerminalOldPoint_segment {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    {a b : TreeAddress v} (h : samePositiveSegment T a b) :
    samePositiveSegment (T.attachTerminal i).after (T.attachTerminalOldPoint i a)
      (T.attachTerminalOldPoint i b) := by
  rcases h with ⟨ht, hs | ⟨h1,h2,h3⟩⟩
  · exact ⟨ht, Or.inl (congrArg (T.attachTerminal i).keep hs)⟩
  · refine ⟨ht, Or.inr ⟨?_, ?_, ?_⟩⟩
    · change a.2 = (T.attachTerminal i).after.level ((T.attachTerminal i).keep a.1)
      exact h1.trans ((T.attachTerminal i).keepLevel a.1).symm
    · change (T.attachTerminal i).keep b.1 ≠ 0
      rw [← T.attachTerminal_keep_root i]
      exact fun h => h2 ((T.attachTerminal i).keep.injective h)
    · change (T.attachTerminal i).after.parent ((T.attachTerminal i).keep b.1) =
        (T.attachTerminal i).keep a.1
      rw [T.attachTerminal_keep_parent, h3]

def attachTerminalFreshPoint {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (q : Level) : TreeAddress (T.attachTerminal i).vertices :=
  if q = T.level i then T.attachTerminalOldPoint i (i,q)
  else ((T.attachTerminal i).after.terminal (Fin.last k), q)

@[simp] theorem attachTerminalFreshPoint_time {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (q : Level) : (T.attachTerminalFreshPoint i q).2 = q := by
  unfold attachTerminalFreshPoint
  split <;> rfl

@[simp] theorem attachTerminalFreshPoint_entry {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) :
    T.attachTerminalFreshPoint i (T.level i) = T.attachTerminalOldPoint i (i,T.level i) := by
  simp [attachTerminalFreshPoint]

theorem attachTerminalFreshPoint_end {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) : T.attachTerminalFreshPoint i 1 =
      ((T.attachTerminal i).after.terminal (Fin.last k), 1) := by
  by_cases hi : T.level i = 1
  · have h := (T.attachTerminal i).exit
    rw [ite_eq_left hi] at h
    rw [← hi, attachTerminalFreshPoint_entry, h]
    rfl
  · rw [attachTerminalFreshPoint, ite_eq_right (Ne.symm hi)]

theorem attachTerminalFreshPoint_legal {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (q : Level) (hq : T.level i ≤ q) :
    legalAddress (T.attachTerminal i).after (T.attachTerminalFreshPoint i q) := by
  let A := T.attachTerminal i
  by_cases he : q = T.level i
  · subst q
    rw [attachTerminalFreshPoint_entry]
    exact (A.keepAddress (i, T.level i)).mpr (Or.inl rfl)
  have h1 : q ≤ (1 : Level) := q.property.2
  have hi : T.level i ≠ 1 := fun h => he (le_antisymm (h.symm ▸ h1) hq)
  have hx := A.exit
  rw [ite_eq_right hi] at hx
  rw [attachTerminalFreshPoint, ite_eq_right he]
  have ht := A.after.ends (Fin.last k)
  rcases lt_or_eq_of_le h1 with hl | hl
  · right
    change A.after.level (A.after.parent (A.after.terminal (Fin.last k))) < q ∧
      q < A.after.level (A.after.terminal (Fin.last k))
    rw [hx.1, A.keepLevel, ht]
    exact ⟨lt_of_le_of_ne hq (Ne.symm he), hl⟩
  · exact Or.inl (hl.trans ht.symm)

theorem attachTerminalFreshPoint_segment {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (q r : Level) (hq : T.level i ≤ q) (hqr : q < r) :
    samePositiveSegment (T.attachTerminal i).after (T.attachTerminalFreshPoint i q)
      (T.attachTerminalFreshPoint i r) := by
  let A := T.attachTerminal i
  have hr : T.level i < r := hq.trans_lt hqr
  have hi : T.level i ≠ (1 : Level) := (hr.trans_le (show r ≤ (1 : Level) from r.property.2)).ne
  have hx := A.exit
  rw [ite_eq_right hi] at hx
  simp only [attachTerminalFreshPoint, Ne.symm hr.ne, ite_false]
  by_cases he : q = T.level i
  · rw [ite_eq_left he]
    refine ⟨hqr, Or.inr ⟨he.trans (A.keepLevel i).symm, ?_, hx.1⟩⟩
    change A.after.terminal (Fin.last k) ≠ 0
    rw [← attachTerminal_keep_root T i]
    exact hx.2.1 0
  · rw [ite_eq_right he]
    exact ⟨hqr, Or.inl rfl⟩

theorem attachTerminalFreshPoint_eq_old {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (q : Level) (hq : T.level i ≤ q) (p : TreeAddress v)
    (he : T.attachTerminalFreshPoint i q = T.attachTerminalOldPoint i p) :
    q = T.level i ∧ p = (i, T.level i) := by
  let A := T.attachTerminal i
  by_cases hs : q = T.level i
  · subst q
    rw [attachTerminalFreshPoint_entry] at he
    exact ⟨rfl, (T.attachTerminalOldPoint_injective i he).symm⟩
  · have h1 : q ≤ (1 : Level) := q.property.2
    have hi : T.level i ≠ 1 := fun h => hs (le_antisymm (h.symm ▸ h1) hq)
    have hx := A.exit
    rw [ite_eq_right hi] at hx
    rw [attachTerminalFreshPoint, ite_eq_right hs] at he
    exact (hx.2.1 p.1 (congrArg Prod.fst he)).elim

end MarkedSkeleton
end SKUpper
