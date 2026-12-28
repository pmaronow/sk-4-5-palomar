module
public import SKUpper.Marked.GenealogySourceLeaves
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Fin.Basic

@[expose] public section
noncomputable section
namespace SKUpper
namespace Subdivision
variable {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)

abbrev pivot := i.castSucc
abbrev keep := (pivot i).succAbove

def level : Fin (v+2) → Level := (pivot i).insertNth q T.level

def parent : Fin (v+2) → Fin (v+2) :=
  (pivot i).insertNth (keep i (T.parent i)) (fun j => if j = i then pivot i else keep i (T.parent j))

@[simp] theorem level_pivot : level T i q (pivot i) = q := Fin.insertNth_apply_same _ _ _
@[simp] theorem level_keep (j) : level T i q (keep i j) = T.level j := Fin.insertNth_apply_succAbove _ _ _ _
@[simp] theorem parent_pivot : parent T i (pivot i) = keep i (T.parent i) := Fin.insertNth_apply_same _ _ _
@[simp] theorem parent_keep (j) : parent T i (keep i j) = if j = i then pivot i else keep i (T.parent j) :=
  Fin.insertNth_apply_succAbove _ _ _ _

theorem keep_zero (hi : i ≠ 0) : keep i 0 = 0 := by
  apply Fin.succAbove_of_castSucc_lt
  exact Fin.castSucc_lt_castSucc_iff.mpr (Fin.pos_iff_ne_zero.mpr hi)

theorem child_ne_root (lo : T.level (T.parent i) < q) (hi : q < T.level i) : i ≠ 0 := by
  rintro rfl
  rw [T.rootParent] at lo
  exact (lt_asymm lo) hi

theorem keep_nonzero (hi : i ≠ 0) {j : Fin (v+1)} (hj : j ≠ 0) : keep i j ≠ 0 :=
  fun h => hj (Fin.succAbove_right_injective (h.trans (keep_zero i hi).symm))

theorem pivot_nonzero (hi : i ≠ 0) : pivot i ≠ 0 := fun h => hi (Fin.ext (congrArg (fun a : Fin (v+2) => a.val) h))

def skeleton (lo : T.level (T.parent i) < q) (hi : q < T.level i) : MarkedSkeleton (v+1) k where
  level := level T i q
  parent := parent T i
  terminal := keep i ∘ T.terminal
  rootLevel := by
    rw [← keep_zero i (child_ne_root T i q lo hi), level_keep, T.rootLevel]
  rootParent := by
    have hn := child_ne_root T i q lo hi
    calc
      parent T i 0 = parent T i (keep i 0) := congrArg _ (keep_zero i hn).symm
      _ = keep i 0 := by rw [parent_keep,ite_eq_right hn.symm,T.rootParent]
      _ = 0 := keep_zero i hn
  parentEarlier := by
    intro j hj
    rcases eq_or_ne j (pivot i) with rfl | hne
    · have hpi := (T.parentEarlier i (child_ne_root T i q lo hi)).1
      have hcast := Fin.castSucc_lt_castSucc_iff.mpr hpi
      rw [parent_pivot, level_keep, level_pivot]
      exact ⟨by change (pivot i).succAbove (T.parent i) < pivot i
                rw [Fin.succAbove_of_castSucc_lt _ _ hcast]
                exact hcast,lo⟩
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hne
      have ha : a ≠ 0 := fun h => hj (h ▸ keep_zero i (child_ne_root T i q lo hi))
      rw [parent_keep,level_keep]
      by_cases h : a = i
      · subst a
        rw [ite_eq_left rfl,level_pivot]
        exact ⟨by rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
                  exact Fin.castSucc_lt_succ,hi⟩
      · rw [ite_eq_right h,level_keep]
        exact ⟨Fin.strictMono_succAbove _ (T.parentEarlier _ ha).1,(T.parentEarlier _ ha).2⟩
  ends := fun a => (level_keep T i q _).trans (T.ends a)
  continues := by
    intro j hj
    rcases eq_or_ne j (pivot i) with rfl | hne
    · exact ⟨keep i i,keep_nonzero i (child_ne_root T i q lo hi) (child_ne_root T i q lo hi),
        by rw [parent_keep,ite_eq_left rfl]⟩
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hne
      rw [level_keep] at hj
      obtain ⟨b,hb,hp⟩ := T.continues a hj
      by_cases e : b = i
      · subst b
        exact ⟨pivot i,pivot_nonzero i (child_ne_root T i q lo hi),by rw [parent_pivot,hp]⟩
      · exact ⟨keep i b,keep_nonzero i (child_ne_root T i q lo hi) hb,by rw [parent_keep,ite_eq_right e,hp]⟩
  occupied := by
    intro j hj
    rcases eq_or_ne j (pivot i) with rfl | hne
    · rw [level_pivot] at hj
      exact ((lt_of_lt_of_le hi (T.level i).property.2).ne hj).elim
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hne
      rw [level_keep] at hj
      obtain ⟨b,hb⟩ := T.occupied a hj
      exact ⟨b,congrArg (keep i) hb⟩

def point (a : TreeAddress v) : TreeAddress (v+1) :=
  (if a.1 = i ∧ a.2 ≤ q then pivot i else keep i a.1, a.2)

end Subdivision
end SKUpper
