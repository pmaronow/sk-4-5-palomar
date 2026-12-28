module
public import SKUpper.Marked.SubdivisionAddresses
public import SKUpper.Marked.SubdivisionAncestry

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
variable {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i)
local notation "J" => skeleton T i q lo hi

private theorem point_lo {a : TreeAddress v} (h : a.1 = i ∧ a.2 ≤ q) : point i q a = (pivot i,a.2) := by
  unfold point; rw [ite_eq_left h]
private theorem point_hi {a : TreeAddress v} (h : ¬ (a.1 = i ∧ a.2 ≤ q)) : point i q a = (keep i a.1,a.2) := by
  unfold point; rw [ite_eq_right h]

private theorem anc_keep_point_imp {j : Fin (v+1)} {a : TreeAddress v}
    (h : onAncestry J (keep i j) (point i q a).1) : onAncestry T j a.1 := by
  by_cases ha : a.1 = i ∧ a.2 ≤ q
  · rw [point,ite_eq_left ha] at h
    rw [ha.1]
    exact ancestry_trans T ((ancestry_keep_pivot_iff T i q lo hi).mp h) (ancestry_parent T i)
  · rw [point,ite_eq_right ha] at h
    exact (ancestry_keep_iff T i q lo hi).mp h

private theorem anc_pivot_point_imp {a : TreeAddress v}
    (h : onAncestry J (pivot i) (point i q a).1) : onAncestry T i a.1 := by
  by_cases ha : a.1 = i ∧ a.2 ≤ q
  · rw [ha.1]
    exact ancestry_refl T i
  · rw [point,ite_eq_right ha] at h
    exact (ancestry_pivot_keep_iff T i q lo hi).mp h

private theorem anc_keep_point_of_ne {j : Fin (v+1)} {a : TreeAddress v}
    (h : onAncestry T j a.1) (hne : j ≠ a.1) : onAncestry J (keep i j) (point i q a).1 := by
  by_cases ha : a.1 = i ∧ a.2 ≤ q
  · rw [point,ite_eq_left ha]
    apply (ancestry_keep_pivot_iff T i q lo hi).2
    rw [← ha.1]
    exact ancestry_parent_of_ne T h hne
  · rw [point,ite_eq_right ha]
    exact ancestry_keep T i q lo hi h

private theorem point_ancestor_iff {a b : TreeAddress v} (ne : a.1 ≠ b.1) :
    onAncestry J (point i q a).1 (point i q b).1 ↔ onAncestry T a.1 b.1 := by
  by_cases ha : a.1 = i ∧ a.2 ≤ q
  · have hb : ¬ (b.1 = i ∧ b.2 ≤ q) := fun h => ne (ha.1.trans h.1.symm)
    rw [point_lo i q ha,point_hi i q hb]
    simpa only [ha.1] using
      (ancestry_pivot_keep_iff T i q lo hi (b:=b.1))
  · change onAncestry J (if _ then _ else _) _ ↔ _
    rw [ite_eq_right ha]
    exact ⟨anc_keep_point_imp T i q lo hi,fun h => anc_keep_point_of_ne T i q lo hi h ne⟩

private theorem point_branch_ne {a b : TreeAddress v} (ne : a.1 ≠ b.1) : (point i q a).1 ≠ (point i q b).1 := by
  simp only [point]
  by_cases ha : a.1 = i ∧ a.2 ≤ q <;> by_cases hb : b.1 = i ∧ b.2 ≤ q
  · exact (ne (ha.1.trans hb.1.symm)).elim
  · rw [ite_eq_left ha,ite_eq_right hb]; exact Fin.ne_succAbove _ _
  · rw [ite_eq_right ha,ite_eq_left hb]; exact Fin.succAbove_ne _ _
  · rw [ite_eq_right ha,ite_eq_right hb]; exact fun h => ne (Fin.succAbove_right_injective h)

private def ancestors {n l : ℕ} (S : MarkedSkeleton n l) (a b : Fin (n+1)) : Set ℝ :=
  {r | ∃ j, onAncestry S j a ∧ onAncestry S j b ∧ r = (S.level j : ℝ)}

private theorem ancestors_nonempty {n l : ℕ} (S : MarkedSkeleton n l) (a b : Fin (n+1)) :
    (ancestors S a b).Nonempty :=
  ⟨_,0,ancestry_root S a,ancestry_root S b,rfl⟩

private theorem ancestors_bounded {n l : ℕ} (S : MarkedSkeleton n l) (a b : Fin (n+1)) :
    BddAbove (ancestors S a b) := by
  refine ⟨1,?_⟩
  rintro _ ⟨j,_,_,rfl⟩
  exact (S.level j).property.2

private theorem common_sup {a b : TreeAddress v}
    (hab : ¬ onAncestry T a.1 b.1) (hba : ¬ onAncestry T b.1 a.1) :
    sSup (ancestors J (point i q a).1 (point i q b).1) = sSup (ancestors T a.1 b.1) := by
  apply le_antisymm
  · apply csSup_le (ancestors_nonempty _ _ _)
    rintro _ ⟨j,ha,hb,rfl⟩
    rcases eq_or_ne j (pivot i) with rfl | hne
    · have hin : (T.level i : ℝ) ∈ ancestors T a.1 b.1 :=
        ⟨i,anc_pivot_point_imp T i q lo hi ha,anc_pivot_point_imp T i q lo hi hb,rfl⟩
      exact (show ((J).level (pivot i) : ℝ) ≤ T.level i from by change (level T i q (pivot i) : ℝ) ≤ T.level i; rw [level_pivot]; exact hi.le).trans
        (le_csSup (ancestors_bounded _ _ _) hin)
    · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hne
      apply le_csSup (ancestors_bounded _ _ _)
      exact ⟨u,anc_keep_point_imp T i q lo hi ha,anc_keep_point_imp T i q lo hi hb,
        congrArg Subtype.val (level_keep T i q u)⟩
  · apply csSup_le (ancestors_nonempty _ _ _)
    rintro _ ⟨j,ha,hb,rfl⟩
    have hja : j ≠ a.1 := fun e => hab (e ▸ hb)
    have hjb : j ≠ b.1 := fun e => hba (e ▸ ha)
    apply le_csSup (ancestors_bounded _ _ _)
    exact ⟨keep i j,anc_keep_point_of_ne T i q lo hi ha hja,anc_keep_point_of_ne T i q lo hi hb hjb,
      congrArg Subtype.val (level_keep T i q j).symm⟩

theorem point_meet (a b : TreeAddress v) :
    addressMeet J (point i q a) (point i q b) = addressMeet T a b := by
  by_cases e : a.1 = b.1
  · rw [addressMeet, addressMeet,ite_eq_left e]
    by_cases ha : a.1 = i ∧ a.2 ≤ q <;> by_cases hb : b.1 = i ∧ b.2 ≤ q
    · rw [point_lo i q ha,point_lo i q hb]; simp only [ite_true]
    · have hbt : q < b.2 := lt_of_not_ge (fun h => hb ⟨e.symm.trans ha.1,h⟩)
      have hbv := e.symm.trans ha.1
      have hanc := (ancestry_pivot_keep_iff T i q lo hi (b:=b.1)).2 (hbv.symm ▸ ancestry_refl T i)
      rw [point_lo i q ha,point_hi i q hb]
      simp only [ite_eq_right (Fin.ne_succAbove _ _),ite_eq_left hanc,
        min_eq_left (ha.2.trans hbt.le)]
    · have hat : q < a.2 := lt_of_not_ge (fun h => ha ⟨e.trans hb.1,h⟩)
      have hav := e.trans hb.1
      have hanc : ¬ onAncestry J (keep i a.1) (pivot i) := by
        intro h
        obtain ⟨n,_,hn⟩ := (ancestry_keep_pivot_iff T i q lo hi).1 h
        have hh := MarkedSkeleton.ascend_val_le T (T.parent i) n
        rw [hn,hav] at hh
        have hp := (T.parentEarlier i (child_ne_root T i q lo hi)).1
        change (T.parent i).val < i.val at hp
        omega
      have hanc' := (ancestry_pivot_keep_iff T i q lo hi (b:=a.1)).2 (hav.symm ▸ ancestry_refl T i)
      rw [point_hi i q ha,point_lo i q hb]
      simp only [ite_eq_right (Fin.succAbove_ne _ _),ite_eq_right hanc,
        ite_eq_left hanc',min_eq_right (hb.2.trans hat.le)]
    · rw [point_hi i q ha,point_hi i q hb]; simp only [e,ite_true]
  · rw [addressMeet,addressMeet,ite_eq_right e,ite_eq_right (point_branch_ne i q e),
      point_ancestor_iff T i q lo hi e,point_ancestor_iff T i q lo hi (Ne.symm e)]
    by_cases hab : onAncestry T a.1 b.1
    · rw [ite_eq_left hab,ite_eq_left hab]; rfl
    · rw [ite_eq_right hab,ite_eq_right hab]
      by_cases hba : onAncestry T b.1 a.1
      · rw [ite_eq_left hba,ite_eq_left hba]; rfl
      · rw [ite_eq_right hba,ite_eq_right hba]
        exact congrArg _ (common_sup T i q lo hi hab hba)

end SKUpper.Subdivision
