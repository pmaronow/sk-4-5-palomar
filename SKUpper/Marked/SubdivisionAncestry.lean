module
public import SKUpper.Marked.SubdivisionSkeleton
public import SKUpper.Marked.GenealogyAttach

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
section General
variable {v k : ℕ} (T : MarkedSkeleton v k)

theorem ancestry_of_iterate {j a : Fin (v+1)} {n : ℕ} (h : ascend T j n = a) : onAncestry T a j := by
  by_cases hn : n ≤ v
  · exact ⟨n,hn,h⟩
  have hj := j.isLt
  exact ⟨v,le_rfl,(T.ascend_eq_root j v (by omega)).trans ((T.ascend_eq_root j n (by omega)).symm.trans h)⟩

theorem ancestry_refl (j : Fin (v+1)) : onAncestry T j j := ⟨0,Nat.zero_le _,rfl⟩

theorem ascend_parent (j : Fin (v+1)) (n : ℕ) : ascend T j (n+1) = ascend T (T.parent j) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg T.parent ih

theorem ancestry_parent (j : Fin (v+1)) : onAncestry T (T.parent j) j :=
  ancestry_of_iterate T (n:=1) rfl

theorem ascend_add (j : Fin (v+1)) (a b : ℕ) : ascend T j (a+b) = ascend T (ascend T j a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T.parent ih

theorem ancestry_trans {a b c : Fin (v+1)} (hab : onAncestry T a b) (hbc : onAncestry T b c) :
    onAncestry T a c := by
  obtain ⟨u,_,hu⟩ := hab
  obtain ⟨w,_,hw⟩ := hbc
  exact ancestry_of_iterate T ((ascend_add T c w u).trans ((congrArg (fun j => ascend T j u) hw).trans hu))

theorem ancestry_parent_of_ne {a j : Fin (v+1)} (h : onAncestry T a j) (ne : a ≠ j) :
    onAncestry T a (T.parent j) := by
  obtain ⟨n,_,hn⟩ := h
  cases n with
  | zero => exact (ne hn.symm).elim
  | succ n =>
    exact ancestry_of_iterate T ((ascend_parent T j n).symm.trans hn)

theorem ancestry_root (j : Fin (v+1)) : onAncestry T 0 j := ancestry_of_iterate T (T.ascend_eq_root j j.val le_rfl)

theorem ancestry_map {w l : ℕ} (J : MarkedSkeleton w l) (f : Fin (v+1) → Fin (w+1))
    (step : ∀ j, onAncestry J (f (T.parent j)) (f j)) {a b} (h : onAncestry T a b) :
    onAncestry J (f a) (f b) := by
  obtain ⟨n,hn,rfl⟩ := h
  clear hn
  induction n with
  | zero => exact ancestry_refl J _
  | succ n ih => exact ancestry_trans J (step _) ih

end General

variable {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i)
local notation "J" => skeleton T i q lo hi

private def lower : Fin (v+2) → Fin (v+1) := (pivot i).insertNth (T.parent i) id
private def upper : Fin (v+2) → Fin (v+1) := (pivot i).insertNth i id

private theorem parent_keep_step (j : Fin (v+1)) : onAncestry J (keep i (T.parent j)) (keep i j) := by
  by_cases h : j = i
  · subst j
    have h₁ := ancestry_parent J (pivot i)
    have h₂ := ancestry_parent J (keep i i)
    simp only [skeleton,parent_pivot,parent_keep,ite_true] at h₁ h₂
    exact ancestry_trans J h₁ h₂
  · have e : (J).parent (keep i j) = keep i (T.parent j) := by simp [skeleton,h]
    exact e ▸ ancestry_parent J (keep i j)

theorem ancestry_keep {a b : Fin (v+1)} (h : onAncestry T a b) : onAncestry J (keep i a) (keep i b) :=
  ancestry_map T J (keep i) (parent_keep_step T i q lo hi) h

private theorem lower_step (j : Fin (v+2)) : onAncestry T (lower T i ((J).parent j)) (lower T i j) := by
  rcases eq_or_ne j (pivot i) with rfl | hn
  · simpa only [skeleton,parent_pivot,lower,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,id_eq] using
      ancestry_refl T (T.parent i)
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hn
    by_cases h : j = i
    · subst j
      simpa only [skeleton,parent_keep,ite_true,lower,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,id_eq]
        using ancestry_parent T i
    · simpa only [skeleton,parent_keep,ite_eq_right h,lower,Fin.insertNth_apply_succAbove,id_eq]
        using ancestry_parent T j

private theorem upper_step (j : Fin (v+2)) : onAncestry T (upper i ((J).parent j)) (upper i j) := by
  rcases eq_or_ne j (pivot i) with rfl | hn
  · simpa only [skeleton,parent_pivot,upper,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,id_eq] using
      ancestry_parent T i
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hn
    by_cases h : j = i
    · subst j
      simpa only [skeleton,parent_keep,ite_true,upper,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,id_eq]
        using ancestry_refl T i
    · simpa only [skeleton,parent_keep,ite_eq_right h,upper,Fin.insertNth_apply_succAbove,id_eq]
        using ancestry_parent T j

theorem ancestry_keep_iff {a b : Fin (v+1)} : onAncestry J (keep i a) (keep i b) ↔ onAncestry T a b := by
  refine ⟨fun h => ?_,ancestry_keep T i q lo hi⟩
  simpa only [upper,keep,Fin.insertNth_apply_succAbove,id_eq] using
    ancestry_map J T (upper i) (upper_step T i q lo hi) h

theorem ancestry_pivot_keep_iff {b : Fin (v+1)} : onAncestry J (pivot i) (keep i b) ↔ onAncestry T i b := by
  constructor
  · intro h
    simpa only [upper,keep,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,id_eq] using
      ancestry_map J T (upper i) (upper_step T i q lo hi) h
  · intro h
    apply ancestry_trans J _ (ancestry_keep T i q lo hi h)
    simpa only [skeleton,parent_keep,ite_true] using ancestry_parent J (keep i i)

theorem ancestry_keep_pivot_iff {a : Fin (v+1)} : onAncestry J (keep i a) (pivot i) ↔ onAncestry T a (T.parent i) := by
  constructor
  · intro h
    simpa only [lower,keep,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,id_eq] using
      ancestry_map J T (lower T i) (lower_step T i q lo hi) h
  · intro h
    apply ancestry_trans J (ancestry_keep T i q lo hi h)
    simpa only [skeleton,parent_pivot] using ancestry_parent J (pivot i)

end SKUpper.Subdivision
