module
public import SKUpper.Marked.SubdivisionSkeleton

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
variable {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i)
local notation "J" => skeleton T i q lo hi

theorem point_time (a : TreeAddress v) : (point i q a).2 = a.2 := rfl

theorem point_pivot : point i q (i,q) = (pivot i,q) := by simp [point]
include hi in
theorem point_vertex (j : Fin (v+1)) : point i q (j,T.level j) = (keep i j,T.level j) := by
  by_cases he : j = i
  · subst j
    simp [point,not_le.mpr hi]
  · simp [point,he]

theorem point_injective : Function.Injective (point i q) := by
  rintro ⟨a,r⟩ ⟨b,s⟩ e
  have hr := congrArg Prod.snd e
  change r = s at hr
  subst s
  have hf := congrArg Prod.fst e
  change (if a = i ∧ r ≤ q then pivot i else keep i a) = (if b = i ∧ r ≤ q then pivot i else keep i b) at hf
  by_cases ha : a = i ∧ r ≤ q <;> by_cases hb : b = i ∧ r ≤ q
  · exact Prod.ext (ha.1.trans hb.1.symm) rfl
  · exact (Fin.ne_succAbove (pivot i) b (by rw [ite_eq_left ha,ite_eq_right hb] at hf; exact hf)).elim
  · exact (Fin.succAbove_ne (pivot i) a (by rw [ite_eq_right ha,ite_eq_left hb] at hf; exact hf)).elim
  · exact Prod.ext (Fin.succAbove_right_injective (by simpa only [ha,hb,ite_true,ite_false] using hf)) rfl

theorem point_legal {a : TreeAddress v} (ha : legalAddress T a) : legalAddress J (point i q a) := by
  obtain ⟨j,r⟩ := a
  change r = T.level j ∨ T.level (T.parent j) < r ∧ r < T.level j at ha
  by_cases h : j = i
  · subst j
    by_cases hr : r ≤ q
    · have hlow : T.level (T.parent i) < r := by
        rcases ha with h | h
        · exact ((not_le.mpr hi) (h ▸ hr)).elim
        · exact h.1
      change _ = _ ∨ _ < _ ∧ _ < _
      simp only [point, true_and, hr, ite_true, skeleton,parent_pivot,level_keep,level_pivot]
      exact hr.eq_or_lt.elim Or.inl (fun h => Or.inr ⟨hlow,h⟩)
    · change _ = _ ∨ _ < _ ∧ _ < _
      simp only [point, true_and, hr, ite_false, skeleton,parent_keep,ite_true,level_keep,level_pivot]
      exact ha.elim Or.inl (fun h => Or.inr ⟨lt_of_not_ge hr,h.2⟩)
  · change _ = _ ∨ _ < _ ∧ _ < _
    simpa only [point,h,false_and,ite_false,skeleton,parent_keep,level_keep] using ha

private def childSlot (i : Fin (v+1)) : Fin (v+1) ↪ Fin (v+2) :=
  (pivot i).succAboveEmb.trans (Equiv.swap (keep i i) (pivot i)).toEmbedding

private theorem childSlot_at : childSlot i i = pivot i := Equiv.swap_apply_left _ _
private theorem childSlot_other {j : Fin (v+1)} (h : j ≠ i) : childSlot i j = keep i j :=
  Equiv.swap_apply_of_ne_of_ne (fun e => h (Fin.succAbove_right_injective e)) (Fin.succAbove_ne _ _)

private theorem childSlot_zero (hn : i ≠ 0) : childSlot i 0 = 0 :=
  (childSlot_other i hn.symm).trans (keep_zero i hn)

private theorem childSlot_eq_zero_iff (hn : i ≠ 0) (j : Fin (v+1)) : childSlot i j = 0 ↔ j = 0 :=
  ⟨fun e => (childSlot i).injective (e.trans (childSlot_zero i hn).symm),fun e => e ▸ childSlot_zero i hn⟩

private theorem parent_childSlot (j : Fin (v+1)) : parent T i (childSlot i j) = keep i (T.parent j) := by
  by_cases h : j = i
  · subst j; rw [childSlot_at,parent_pivot]
  · rw [childSlot_other _ h,parent_keep,ite_eq_right h]

private theorem childSlot_exhaust (x : Fin (v+2)) : (∃ j, childSlot i j = x) ∨ x = keep i i := by
  rcases eq_or_ne x (pivot i) with rfl | h
  · exact Or.inl ⟨i,childSlot_at _⟩
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  by_cases hj : j = i
  · exact Or.inr (congrArg (keep i) hj)
  · exact Or.inl ⟨j,childSlot_other _ hj⟩

theorem outgoing_keep (a : Fin (v+1)) : outgoingCount J (keep i a) = outgoingCount T a := by
  classical
  have hn := child_ne_root T i q lo hi
  have sets :
      (Finset.univ.filter (fun j : Fin (v+2) => j ≠ 0 ∧ (J).parent j = keep i a)) =
        (Finset.univ.filter (fun j : Fin (v+1) => j ≠ 0 ∧ T.parent j = a)).map (childSlot i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
    rcases childSlot_exhaust i j with ⟨u,rfl⟩ | rfl
    · change (_ ≠ 0 ∧ parent T i (childSlot i u) = keep i a) ↔ _
      rw [parent_childSlot]
      simp only [ne_eq,childSlot_eq_zero_iff i hn,keep,Fin.succAbove_right_inj,EmbeddingLike.apply_eq_iff_eq]
      constructor
      · exact fun h => ⟨u,h,rfl⟩
      · rintro ⟨_,h,rfl⟩
        exact h
    · change (_ ≠ 0 ∧ parent T i (keep i i) = keep i a) ↔ _
      rw [parent_keep,ite_eq_left rfl]
      constructor
      · exact fun h => (Fin.ne_succAbove _ _ h.2).elim
      · rintro ⟨j,_,e⟩
        by_cases hj : j = i
        · subst j; rw [childSlot_at] at e; exact (Fin.ne_succAbove _ _ e).elim
        · rw [childSlot_other _ hj] at e
          exact (hj (Fin.succAbove_right_injective e)).elim
  have terms : (Finset.univ.filter (fun b : Fin k => (J).terminal b = keep i a)) =
      Finset.univ.filter (fun b : Fin k => T.terminal b = a) := by
    ext b; simp [skeleton,keep]
  unfold outgoingCount
  rw [sets, Finset.card_map,terms]

theorem outgoing_pivot : outgoingCount J (pivot i) = 1 := by
  classical
  have hn := child_ne_root T i q lo hi
  have sets : (Finset.univ.filter (fun j : Fin (v+2) => j ≠ 0 ∧ (J).parent j = pivot i)) = {keep i i} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    change (j ≠ 0 ∧ parent T i j = pivot i) ↔ j = keep i i
    rcases eq_or_ne j (pivot i) with rfl | h
    · rw [parent_pivot]
      exact ⟨fun h => (Fin.succAbove_ne _ _ h.2).elim,fun h => (Fin.ne_succAbove _ _ h).elim⟩
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq h
    rw [parent_keep]
    by_cases hb : b = i
    · subst b
      rw [ite_eq_left rfl]
      exact ⟨fun _ => rfl,fun _ => ⟨keep_nonzero i hn hn,rfl⟩⟩
    · rw [ite_eq_right hb]
      exact ⟨fun h => (Fin.succAbove_ne _ _ h.2).elim,fun h => (hb (Fin.succAbove_right_injective h)).elim⟩
  have terms : (Finset.univ.filter (fun b : Fin k => (J).terminal b = pivot i)) = ∅ := by
    ext b; simp [skeleton,keep,Fin.succAbove_ne]
  simp [outgoingCount,sets,terms]

end SKUpper.Subdivision
