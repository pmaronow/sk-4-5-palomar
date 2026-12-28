module
public import SKUpper.Marked.SubdivisionAddresses

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
variable {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i)
local notation "J" => skeleton T i q lo hi

theorem interpolate_legal {a b : TreeAddress v} (ha : legalAddress T a) (hb : legalAddress T b)
    (hs : samePositiveSegment T a b) {r : Level} (hl : a.2 < r) (hr : r ≤ b.2) :
    legalAddress T (b.1,r) := by
  have htop : b.2 ≤ T.level b.1 := hb.elim (fun h => h.le) (fun h => h.2.le)
  have low : T.level (T.parent b.1) < r := by
    rcases hs.2 with h | ⟨hp,hn,he⟩
    · rw [← h]
      rcases ha with ea | ea
      · have : a.2 < T.level a.1 := hl.trans_le (hr.trans (h.symm ▸ htop))
        exact (this.ne ea).elim
      · exact ea.1.trans hl
    · rw [he,← hp]
      exact hl
  rcases (hr.trans htop).eq_or_lt with e | h
  · exact Or.inl e
  · exact Or.inr ⟨low,h⟩

theorem interpolate_lower {a b : TreeAddress v} (hs : samePositiveSegment T a b) {r : Level}
    (h : a.2 < r) : samePositiveSegment T a (b.1,r) := ⟨h,hs.2⟩

theorem interpolate_upper (b : TreeAddress v) {r : Level} (hr : r < b.2) :
    samePositiveSegment T (b.1,r) b := ⟨hr,Or.inl rfl⟩

theorem segment_half {a b : TreeAddress v} (ha : legalAddress T a) (hb : legalAddress T b)
    (h : samePositiveSegment T a b) (half : b.2 ≤ q ∨ q ≤ a.2) :
    samePositiveSegment J (point i q a) (point i q b) := by
  refine ⟨h.1,?_⟩
  by_cases he : a.1 = b.1
  · by_cases e : a.1 = i
    · have e' := he.symm.trans e
      by_cases hq : b.2 ≤ q
      · left
        simp only [point,ite_eq_left (And.intro e (h.1.le.trans hq)),ite_eq_left (And.intro e' hq)]
      · have hqa := half.resolve_left hq
        by_cases eq : a.2 = q
        · right
          have hpa : a.1 = i ∧ a.2 ≤ q := ⟨e,eq.le⟩
          have hpb : ¬ (b.1 = i ∧ b.2 ≤ q) := fun h => hq h.2
          simp only [point,ite_eq_left hpa,ite_eq_right hpb,skeleton,level_pivot]
          refine ⟨eq,keep_nonzero i (child_ne_root T i q lo hi) (e' ▸ child_ne_root T i q lo hi),?_⟩
          rw [parent_keep,ite_eq_left e']
        · left
          have hpa : ¬ (a.1 = i ∧ a.2 ≤ q) := fun h => eq (le_antisymm h.2 hqa)
          have hpb : ¬ (b.1 = i ∧ b.2 ≤ q) := fun h => hq h.2
          simp only [point,ite_eq_right hpa,ite_eq_right hpb]
          exact congrArg _ he
    · left
      have e' : b.1 ≠ i := fun hb => e (he.trans hb)
      have ha' : ¬ (a.1 = i ∧ a.2 ≤ q) := fun h => e h.1
      have hb' : ¬ (b.1 = i ∧ b.2 ≤ q) := fun h => e' h.1
      simp only [point,ite_eq_right ha',ite_eq_right hb']
      exact congrArg _ he
  · obtain ⟨hlevel,hn,hpar⟩ := h.2.resolve_left he
    have pa : point i q a = (keep i a.1,a.2) := by
      change point i q (a.1,a.2) = _
      rw [hlevel,point_vertex T i q hi]
    rw [pa]
    by_cases e : b.1 = i
    · have upper : b.2 ≤ q := by
        rcases half with h | h
        · exact h
        · have e' : a.2 = T.level (T.parent i) := by rw [← e,hpar,hlevel]
          exact (lo.not_ge (e' ▸ h)).elim
      have pb : b.1 = i ∧ b.2 ≤ q := ⟨e,upper⟩
      right
      simp only [point,ite_eq_left pb,skeleton,level_keep,parent_pivot]
      exact ⟨hlevel,pivot_nonzero i (child_ne_root T i q lo hi),congrArg (keep i) (e ▸ hpar)⟩
    · right
      have pb : ¬ (b.1 = i ∧ b.2 ≤ q) := fun p => e p.1
      simp only [point,ite_eq_right pb,skeleton,level_keep,parent_keep,ite_eq_right e]
      exact ⟨hlevel,keep_nonzero i (child_ne_root T i q lo hi) hn,congrArg (keep i) hpar⟩

end SKUpper.Subdivision
