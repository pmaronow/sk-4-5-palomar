module
public import WeakClock
public import ImageClock

@[expose] public section

open Set MeasureTheory Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp.WeakClock
noncomputable section

set_option maxHeartbeats 800000
variable {D : Trial} {p q : Level}

def lo (D : Trial) (q : Level) := sSup (clockAnchors D ∩ Iic (q:ℝ))
def hi (D : Trial) (q : Level) := sInf (clockAnchors D ∩ Ici (q:ℝ))
def t (D : Trial) (q : Level) := ((q:ℝ)-lo D q)/(hi D q-lo D q)

theorem compact (D : Trial) : IsCompact (clockAnchors D) := by
  have hs : IsCompact (freeSupport D) :=
    isCompact_univ.of_isClosed_subset Measure.isClosed_support (Set.subset_univ _)
  exact (hs.image continuous_subtype_val).union (Set.toFinite _).isCompact

theorem left (D : Trial) (q : Level) :
    IsGreatest (clockAnchors D ∩ Iic (q:ℝ)) (lo D q) :=
  ((compact D).inter_right isClosed_Iic).isGreatest_sSup ⟨0,by simp [clockAnchors],q.property.1⟩

theorem right (D : Trial) (q : Level) :
    IsLeast (clockAnchors D ∩ Ici (q:ℝ)) (hi D q) :=
  ((compact D).inter_right isClosed_Ici).isLeast_sInf ⟨1,by simp [clockAnchors],q.property.2⟩

theorem lo_le (D : Trial) (q : Level) : lo D q ≤ (q:ℝ) := (left D q).1.2
theorem le_hi (D : Trial) (q : Level) : (q:ℝ) ≤ hi D q := (right D q).1.2

theorem t_unit (D : Trial) (q : Level) : t D q ∈ Icc (0:ℝ) 1 := by
  have hl := lo_le D q
  have hr := le_hi D q
  unfold t
  rcases (hl.trans hr).eq_or_lt with he|h
  · simp [he]
  exact ⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub hr le_rfl)⟩

theorem t_apply (D : Trial) (q : Level) : lo D q + t D q*(hi D q-lo D q) = (q:ℝ) := by
  have hl := lo_le D q
  have hr := le_hi D q
  rcases (hl.trans hr).eq_or_lt with he|h
  · rw [he,sub_self,mul_zero,add_zero]
    exact le_antisymm (he ▸ hl) hr
  rw [t,div_mul_cancel₀ _ (sub_pos.mpr h).ne']
  ring

theorem blend_eq (D : Trial) (q : Level) :
    extendedMean D q = anchorMean D (lo D q) +
      t D q * (anchorMean D (hi D q)-anchorMean D (lo D q)) := by
  unfold extendedMean
  dsimp only
  split
  · next h =>
    have hl := le_antisymm (lo_le D q) ((left D q).2 ⟨h,le_rfl⟩)
    have hr := le_antisymm ((right D q).2 ⟨h,le_rfl⟩) (le_hi D q)
    rw [hl,hr,sub_self,mul_zero,add_zero]
  · rfl

theorem common_or_separated (D : Trial) (h : p ≤ q) :
    hi D p ≤ lo D q ∨ (lo D p = lo D q ∧ hi D p = hi D q) := by
  have h' : (p:ℝ)≤q := h
  by_cases he : (p:ℝ) ≤ lo D q
  · exact Or.inl ((right D p).2 ⟨(left D q).1.1,he⟩)
  have he' : (q:ℝ) ≤ hi D p := by
    by_contra! hk
    apply he
    exact (le_hi D p).trans ((left D q).2 ⟨(right D p).1.1,hk.le⟩)
  refine Or.inr ⟨?_,?_⟩
  · exact le_antisymm ((left D q).2 ⟨(left D p).1.1,(lo_le D p).trans h'⟩)
      ((left D p).2 ⟨(left D q).1.1,(not_le.mp he).le⟩)
  exact le_antisymm ((right D p).2 ⟨(right D q).1.1,h'.trans (le_hi D q)⟩)
    ((right D q).2 ⟨(right D p).1.1,he'⟩)

end
end SKSharp.WeakClock
