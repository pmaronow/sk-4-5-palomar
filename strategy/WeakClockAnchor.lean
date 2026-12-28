module
public import WeakClockCuts

@[expose] public section

open Set MeasureTheory Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp.WeakClock
noncomputable section

set_option maxHeartbeats 800000
variable {D : Trial} {p q : Level}

theorem anchor_mono (h : VarianceMapDomain D) : MonotoneOn (anchorMean D) (Iic 1) := by
  have h₀ : ∀ x : ℝ, anchorMean D x = if x=1 then 1 else realMean D D.profile x := by
    intro x
    by_cases hx : x=0
    · subst x
      have e : realMean D D.profile 0 = 0 := by
        unfold realMean
        rw [projIcc_left]
        exact vectorMeanOverlap_zero D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
      simp [anchorMean,e]
    simp only [anchorMean,ite_eq_right hx,realMean]
    rfl
  intro a _ b hb₁ hab
  rw [h₀,h₀]
  split_ifs with ha hb hb
  · exact le_rfl
  · exact False.elim (hb (le_antisymm hb₁ (ha ▸ hab)))
  · exact (vectorMeanOverlap_nonneg_le_one _ _ _ _ _ _).2
  exact realMeanMono D D.profile h.1 hab

theorem extended_mono (h : VarianceMapDomain D) : Monotone (extendedMean D) := by
  intro p q hpq
  rw [blend_eq D p,blend_eq D q]
  have hlo (r : Level) : lo D r ∈ Iic (1:ℝ) := (lo_le D r).trans r.property.2
  have hhi (r : Level) : hi D r ∈ Iic (1:ℝ) := (right D r).2 ⟨by simp [clockAnchors],r.property.2⟩
  have hr (r : Level) := sub_nonneg.mpr (anchor_mono h (hlo r) (hhi r) ((lo_le D r).trans (le_hi D r)))
  rcases common_or_separated D hpq with he|⟨hl,he⟩
  · linarith only [mul_nonneg (t_unit D q).1 (hr q),anchor_mono h (hhi p) (hlo q) he,
      mul_le_mul_of_nonneg_right (t_unit D p).2 (hr p)]
  have ht : t D p ≤ t D q := by
    rw [t,t,hl,he]
    exact div_le_div_of_nonneg_right (sub_le_sub hpq le_rfl)
      (sub_nonneg.mpr ((lo_le D q).trans (le_hi D q)))
  rw [hl,he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (hr q))

theorem anchor_deviation {ε : ℝ} (he : 0 ≤ ε)
    (hg : ∀ q∈freeSupport D, |expectedSelfOverlap D q-(q:ℝ)|≤ε)
    {x : ℝ} (hx : x∈clockAnchors D) : |anchorMean D x-x|≤ε := by
  by_cases hx₀ : x=0
  · subst x; simpa [anchorMean] using he
  by_cases hx₁ : x=1
  · subst x; simpa [anchorMean] using he
  obtain ⟨r,hr,rfl⟩ := hx.resolve_right (by simp [hx₀,hx₁])
  rw [anchorMean,ite_eq_right hx₁,ite_eq_right hx₀,projIcc_of_mem _ r.property]
  exact hg r hr

theorem extended_deviation {ε : ℝ} (he : 0 ≤ ε)
    (hg : ∀ q∈freeSupport D, |expectedSelfOverlap D q-(q:ℝ)|≤ε)
    (q : Level) : |extendedMean D q-(q:ℝ)|≤ε := by
  have hl := abs_le.mp (anchor_deviation he hg (left D q).1.1)
  have hr := abs_le.mp (anchor_deviation he hg (right D q).1.1)
  obtain ⟨ht,ht'⟩ := t_unit D q
  rw [blend_eq,abs_le]
  have h := sub_nonneg.mpr ht'
  constructor
  · linarith only [t_apply D q,mul_le_mul_of_nonneg_left hl.1 h,mul_le_mul_of_nonneg_left hr.1 ht]
  linarith only [t_apply D q,mul_le_mul_of_nonneg_left hl.2 h,mul_le_mul_of_nonneg_left hr.2 ht]

theorem deviation_le_of_support (h : WeakClock D) {ε : ℝ} (he : 0 ≤ ε)
    (hg : ∀ q∈freeSupport D, |expectedSelfOverlap D q-(q:ℝ)|≤ε) (p : Level) :
    |(varianceMap D p:ℝ)-(p:ℝ)|≤ε := by
  have heq : (varianceMap D p:ℝ)-(p:ℝ) = blend D * (extendedMean D p-(p:ℝ)) := by
    rw [h.2.2.2.2.2.2.2.2.1 p,blend]
    have hs := h.2.2.1.ne'
    field_simp
    unfold scalarSpeed
    ring
  obtain ⟨ht,ht'⟩ := blendRange D h.1.1
  rw [heq,abs_mul,abs_of_nonneg ht]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht'.le).trans (extended_deviation he hg p)

end
end SKSharp.WeakClock
