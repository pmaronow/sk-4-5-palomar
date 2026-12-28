module
public import EnergyThermalPrice
public import UActualClock

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology

namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 675000
set_option backward.isDefEq.respectTransparency false

theorem mean_le_clock_on_support (D : Trial) (h : VarianceClockGeometry D)
    {p : Level} (hp : p ∈ freeSupport D) : expectedSelfOverlap D p ≤ 16*(p:ℝ) := by
  have hb := thermalClock_upper D h p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hAnchor,hA⟩ := h
  have hφ := (varianceMap D p).property.1
  calc
    _ ≤ (scalarSpeed D/incidentVariance D)*(varianceMap D p:ℝ) := (hAnchor p hp).2.1
    _ ≤ 4*(varianceMap D p:ℝ) := mul_le_mul_of_nonneg_right hA hφ
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring)

private theorem freeSupport_hits_CDF_increase (D : Trial)
    {p u : Level} (hpu : p ≤ u) (hCDF : cdf D p < cdf D u) :
    ∃ q ∈ Ioc p u, q ∈ freeSupport D := by
  let ν := freeMeasure D
  have hSet : Ioi p = Ioi u ∪ Ioc p u := by
    ext q
    change p < q ↔ u < q ∨ p < q ∧ q ≤ u
    constructor
    · intro hp
      rcases le_or_gt q u with h | h
      · exact Or.inr ⟨hp,h⟩
      · exact Or.inl h
    · rintro (h | ⟨h,_⟩)
      · exact hpu.trans_lt h
      · exact h
  have hpos : 0 < ν (Ioc p u) := by
    by_contra! hn
    have h0 : ν (Ioc p u) = 0 := le_antisymm hn bot_le
    have he : ν (Ioi p) = ν (Ioi u) := by
      rw [hSet]
      refine le_antisymm ((measure_union_le _ _).trans_eq ?_) (measure_mono subset_union_left)
      rw [h0,add_zero]
    have ht : ν.real (Ioi p) = ν.real (Ioi u) := congrArg ENNReal.toReal he
    change (freeMeasure D).real (Ioi p) = (freeMeasure D).real (Ioi u) at ht
    rw [Thermal.freeMeasure_tailMass,Thermal.freeMeasure_tailMass] at ht
    linarith only [hCDF,ht]
  exact ν.nonempty_inter_support_of_pos hpos

theorem mean_le_cutoff_of_rootWidth (D : Trial) (h : VarianceClockGeometry D)
    {Δ C v : ℝ} (hC : 1 ≤ C) (hv : 0 < v) (hΔ : Δ ≤ v)
    (hRoot : RootWidthComparison D Δ C)
    (hMean : Monotone (expectedSelfOverlap D))
    (hUnit : ∀ p, expectedSelfOverlap D p ≤ 1) :
    ∀ p : Level, expectedSelfOverlap D p ≤ (64*C^2)*max (p:ℝ) v := by
  intro p
  let m := max (p:ℝ) v
  let u := 4*C^2*m
  have hm : 0 < m := hv.trans_le (le_max_right _ _)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hp : (p:ℝ) ≤ m := le_max_left _ _
  have hδ : Δ ≤ m := hΔ.trans (le_max_right _ _)
  have hCm : m ≤ C*m := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hm.le
  have hC₂ : 1 ≤ C^2 := one_le_pow₀ hC
  have hu₀ : 0 < u := by unfold u; positivity
  have hmu : m ≤ u := by
    unfold u
    nlinarith only [mul_nonneg (sub_nonneg.mpr hC₂) hm.le,hm.le]
  by_cases hu : u ≤ 1
  · let U : Level := ⟨u,hu₀.le,hu⟩
    have hpU : p ≤ U := hp.trans hmu
    have hUpper := (hRoot.1 p p.property).1
    have hLower := (hRoot.1 U U.property).2
    have hP : cdf D p ≤ 2*C*m := hUpper.trans
      ((mul_le_mul_of_nonneg_left (add_le_add hp hδ) hC₀.le).trans_eq (by ring))
    have hU : 3*C*m ≤ cdf D U := by
      change u ≤ C*(cdf D U+Δ) at hLower
      have hL : C*(3*C*m) ≤ C*cdf D U := by
        unfold u at hLower
        nlinarith only [hLower,mul_le_mul_of_nonneg_left (hδ.trans hCm) hC₀.le]
      exact (mul_le_mul_iff_right₀ hC₀).mp hL
    have hStrict : cdf D p < cdf D U := hP.trans_lt
      ((by nlinarith only [mul_pos hC₀ hm] : 2*C*m < 3*C*m).trans_le hU)
    obtain ⟨q,hq,hqS⟩ := freeSupport_hits_CDF_increase D hpU hStrict
    calc
      _ ≤ expectedSelfOverlap D q := hMean hq.1.le
      _ ≤ 16*(q:ℝ) := mean_le_clock_on_support D h hqS
      _ ≤ (64*C^2)*m := (mul_le_mul_of_nonneg_left (show (q:ℝ) ≤ u from hq.2) (by norm_num))
        |>.trans_eq (by unfold u; ring)
  · refine (hUnit p).trans ((le_of_lt (lt_of_not_ge hu)).trans ?_)
    unfold u
    nlinarith only [mul_nonneg (sq_nonneg C) hm.le]

end
end SKSharp.Energy
