module
public import WeakClockAnchor
public import EnergyThermalGeometry

@[expose] public section

open Set MeasureTheory Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp.WeakClock
noncomputable section

set_option maxHeartbeats 800000
variable {D : Trial} {p q : Level}

theorem field_pos (hd : VarianceMapDomain D) : 0 < fieldSpeed D.β D.ρ :=
  mul_pos (pow_pos D.positiveBeta _) hd.1

theorem onto {φ : Level → Level} (hc : Continuous φ) (hz : φ 0=0) (ht : φ 1=1) :
    Function.Surjective φ := by
  intro q
  have hq : q∈Icc (φ 0) (φ 1) := by rw [hz,ht]; exact q.property
  obtain ⟨p,_,e⟩ := intermediate_value_Icc (show (0:Level)≤1 from zero_le_one) hc.continuousOn hq
  exact ⟨p,e⟩

theorem extended_zero (D : Trial) : extendedMean D 0 = 0 := by
  simp [extendedMean,clockAnchors,anchorMean]

theorem extended_one (D : Trial) : extendedMean D 1 = 1 := by
  simp [extendedMean,clockAnchors,anchorMean]

theorem of_domain (hd : VarianceMapDomain D) (hN : 2≤D.N) (hρ : D.ρ≤1/2) : WeakClock D := by
  have hF := field_pos hd
  obtain ⟨ha,hs,_⟩ := Energy.thermalSpeed_bounds D (β := D.β) rfl hN hρ
  have h₀ : 0 < D.β^2/4 := by have := D.positiveBeta; positivity
  have hA := h₀.trans_le ha
  have hS := h₀.trans_le hs.1
  have hExt := W.K_S_VarianceMapBasic_extension_8302e257f5f6.main
  obtain ⟨he,hm,_⟩ := varianceMapBasic_of_deps hExt D hd
  have hc : Continuous (varianceMap D) := by
    exact continuous_projIcc.comp
      (((continuous_subtype_val.const_mul _).add ((hExt D hd).1.const_mul _)).div_const _)
  have hz : varianceMap D 0 = 0 := by
    apply Subtype.ext
    rw [hm,extended_zero]
    simp
  have ht : varianceMap D 1 = 1 := by
    apply Subtype.ext
    rw [hm,extended_one]
    change (_*(1:ℝ)+_*1)/_ = 1
    rw [mul_one,mul_one]
    exact div_self hS.ne'
  have hΔ (p q : Level) :
      (varianceMap D q:ℝ)-(varianceMap D p:ℝ) =
        fieldSpeed D.β D.ρ / scalarSpeed D * ((q:ℝ)-(p:ℝ)) +
          incidentVariance D/scalarSpeed D * (extendedMean D q-extendedMean D p) := by
    rw [hm,hm]; ring
  have hL (p q : Level) (h : p<q) :
      fieldSpeed D.β D.ρ / scalarSpeed D * ((q:ℝ)-(p:ℝ)) ≤
        (varianceMap D q:ℝ)-(varianceMap D p:ℝ) := by
    rw [hΔ]
    exact le_add_of_nonneg_right (mul_nonneg (div_pos hA hS).le (sub_nonneg.mpr (extended_mono hd h.le)))
  have hMono : StrictMono (varianceMap D) := by
    intro p q hpq
    change (varianceMap D p:ℝ)<varianceMap D q
    exact sub_pos.mp ((mul_pos (div_pos hF hS) (sub_pos.mpr (show (p:ℝ)<q from hpq))).trans_le
      (hL _ _ hpq))
  have hR (p q : Level) (hpq : p≤q) :
      extendedMean D q-extendedMean D p ≤ scalarSpeed D/incidentVariance D *
        ((varianceMap D q:ℝ)-(varianceMap D p:ℝ)) := by
    rw [hΔ,mul_add,←mul_assoc (scalarSpeed D/incidentVariance D) (incidentVariance D/scalarSpeed D),
      div_mul_div_comm,mul_comm (incidentVariance D),div_self (mul_pos hS hA).ne',one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (div_pos hS hA).le
      (mul_nonneg (div_pos hF hS).le (sub_nonneg.mpr hpq)))
  refine ⟨hd,hA,hS,⟨(StrictMono.orderIsoOfSurjective _ hMono (onto hc hz ht)).toHomeomorph,fun _ => rfl⟩,
    hMono,hz,ht,hL,hm,?_,?_,(div_le_iff₀ hA).mpr (by linarith [hs.2])⟩
  · intro p hp q hq
    rw [←he _ hq,←he _ hp]
    rcases le_total p q with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (extended_mono hd h)),
        abs_of_nonneg (sub_nonneg.mpr (show (varianceMap D p:ℝ) ≤ varianceMap D q from hMono.monotone h))]
      exact hR p q h
    rw [abs_sub_comm,abs_sub_comm (varianceMap D q:ℝ),abs_of_nonneg (sub_nonneg.mpr (extended_mono hd h)),
      abs_of_nonneg (sub_nonneg.mpr (show (varianceMap D q:ℝ) ≤ varianceMap D p from hMono.monotone h))]
    exact hR q p h
  intro q hq
  refine ⟨he q hq,?_,?_⟩
  · simpa only [extended_zero,he q hq,hz,Set.Icc.coe_zero,sub_zero] using
      hR 0 q q.property.1
  rw [hm,he q hq]
  field_simp
  unfold scalarSpeed
  ring

end
end SKSharp.WeakClock
