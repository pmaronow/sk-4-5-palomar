module
public import Upper
public import URobustStablePower

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section

def stableBridgeTime (n : ℕ) : ℝ := (n:ℝ)^(-(1/6-1/100000:ℝ))

private theorem eventuallyClipAt {C d : ℝ} (hc : 0 < C) (hd : 0 ≤ d) :
    ∀ᶠ n : ℕ in atTop, C*logSize n^d ≤ (n:ℝ)^(1/10000000:ℝ) := by
  obtain ⟨N,hN⟩ := native.decay d (1/10000000) (1/C) hd (by norm_num) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨hn',hle⟩ := hN n hn
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  change logSize n^d*(n:ℝ)^(-(1/10000000:ℝ)) ≤ _ at hle
  rw [Real.rpow_neg hn0.le,← div_eq_mul_inv] at hle
  have h := (div_le_div_iff₀ (Real.rpow_pos_of_pos hn0 _) hc).mp hle
  rwa [mul_comm,one_mul] at h

theorem robustStableTrial {β : ℝ} (hβ : 1 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ O : Trial, O.N = n → O.β = β →
    O.s = scheduledFloor n β → stableBridgeTime n ≤ O.ρ → O.ρ < 1 → Ordinary O →
    O.ρ * defect O ≤ 5 * pressureBudget n * (O.ρ / hardStart n)^(-(1/1000000:ℝ)) := by
  obtain ⟨C,hC,nC,hc⟩ := native.stable β hβ
  obtain ⟨B,hB,nB,hb⟩ := native.trace.2.2 β hβ
  filter_upwards [eventually_ge_atTop (max 2 (max nC nB)),
    eventuallyClipAt hC hC.le, eventuallyClipAt hB hB.le,
    eventuallyClipAt hB (show (0:ℝ) ≤ 0 by rfl),
    eventuallyClipAt (zero_lt_one.trans hβ) (show (0:ℝ) ≤ 0 by rfl)] with n hn hC' hB' hB'' ht
  intro O hN hβO hs hρ h1 hord
  subst n
  have hn1 : 1 ≤ (O.N:ℝ) := by exact_mod_cast (show 1 ≤ O.N by omega)
  have hstable : StableOrdinary O := by
    refine ⟨hβO.symm ▸ hβ,by omega,by rw [hβO,hs],⟨?_,h1⟩,hord⟩
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (show -(1/6:ℝ) ≤ -(1/6-1/100000:ℝ)
      by norm_num)).trans hρ
  obtain ⟨hw,_,hd⟩ := hc O (by omega) hβO hstable
  have hh := hb O (by omega) hβO hstable
  simp only [Real.rpow_zero,mul_one] at hB'' ht
  have hn0 := zero_lt_one.trans_le hn1
  have hr : 0 < O.ρ := (stableTimeRange O hstable).1
  have hd0 : 0 ≤ defect O :=
    QuantitativePaper.vectorInterpolationDefect_nonneg O.positiveSize
      O.profile.val O.s O.β (oldTime O) (oldTimeBound O)
  have hp : pressureBudget O.N = (O.N:ℝ)^(-(4/5:ℝ)) := by
    unfold pressureBudget endpointWidth
    rw [← Real.rpow_mul_natCast hn0.le]
    norm_num
  have hw0 : 0 ≤ 1 + rootWidthTerm β O.profile.val / O.s := by
    have h0 : 0 ≤ rootWidthTerm β O.profile.val := by
      have he : 0 ≤ scalarExcess β O.profile.val := by
        unfold scalarExcess
        apply sub_nonneg.mpr
        rw [Paper.parisiPDEValue_eq_finiteStep β (zero_lt_one.trans hβ).ne' 0]
        exact Paper.parisiValue_le_parisiPDEFunctional β (zero_lt_one.trans hβ).ne' 0 _
      unfold rootWidthTerm
      positivity
    exact add_nonneg zero_le_one (div_nonneg h0 O.floorRange.1.le)
  have hratio : 0 ≤ defectRatio O := by unfold defectRatio; rw [hp]; positivity
  rw [hp] at hd ⊢
  apply robustStablePower hn1 hρ h1.le ht hd0 (W := 1 + rootWidthTerm β O.profile.val / O.s)
  · exact hd.trans (mul_le_mul_of_nonneg_right hC' (by positivity))
  · have hw' := hw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity))
    unfold defectRatio at hw'
    rwa [hp] at hw'
  · have h0 : 0 ≤ ((O.N:ℝ) * O.s)⁻¹ +
        (1 + rootWidthTerm β O.profile.val / O.s) / ((O.N:ℝ) * O.ρ) :=
      add_nonneg (inv_nonneg.mpr (mul_nonneg hn0.le O.floorRange.1.le))
        (div_nonneg hw0 (by positivity))
    have hh' := hh.trans (add_le_add (mul_le_mul_of_nonneg_right hB'' (by positivity))
      (mul_le_mul_of_nonneg_right hB' h0))
    change O.s = (O.N:ℝ)^(-(4/25:ℝ)) / β at hs
    rw [← hs]
    exact hh'

end
end SKSharp
