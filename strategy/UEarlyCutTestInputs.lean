module
public import UEarlyCutError
public import UEarlyDyadicTests
public import UEarlyHeightParts
public import UWindowScale

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

def earlyCutStationarityFactor (D : Trial) (short : Bool) (j : ℕ) (C k : ℝ) : ℝ :=
  67*C*earlyMeanLog D short j k

theorem earlyMeanLog_ge_one (D : Trial) (short : Bool) (j : ℕ) {k : ℝ} (hk : 0 ≤ k) :
    1 ≤ earlyMeanLog D short j k := by
  cases short
  · exact Real.one_le_rpow (upperLogSize_ge_one D.N) hk
  · exact Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg j)) hk

theorem earlyCutStationarityFactor_ge_one (D : Trial) (short : Bool) (j : ℕ) {C k : ℝ}
    (hC : 1 ≤ C) (hk : 0 ≤ k) : 1 ≤ earlyCutStationarityFactor D short j C k := by
  unfold earlyCutStationarityFactor
  have h₁ := earlyMeanLog_ge_one D short j hk
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hC) h₁

set_option maxHeartbeats 2000000 in
theorem early_cut_test_error (D : Trial) (hD : MomentTrial D) {P : Level → ℝ}
    {η : Measure Level} {short : Bool} {j : ℕ}
    {C k b : ℝ} (hC : 1 ≤ C) (hk : 0 ≤ k) (hA : 1 ≤ D.ρ/hardStart D.N)
    (hB : b ≤ (9/4)*radius D.N*(D.ρ/hardStart D.N)^(49/50:ℝ)*(2:ℝ)^j)
    (hCorrected : Integrable (earlyCorrectedMean D P) η)
    (hPrice : (∫ q, |earlyCorrectedMean D P q| ∂η) ≤
      C*earlyMeanLog D short j k*(earlyMeanScale D short j+b*integratedVariance D η))
    (hClock : Integrable (nearClockMismatch D) η ∧
      (∫ q, |nearClockMismatch D q| ∂η) ≤ 64*(radius D.N)^3*(D.ρ/hardStart D.N)^(-(3/250:ℝ))) :
    let A := D.ρ/hardStart D.N
    let r := radius D.N
    let Z := (2:ℝ)^j
    let X := D.ρ*integratedVariance D η/pressureBudget D.N
    Integrable (cutMeanError D P) η ∧
      (∫ q, cutMeanError D P q ∂η) ≤ earlyCutStationarityFactor D short j C k*r^3*
        (A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Z*X+A^(-(10:ℝ))*Z^2) := by
  intro A r Z X
  let c := C*earlyMeanLog D short j k
  let a := A^(-(7/1000:ℝ))
  let f := A^(-(1/50:ℝ))*Z*X
  let z := A^(-(10:ℝ))*Z^2
  let V := integratedVariance D η
  have hr : 0 < r := radius_pos D.positiveSize
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hS : 0 ≤ V := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hX : 0 ≤ X := div_nonneg (mul_nonneg hD.2.2.1.le hS) (pow_nonneg hr.le 4)
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le hC (earlyMeanLog_ge_one D short j hk)
  have hc₀ := zero_le_one.trans hc
  have hAρ : D.ρ = r^2*A := by
    change D.ρ = r^2*(D.ρ/r^2)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  have hId : (fun q => earlyCorrectedMean D P q+nearClockMismatch D q) =
      (fun q => scalarDisplacement D (varianceMap D q)-P (varianceMap D q)) := by
    funext q
    unfold earlyCorrectedMean
    ring
  have hfI : Integrable (cutMeanError D P) η := by
    unfold cutMeanError
    have h := hCorrected.add hClock.1
    change Integrable (fun q => earlyCorrectedMean D P q+nearClockMismatch D q) η at h
    rw [hId] at h
    exact h.abs
  have hRaw := integral_mono hfI (hCorrected.abs.add hClock.1.abs) (fun q => by
    change cutMeanError D P q ≤ |earlyCorrectedMean D P q|+|nearClockMismatch D q|
    rw [cutMeanError,← congrFun hId q]
    exact abs_add_le _ _)
  change (∫ q, cutMeanError D P q ∂η) ≤ ∫ q, |earlyCorrectedMean D P q|+|nearClockMismatch D q| ∂η at hRaw
  rw [integral_add hCorrected.abs hClock.1.abs] at hRaw
  have hScale : earlyMeanScale D short j ≤ r^3*(a+z) := by
    cases short
    · change r^3*A^(-(1/100:ℝ)) ≤ r^3*(a+z)
      have h := Real.rpow_le_rpow_of_exponent_le hA (by norm_num : -(1/100:ℝ)≤ -(7/1000))
      exact mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_right (by unfold z; positivity))) (by positivity)
    · unfold earlyMeanScale a z
      simp only [ite_true]
      change r^3*A^(-(7/1000:ℝ))+r^3*A^(-(10:ℝ))*Z^2 ≤ _
      exact le_of_eq (by ring)
  have hFeed : b*V ≤ (9/4)*r^3*f := by
    refine (mul_le_mul_of_nonneg_right hB hS).trans_eq ?_
    change (9/4)*r*A^(49/50:ℝ)*Z*V =
      (9/4)*r^3*(A^(-(1/50:ℝ))*Z*(D.ρ*V/r^4))
    rw [hAρ]
    have hEx : A^(-(1/50:ℝ))*A = A^(49/50:ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one A]
      rw [← Real.rpow_add hAp]; norm_num
    rw [← hEx]
    field_simp
  have hClock' := hClock.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : -(3/250:ℝ) ≤ -(7/1000))) (by positivity : 0 ≤ 64*r^3))
  have hErr := hRaw.trans (add_le_add (hPrice.trans (mul_le_mul_of_nonneg_left (add_le_add hScale hFeed) hc₀)) hClock')
  refine ⟨hfI,?_⟩
  rw [show earlyCutStationarityFactor D short j C k=67*c by unfold earlyCutStationarityFactor c; ring]
  change _ ≤ 67*c*r^3*(a+f+z)
  change _ ≤ c*(r^3*(a+z)+(9/4)*r^3*f)+64*r^3*a at hErr
  have ha := mul_le_mul_of_nonneg_right hc (show 0 ≤ r^3*a by unfold a; positivity)
  have hf : 0 ≤ c*r^3*f := by unfold f; positivity
  have hz : 0 ≤ c*r^3*z := by unfold z; positivity
  have ha₀ : 0 ≤ c*r^3*a := by unfold a; positivity
  nlinarith only [hErr,ha,ha₀,hf,hz]

set_option maxHeartbeats 1600000 in
theorem early_cut_test_primitive (D : Trial) {i : ℕ} {far : ℝ}
    (hD : MomentTrial D) {P : Level → ℝ} {η : Measure Level} {short : Bool} {j : ℕ} {C k : ℝ}
    (hC : 1 ≤ C) (hk : 0 ≤ k) (hInput : EarlyNearMeanInput D η i far short C k P) :
    let A := D.ρ/hardStart D.N
    let r := radius D.N
    cutVariation P univ ≤ earlyCutStationarityFactor D short j C k*r^2*A^(-(2/3:ℝ)) := by
  intro A r
  have hr : 0 < r := radius_pos D.positiveSize
  have hAp : 0 < A := div_pos hD.2.2.1 (sq_pos_of_pos hr)
  have hK : cutVariation P univ ≤ scalarPrimitiveBV P := by
    unfold cutVariation scalarPrimitiveBV
    exact le_add_of_nonneg_left (Real.sSup_nonneg (by
      rintro _ ⟨p,rfl⟩; exact abs_nonneg _))
  have hM' := physical_clockMass (D := D) D.positiveSize rfl
  have hβ := le_of_lt hD.2.1
  have hM : r^(-(3:ℝ))*A ≤ clockMass D.N D.β D.ρ := by
    rw [hM',Real.rpow_neg hr.le,show r^(3:ℝ)=r^3 by norm_num]
    change (r^3)⁻¹*A ≤ D.β^2*A/r^3
    have hB := mul_le_mul_of_nonneg_right (one_le_pow₀ hβ : 1 ≤ D.β^2) hAp.le
    rw [one_mul] at hB
    exact (show (r^3)⁻¹*A = A/r^3 by ring).le.trans
      (div_le_div_of_nonneg_right hB (by positivity))
  have hPow : (clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) ≤ r^2*A^(-(2/3:ℝ)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hM (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hAp.le,← Real.rpow_mul hr.le]
    norm_num
  have hLog : (if short then 1 else logSize D.N^k) ≤ earlyMeanLog D short j k := by
    cases short
    · exact le_rfl
    · exact earlyMeanLog_ge_one D true j hk
  have hL₀ := zero_le_one.trans (earlyMeanLog_ge_one D short j hk)
  have hC₀ := zero_le_one.trans hC
  have hMap : 0 ≤ (clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) :=
    Real.rpow_nonneg ((show 0 ≤ r^(-(3:ℝ))*A by positivity).trans hM) _
  calc
    _ ≤ _ := hK
    _ ≤ _ := hInput.primitive_price
    _ ≤ C*earlyMeanLog D short j k*(r^2*A^(-(2/3:ℝ))) := by gcongr
    _ ≤ _ := by
      unfold earlyCutStationarityFactor
      have hh : 0 ≤ C*earlyMeanLog D short j k*r^2*A^(-(2/3:ℝ)) := by positivity
      nlinarith only [hh]

end
end SKSharp.UpperFlank
