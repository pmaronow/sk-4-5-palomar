module
public import SX.Short.Statements.Mask
public import UEarlyShortActualMaskSum

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp SKSharp.UpperFlank

private theorem primitive_cut_bound {D : Trial} (hD : MomentTrial D) {P : Level → ℝ}
    {C k : ℝ} (m : ℕ) (hC : 1 ≤ C) (hk : 0 ≤ k)
    (hprice : scalarPrimitiveBV P ≤ C*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ))) :
    let A := D.ρ/hardStart D.N
    let r := radius D.N
    cutVariation P univ ≤ earlyCutStationarityFactor D true m C k*r^2*A^(-(2/3:ℝ)) := by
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
  have hLog : 1 ≤ earlyMeanLog D true m k := earlyMeanLog_ge_one D true m hk
  have hL₀ := zero_le_one.trans hLog
  have hC₀ := zero_le_one.trans hC
  have hMap : 0 ≤ (clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) :=
    Real.rpow_nonneg ((show 0 ≤ r^(-(3:ℝ))*A by positivity).trans hM) _
  calc
    _ ≤ _ := hK
    _ ≤ _ := hprice
    _ ≤ C*earlyMeanLog D true m k*(r^2*A^(-(2/3:ℝ))) :=
      mul_le_mul (le_mul_of_one_le_right hC₀ hLog) hPow hMap (mul_nonneg hC₀ hL₀)
    _ ≤ _ := by
      unfold earlyCutStationarityFactor
      have hh : 0 ≤ C*earlyMeanLog D true m k*r^2*A^(-(2/3:ℝ)) := by positivity
      nlinarith only [hh]

public theorem ShortMaskCut : SKSharp.ShortMaskCutStatement := by
  unfold SKSharp.ShortMaskCutStatement
  intro s n x P C k hC hk hsrc m hcap
  obtain ⟨hN, hB, hR, -⟩ := x.time
  have hN2 : 2 ≤ x.O.N := by rw [hN]; exact x.size
  have hρO : hardStart x.O.N ≤ x.O.ρ := by rw [hN, hR]; exact x.hρ
  have hρ' : x.O.ρ ≤ 1/2 := by rw [hR]; exact x.ht
  have hβ : 1 < x.O.β := by rw [hB]; exact s.beta
  have hMom : MomentTrial x.D :=
    ⟨hN2, hβ, x.penalty.1, (native.slope.1 x.D (trialCenter x.O) x.penalty).2⟩
  obtain ⟨clock, -⟩ := trialCenterClock x.O x.D hρO hN2 hρ' x.penalty
  have hη₀ : x.η₀ ≤ freeMeasure x.D := x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  have hpiece : x.piece m ≤ freeMeasure x.D :=
    (shortMeanSelected_dom (x.slice m) x.r x.A x.d m).trans (hcap.sub.trans hη₀)
  have hClock : Integrable (nearClockMismatch x.D) (x.piece m) ∧
      (∫ q, |nearClockMismatch x.D q| ∂x.piece m) ≤
        64*(radius x.D.N)^3*(x.D.ρ/hardStart x.D.N)^(-(3/250:ℝ)) :=
    early_clockMismatch_price x.O x.μ x.ordinary x.penalty hN2 hρO clock hpiece
  have hcor : x.Correct P C k (x.slice m) m (x.ceiling m/2) := hsrc.total _ _ _ hcap
  obtain ⟨hI, hPr⟩ := hcor
  obtain ⟨hEint, hEst⟩ := early_cut_test_error (η := x.piece m) (short := true) (j := m)
    (b := x.ceiling m/2) x.D hMom hC hk x.one hcap.upper hI hPr hClock
  unfold SKSharp.ShortCase.Cut
  intro F Z X
  refine ⟨hEint, ?_, ?_, ?_⟩
  · exact primitive_cut_bound hMom m hC hk hsrc.primitive.price
  · exact integral_nonneg fun q => abs_nonneg _
  · exact hEst

end SKSharp.Short.Proofs
