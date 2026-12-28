module
public import UCapAnchor
public import ULongExtraScale

@[expose] public section

open SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem pressureClock_cubic_bound {r A M : ℝ} (hr : 0 < r) (hA : 0 < A)
    (hM : r^(-(3:ℝ))*A ≤ M) :
    (r^2*A)*M^(-(2/3:ℝ)) ≤ r^4*A^(1/3:ℝ) := by
  have hBase : 0 < r^(-(3:ℝ))*A := by positivity
  calc
    _ ≤ (r^2*A)*(r^(-(3:ℝ))*A)^(-(2/3:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hBase hM (by norm_num)) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) hA.le,← Real.rpow_mul hr.le]
      have hr' : r^((-(3:ℝ))*(-(2/3:ℝ))) = r^2 := by norm_num
      rw [hr']
      have h : A*A^(-(2/3:ℝ)) = A^(1/3:ℝ) := by
        calc
          _ = A^(1:ℝ)*A^(-(2/3:ℝ)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hA,show (1:ℝ)+ -(2/3) = 1/3 by norm_num]
      linear_combination r^4*h

set_option maxHeartbeats 1750000 in
theorem capped_assigned_scale {r A β v m R : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hβ : 1 ≤ β) (hv₁ : v ≤ 1) (hm : 0 ≤ m ∧ m ≤ 2*v)
    (hV : rankWidth r A ≤ v) (hR : R ≤ 8146*(r^2*A^(-(253/125:ℝ)))) :
    let H := rankWidth r A
    let δ := H*A^(-(51/100:ℝ))
    let M := β^2*A/r^3
    let c := 3*v/H
    let P := r^4*A^(-(1/250:ℝ))
    let C := 3072*(Real.log (1+β^2)+2)+4096+16*8146
    (r^2*A)*((1024*c/(M*v))*Real.log (1+m*H^2*(M*v)/(512*c))+
      512*(c*δ/(2*(M*v)))^(2/3:ℝ)*m^(1/3:ℝ)+(16*H^2/δ^2)*R) ≤ C*(1+Real.log A)*P := by
  intro H δ M c P C
  let ρ := r^2*A
  let L := 1+Real.log A
  have hAp := zero_lt_one.trans_le hA
  have hβp := zero_lt_one.trans_le hβ
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hv := hH.trans_le hV
  have hM : 0 < M := by unfold M; positivity
  have hc : 0 < c := by unfold c; positivity
  have hP : 0 < P := by unfold P; positivity
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg hA)
  have hM' : r^(-(3:ℝ))*A ≤ M := by
    rw [Real.rpow_neg hr.le,show r^(3:ℝ)=r^3 by norm_num]
    unfold M
    have hB := mul_le_mul_of_nonneg_right (one_le_pow₀ hβ : 1 ≤ β^2) hAp.le
    rw [one_mul] at hB
    exact (show (r^3)⁻¹*A = A/r^3 by ring).le.trans
      (div_le_div_of_nonneg_right hB (by positivity))
  have hMH : ρ/(M*H) ≤ P := long_clock_span_price hr hAp rfl hM'
  have hNoiseCoef : ρ*(1024*c/(M*v)) ≤ 3072*P := by
    have he : ρ*(1024*c/(M*v)) = 3072*(ρ/(M*H)) := by
      unfold c
      field_simp [hM.ne',hv.ne',hH.ne']; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hMH (by norm_num)
  have hH3 : H^3*M = β^2*A^(253/250:ℝ) := by
    unfold H rankWidth M
    rw [mul_pow,← Real.rpow_natCast (A^(1/250:ℝ)) 3,← Real.rpow_mul hAp.le]
    have he : A^((1/250:ℝ)*(3:ℕ))*A = A^(253/250:ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one A]
      rw [← Real.rpow_add hAp]
      norm_num
    rw [← he]
    field_simp
  have hArg : m*H^2*(M*v)/(512*c) ≤ β^2*A^2 := by
    have he : m*H^2*(M*v)/(512*c) = (m/1536)*(H^3*M) := by
      unfold c
      field_simp [hv.ne',hH.ne']; ring
    rw [he,hH3]
    have hm' : m/1536 ≤ 1 := by linarith only [hm.2,hv₁]
    refine (mul_le_of_le_one_left (by positivity) hm').trans ?_
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (253/250:ℝ)≤2)).trans_eq
      (by norm_num)) (sq_nonneg _)
  have hLog₀ : 0 ≤ Real.log (1+m*H^2*(M*v)/(512*c)) := Real.log_nonneg (le_add_of_nonneg_right (by positivity [hm.1]))
  have hlogβ : 0 ≤ Real.log (1+β^2) := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  have hLog : Real.log (1+m*H^2*(M*v)/(512*c)) ≤ (Real.log (1+β^2)+2)*L := by
    have hU : 1+m*H^2*(M*v)/(512*c) ≤ (1+β^2)*A^2 := by
      have hA2 : 1 ≤ A^2 := one_le_pow₀ hA
      nlinarith only [hArg,hA2]
    refine (Real.log_le_log (by positivity [hm.1]) hU).trans ?_
    rw [Real.log_mul (by positivity : 1+β^2≠0) (by positivity : A^2≠0),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    unfold L
    nlinarith only [hlogβ,Real.log_nonneg hA,mul_nonneg hlogβ (Real.log_nonneg hA)]
  have hNoise : ρ*((1024*c/(M*v))*Real.log (1+m*H^2*(M*v)/(512*c))) ≤
      3072*(Real.log (1+β^2)+2)*L*P := by
    rw [← mul_assoc]
    exact (mul_le_mul hNoiseCoef hLog hLog₀ (by positivity)).trans_eq (by ring)
  have hShape : ρ*(512*(c*δ/(2*(M*v)))^(2/3:ℝ)*m^(1/3:ℝ)) ≤ 4096*P := by
    have hBase : c*δ/(2*(M*v)) = (3/2:ℝ)*A^(-(51/100:ℝ))/M := by
      unfold c δ
      field_simp [hM.ne',hv.ne',hH.ne']
    have hm2 : m^(1/3:ℝ) ≤ 2 :=
      (Real.rpow_le_rpow hm.1 (by linarith only [hm.2,hv₁] : m≤2) (by norm_num)).trans
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (1/3:ℝ)≤1)).trans_eq (Real.rpow_one _))
    have h32 : (3/2:ℝ)^(2/3:ℝ) ≤ 2 :=
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3/2)
        (by norm_num : (2/3:ℝ)≤1)).trans_eq (Real.rpow_one _)).trans (by norm_num)
    have hAexp : (A^(-(51/100:ℝ)))^(2/3:ℝ) = A^(-(17/50:ℝ)) := by
      rw [← Real.rpow_mul hAp.le,show (-(51/100:ℝ))*(2/3) = -(17/50) by norm_num]
    have he : (c*δ/(2*(M*v)))^(2/3:ℝ) = (3/2:ℝ)^(2/3:ℝ)*A^(-(17/50:ℝ))*M^(-(2/3:ℝ)) := by
      rw [hBase,Real.div_rpow (by positivity) hM.le,Real.mul_rpow (by norm_num : (0:ℝ)≤3/2)
        (Real.rpow_nonneg hAp.le _),hAexp,Real.rpow_neg hM.le,div_eq_mul_inv]
    rw [he]
    calc
      _ ≤ ρ*(512*(2*A^(-(17/50:ℝ))*M^(-(2/3:ℝ)))*2) := by
        have hm₀ := Real.rpow_nonneg hm.1 (1/3:ℝ)
        gcongr
      _ = 2048*(ρ*M^(-(2/3:ℝ)))*A^(-(17/50:ℝ)) := by ring
      _ ≤ 2048*(r^4*A^(1/3:ℝ))*A^(-(17/50:ℝ)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pressureClock_cubic_bound hr hAp hM') (by norm_num))
          (Real.rpow_nonneg hAp.le _)
      _ ≤ _ := by
        rw [mul_assoc (2048:ℝ),mul_assoc (r^4),← Real.rpow_add hAp]
        have hPow : A^((1/3:ℝ)+ -(17/50)) ≤ A^(-(1/250:ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
        have h := mul_le_mul_of_nonneg_left hPow (show 0 ≤ r^4 by positivity)
        exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2048)).trans
          (mul_le_mul_of_nonneg_right (by norm_num) hP.le)
  have hBad : ρ*((16*H^2/δ^2)*R) ≤ (16*8146)*P := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (by positivity)) hρ.le).trans_eq ?_
    have hδ' : δ^2 = H^2*A^(-(51/50:ℝ)) := by
      unfold δ
      rw [mul_pow,← Real.rpow_natCast (A^(-(51/100:ℝ))) 2,← Real.rpow_mul hAp.le]
      norm_num
    have hRatio : 16*H^2/δ^2 = 16*A^(51/50:ℝ) := by
      rw [hδ',Real.rpow_neg hAp.le]
      field_simp [hH.ne',(Real.rpow_pos_of_pos hAp (51/50:ℝ)).ne']
    rw [hRatio]
    have hA' : A*A^(51/50:ℝ)*A^(-(253/125:ℝ)) = A^(-(1/250:ℝ)) := by
      conv_lhs => lhs; lhs; rw [← Real.rpow_one A]
      rw [← Real.rpow_add hAp,← Real.rpow_add hAp]
      norm_num
    unfold ρ P
    linear_combination (16*8146)*r^4*hA'
  have hShapeL := hShape.trans (le_mul_of_one_le_right (show 0 ≤ 4096*P by positivity) hL)
  have hBadL := hBad.trans (le_mul_of_one_le_right (show 0 ≤ 16*8146*P by positivity) hL)
  change ρ*_ ≤ C*L*P
  unfold C
  nlinarith only [hNoise,hShapeL,hBadL]

end
end SKSharp.UpperFlank
