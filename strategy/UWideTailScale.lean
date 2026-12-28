module
public import ULongExtraScale
public import UEarlyTailScale
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Filter Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

open private radius_rpow from UFarActual

theorem eventual_logCoef_radius {C k : ℝ} (hC : 0 < C) (hk : 0 ≤ k) :
    ∀ᶠ n : ℕ in atTop, C*logSize n^k ≤ (radius n)^(-(1/10:ℝ)) := by
  obtain ⟨N,hN⟩ := native.decay k (1/50) (1/C) hk (by norm_num) (by positivity)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn₀ : 0 < n := by omega
  have h := mul_le_mul_of_nonneg_left (hN n (by omega)).2 hC.le
  rw [mul_one_div,div_self hC.ne'] at h
  have he : (radius n)^(-(1/10:ℝ)) = (n:ℝ)^(1/50:ℝ) := by rw [radius_rpow hn₀]; norm_num
  rw [he]
  have hm : C*logSize n^k*(n:ℝ)^(-(1/50:ℝ)) ≤ (n:ℝ)^(1/50:ℝ)*(n:ℝ)^(-(1/50:ℝ)) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr hn₀ : 0 < (n:ℝ)),add_neg_cancel,Real.rpow_zero,mul_assoc]
    exact h
  exact le_of_mul_le_mul_right hm (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) _)

theorem cappedBand_scales {r A v : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hA : 1 ≤ A)
    (hSpan : A ≤ r^(-(7/20:ℝ))) (hv : A^(-(501/500:ℝ)) ≤ v) :
    r^(9/25:ℝ) ≤ v ∧ rankWidth r A ≤ v := by
  have hAp := zero_lt_one.trans_le hA
  have hV := Real.rpow_le_rpow_of_nonpos hAp hSpan (by norm_num : -(501/500:ℝ) ≤ 0)
  rw [← Real.rpow_mul hr.le,show (-(7/20:ℝ))*(-(501/500)) = 3507/10000 by norm_num] at hV
  have hL := (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num : (3507/10000:ℝ)≤9/25)).trans
    (hV.trans hv)
  refine ⟨hL,?_⟩
  calc
    rankWidth r A ≤ r*((r^(-(7/20:ℝ)))^(1/250:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hAp.le hSpan (by norm_num)) hr.le
    _ = r^(4993/5000:ℝ) := by
      rw [← Real.rpow_mul hr.le]
      conv_lhs => lhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr,show (1:ℝ)+ -(7/20)*(1/250) = 4993/5000 by norm_num]
    _ ≤ r^(9/25:ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num)
    _ ≤ _ := hL

set_option maxHeartbeats 1500000 in
theorem wide_tail_scale {β C F : ℝ} (hβ : 1 ≤ β) (hC : 1 ≤ C) (hF : 1 ≤ F) :
    ∀ᶠ n : ℕ in atTop, ∀ A v : ℝ, 1 ≤ A → A ≤ (radius n)^(-(7/20:ℝ)) →
      A^(-(501/500:ℝ)) ≤ v →
      let r := radius n
      let M := β^2*A/r^3
      rankWidth r A ≤ v ∧
      C*logSize n^(2:ℝ)/(M*scheduledFloor n β) ≤ r^2*A^(-(1001/1000:ℝ)) ∧
      (F*logSize n^F/M)/v^2 ≤ r^2*A^(-(1001/1000:ℝ)) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),eventual_logCoef_radius (zero_lt_one.trans_le hC)
    (by norm_num : 0 ≤ (2:ℝ)),eventual_logCoef_radius (zero_lt_one.trans_le hF) (zero_le_one.trans hF)]
    with n hn hCL hFL A v hA hSpan hv
  let r := radius n
  let M := β^2*A/r^3
  have hr : 0 < r := radius_pos hn
  have hr₁ : r ≤ 1 := radius_le hn
  have hAp := zero_lt_one.trans_le hA
  have hβp := zero_lt_one.trans_le hβ
  have hvp := (Real.rpow_pos_of_pos hAp _).trans_le hv
  have hM : 0 < M := by unfold M; positivity
  have hFloor : scheduledFloor n β = r^(4/5:ℝ)/β := by
    unfold scheduledFloor scheduledTilt
    rw [radius_rpow hn]
    norm_num
  have hFloor₀ : 0 < scheduledFloor n β := by rw [hFloor]; positivity
  have hVinv : v⁻¹ ≤ A^(501/500:ℝ) := by
    refine (inv_anti₀ (Real.rpow_pos_of_pos hAp _) hv).trans_eq ?_
    rw [Real.rpow_neg hAp.le,inv_inv]
  have hηInv : (v^2)⁻¹ ≤ A^(501/250:ℝ) := by
    rw [← inv_pow]
    refine (pow_le_pow_left₀ (inv_nonneg.mpr hvp.le) hVinv 2).trans_eq ?_
    rw [← Real.rpow_natCast (A^(501/500:ℝ)) 2,← Real.rpow_mul hAp.le]
    norm_num
  have hPower {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 21/10) : A^e ≤ r^(-(147/200:ℝ)) := by
    refine (Real.rpow_le_rpow hAp.le hSpan he).trans ?_
    rw [← Real.rpow_mul hr.le]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by nlinarith only [he'])
  refine ⟨(cappedBand_scales hr hr₁ hA hSpan hv).2,?_,?_⟩
  · have ex : C*logSize n^(2:ℝ)/(M*scheduledFloor n β)*A^(1001/1000:ℝ) ≤ r^2 := by
      calc
        _ ≤ (r^(-(1/10:ℝ))/(M*scheduledFloor n β))*A^(1001/1000:ℝ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCL (mul_nonneg hM.le hFloor₀.le))
            (Real.rpow_nonneg hAp.le _)
        _ = (r^(21/10:ℝ)*A^(1/1000:ℝ))/β := by
          have hrp : r^(-(1/10:ℝ))*r^3 = r^(21/10:ℝ)*r^(4/5:ℝ) := by
            rw [← Real.rpow_natCast r 3,← Real.rpow_add hr,← Real.rpow_add hr]
            norm_num
          have hAE : A*A^(1/1000:ℝ) = A^(1001/1000:ℝ) := by
            conv_lhs => lhs; rw [← Real.rpow_one A]
            rw [← Real.rpow_add hAp]
            norm_num
          have hEq : (r^(-(1/10:ℝ))/(M*scheduledFloor n β))*A^(1001/1000:ℝ) =
              ((r^(-(1/10:ℝ))*r^3)/r^(4/5:ℝ))*(A^(1/1000:ℝ)/β) := by
            rw [hFloor,← hAE]
            unfold M
            field_simp [hβp.ne',hr.ne',hAp.ne',(Real.rpow_pos_of_pos hr (4/5:ℝ)).ne']
          rw [hEq,hrp]
          field_simp [(Real.rpow_pos_of_pos hr (4/5:ℝ)).ne']
        _ ≤ r^(21/10:ℝ)*A^(1/1000:ℝ) := div_le_self (by positivity) hβ
        _ ≤ r^(21/10:ℝ)*r^(-(7/20000:ℝ)) := by
          have h := Real.rpow_le_rpow hAp.le hSpan (by norm_num : 0 ≤ (1/1000:ℝ))
          rw [← Real.rpow_mul hr.le,show (-(7/20:ℝ))*(1/1000)=-(7/20000) by norm_num] at h
          exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr.le _)
        _ ≤ r^2 := by
          rw [← Real.rpow_add hr,← Real.rpow_natCast r 2]
          exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num)
    exact ((le_div_iff₀ (Real.rpow_pos_of_pos hAp (1001/1000:ℝ))).2 ex).trans_eq
      (by rw [div_eq_mul_inv,← Real.rpow_neg hAp.le])
  · have ex : (F*logSize n^F/M)/v^2*A^(1001/1000:ℝ) ≤ r^2 := by
      have hC1 : (F*logSize n^F/M)/v^2 ≤ (r^(-(1/10:ℝ))/M)*A^(501/250:ℝ) := by
        rw [div_eq_mul_inv (F*logSize n^F/M)]
        exact mul_le_mul (div_le_div_of_nonneg_right hFL hM.le) hηInv (by positivity)
          (div_nonneg (Real.rpow_nonneg hr.le _) hM.le)
      calc
        _ ≤ (r^(-(1/10:ℝ))/M)*A^(501/250:ℝ)*A^(1001/1000:ℝ) :=
          mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hAp.le _)
        _ = (r^(29/10:ℝ)*A^(401/200:ℝ))/β^2 := by
          have hrp : r^(-(1/10:ℝ))*r^3 = r^(29/10:ℝ) := by
            rw [← Real.rpow_natCast r 3,← Real.rpow_add hr]
            norm_num
          have he : A^(501/250:ℝ)*A^(1001/1000:ℝ) = A^(401/200:ℝ)*A := by
            conv_rhs => rhs; rw [← Real.rpow_one A]
            rw [← Real.rpow_add hAp,← Real.rpow_add hAp]
            norm_num
          unfold M
          rw [show r^(-(1/10:ℝ))/(β^2*A/r^3) = (r^(-(1/10:ℝ))*r^3)/(β^2*A) by
            field_simp [hβp.ne',hAp.ne',hr.ne'],hrp]
          calc
            _ = r^(29/10:ℝ)/(β^2*A)*(A^(501/250:ℝ)*A^(1001/1000:ℝ)) := by ring
            _ = _ := by rw [he]; field_simp [hβp.ne',hAp.ne']
        _ ≤ r^(29/10:ℝ)*A^(401/200:ℝ) := div_le_self (by positivity) (one_le_pow₀ hβ)
        _ ≤ r^(29/10:ℝ)*r^(-(147/200:ℝ)) :=
          mul_le_mul_of_nonneg_left (hPower (by norm_num) (by norm_num)) (Real.rpow_nonneg hr.le _)
        _ ≤ r^2 := by
          rw [← Real.rpow_add hr,← Real.rpow_natCast r 2]
          exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num)
    exact ((le_div_iff₀ (Real.rpow_pos_of_pos hAp (1001/1000:ℝ))).2 ex).trans_eq
      (by rw [div_eq_mul_inv,← Real.rpow_neg hAp.le])

end
end SKSharp.UpperFlank
