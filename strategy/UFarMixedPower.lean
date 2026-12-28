module
public import UFarActual
import all UFarPowers
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open SKUpper

namespace SKSharp
noncomputable section

open private powerProduct powerProduct_pos powerProduct_mul powerProduct_rpow powerProduct_bound
  from UFarPowers
open private radius_rpow farClockMass farScaleA pad_le_widthBudget from UFarActual

theorem farMixedPower {c r a x M v D : ℝ}
    (hc : 1 ≤ c) (hr : 0 < r) (hr₁ : r ≤ 1) (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hA : a ≤ r^(-(7/20:ℝ))) (hM : r^(-(3:ℝ))*a ≤ M) (hv : r^(4/5:ℝ)/c ≤ v)
    (hD : 0 ≤ D) (hDX : D ≤ c*(r^2/a*x)) :
    (r^2*a)*M^(-(2/3:ℝ))*v^(-(5/9:ℝ))*(Real.sqrt v * D)^(2/9:ℝ) ≤
      c^3*(r^(4+1/100:ℝ)*x^(2/9:ℝ)) := by
  let Q := powerProduct c r a x
  let ρ := r^2*a
  have hc0 := zero_lt_one.trans_le hc
  have ha0 := zero_lt_one.trans_le ha
  have hx0 := zero_lt_one.trans_le hx
  have hpos := powerProduct_pos hc0 hr ha0 hx0
  have hp := powerProduct_rpow hc0 hr ha0 hx0
  have hm := powerProduct_mul hc0 hr ha0 hx0
  have hρQ : ρ = Q 0 2 1 0 := by simp [Q,powerProduct,ρ]
  have hM' : Q 0 (-3) 1 0 ≤ M := by simpa [Q,powerProduct] using hM
  have hv' : Q (-1) (4/5) 0 0 ≤ v := by
    simpa [Q,powerProduct,Real.rpow_neg_one,div_eq_mul_inv,mul_comm] using hv
  have hM0 := (hpos 0 (-3) 1 0).trans_le hM'
  have hv0 := (hpos (-1) (4/5) 0 0).trans_le hv'
  have hD' : D ≤ Q 1 2 (-1) 1 := by
    simpa [Q,powerProduct,Real.rpow_neg_one,div_eq_mul_inv,mul_assoc] using hDX
  have hMF := Real.rpow_le_rpow_of_nonpos (hpos 0 (-3) 1 0) hM' (by norm_num : -(2/3:ℝ) ≤ 0)
  have hVF := Real.rpow_le_rpow_of_nonpos (hpos (-1) (4/5) 0 0) hv' (by norm_num : -(4/9:ℝ) ≤ 0)
  have he : v^(-(5/9:ℝ))*(Real.sqrt v*D)^(2/9:ℝ) =
      v^(-(4/9:ℝ))*D^(2/9:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.mul_rpow (Real.rpow_nonneg hv0.le _) hD,
      ← Real.rpow_mul hv0.le,← mul_assoc,← Real.rpow_add hv0]
    norm_num
  have hρ0 : 0 ≤ ρ := by unfold ρ; positivity
  have hQM : 0 ≤ (Q 0 (-3) 1 0)^(-(2/3:ℝ)) := Real.rpow_nonneg (hpos 0 (-3) 1 0).le _
  have hQV : 0 ≤ (Q (-1) (4/5) 0 0)^(-(4/9:ℝ)) := Real.rpow_nonneg (hpos (-1) (4/5) 0 0).le _
  calc
    _ = ρ*M^(-(2/3:ℝ))*v^(-(4/9:ℝ))*D^(2/9:ℝ) := by rw [mul_assoc (_*_),he]; dsimp [ρ]; ring
    _ ≤ ρ*(Q 0 (-3) 1 0)^(-(2/3:ℝ))*(Q (-1) (4/5) 0 0)^(-(4/9:ℝ))*
        (Q 1 2 (-1) 1)^(2/9:ℝ) :=
      mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hMF hρ0) hVF
          (Real.rpow_nonneg hv0.le _) (mul_nonneg hρ0 hQM))
        (Real.rpow_le_rpow hD hD' (by norm_num)) (Real.rpow_nonneg hD _)
        (mul_nonneg (mul_nonneg hρ0 hQM) hQV)
    _ = Q (2/3) (184/45) (1/9) (2/9) := by simp only [hρQ,Q,hp,hm]; norm_num
    _ ≤ _ := powerProduct_bound hc hr hr₁ ha hx hA (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem farMixedActualTerm {n : ℕ} {β ρ c : ℝ} (hn : 2 ≤ n) (hβ : 1 < β)
    (hc : 1 ≤ c) (hcβ : β ≤ c) (hρ : hardStart n ≤ ρ) (ht : ρ ≤ scheduledTilt n)
    (ht' : ρ ≤ 1) (hA : ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)))
    (D : Trial) (hNode : AtTimeSumNode n β ρ D) (i : ℕ) :
    ρ*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ))*(bandValue D.s i)^(-(5/9:ℝ))*
      (Real.sqrt (bandValue D.s i) * paddedDefect D)^(2/9:ℝ) ≤
        c^3*(pressureBudget n*(radius n)^(1/100:ℝ)*(defectRatio D)^(2/9:ℝ)) := by
  obtain ⟨hN,hB,hTime,hFloor⟩ := hNode
  have hn0 : 0 < n := by omega
  have hr := radius_pos hn0
  have hρ' := (sq_pos_of_pos hr).trans_le hρ
  let a := ρ/hardStart n
  let r := radius n
  let v := bandValue D.s i
  have hρEq : r^2*a = ρ := mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')
  have hD := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hPad : 0 ≤ paddedDefect D := add_nonneg hD (sq_nonneg _)
  have hP : 0 < pressureBudget D.N := pow_pos (radius_pos D.positiveSize) 4
  have hX : 1 ≤ defectRatio D := by
    unfold defectRatio
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg D.timeRange.1 hD) hP.le)
  have hv : r^(4/5:ℝ)/c ≤ v := by
    have he : r^(4/5:ℝ) = scheduledTilt n := by
      unfold r scheduledTilt
      rw [radius_rpow hn0]
      norm_num
    rw [he]
    have h := div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg n) (-(4/25:ℝ)))
      (zero_lt_one.trans hβ) hcβ
    exact h.trans (by
      change D.s = (n:ℝ)^(-(4/25:ℝ))/β at hFloor
      rw [← hFloor]
      exact le_mul_of_one_le_left D.floorRange.1.le (one_le_pow₀ (by norm_num)))
  have hp := pad_le_widthBudget D hn0 hρ' ht' hN hTime
  have hPad' := hp.trans (le_mul_of_one_le_left (hPad.trans hp) hc)
  have hResult := farMixedPower hc hr (radius_le hn0) (farScaleA hn0 hρ ht).1 hX hA
    (farClockMass hn0 hβ hρ') hv hPad hPad'
  rw [hρEq] at hResult
  rw [hN,hB,hTime]
  exact hResult.trans_eq (by
    rw [Real.rpow_add hr,show r^(4:ℝ) = pressureBudget n by
      simp [r,radius,pressureBudget,endpointWidth]])

end
end SKSharp
