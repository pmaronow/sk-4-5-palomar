module
public import UFarMixedPrice
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory SKUpper

namespace SKSharp
noncomputable section

open private radius_rpow farClockMass farScaleA farScaleWidth from UFarActual

theorem farGlobalCubePower {r a x c M s v Δ : ℝ}
    (hc : 1 ≤ c) (hr : 0 < r) (hr₁ : r ≤ 1) (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hA : a ≤ r^(-(6/5:ℝ))) (hM : r^(-(3:ℝ))*a ≤ M)
    (hFloor : r^(4/5:ℝ)/c ≤ s) (hsv : s ≤ v) (hΔ : 0 ≤ Δ)
    (hWidth : Δ ≤ c*(r^2/a*x)^(1/5:ℝ)) :
    (r^2*a)*M^(-(2/3:ℝ))*v^(-(5/9:ℝ))*(Δ/(M*s))^(2/9:ℝ) ≤
      c^3*(r^(4+1/100:ℝ)*x^(2/9:ℝ)) := by
  have hs := (div_pos (Real.rpow_pos_of_pos hr _) (zero_lt_one.trans_le hc)).trans_le hFloor
  have hMo := (mul_pos (Real.rpow_pos_of_pos hr _) (zero_lt_one.trans_le ha)).trans_le hM
  have h := (farShellPowerLedger hc hr hr₁ ha hx hA hM hFloor hΔ
    (j := 0) (b := 0) (D := 0) le_rfl le_rfl le_rfl hWidth (by positivity)
    (by positivity) (fun _ => by positivity) (fun _ => by positivity)).2.2.2.1
  have hChange := Real.rpow_le_rpow_of_nonpos hs hsv (by norm_num : -(5/9:ℝ) ≤ 0)
  have hMult :
      (r^2*a)*M^(-(2/3:ℝ))*v^(-(5/9:ℝ))*(Δ/(M*s))^(2/9:ℝ) ≤
        (r^2*a)*M^(-(2/3:ℝ))*s^(-(5/9:ℝ))*(Δ/(M*s))^(2/9:ℝ) :=
    mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hChange (show 0 ≤ (r^2*a)*M^(-(2/3:ℝ)) by positivity))
    (Real.rpow_nonneg (div_nonneg hΔ (mul_nonneg hMo.le hs.le)) (2/9:ℝ))
  exact hMult.trans h

theorem farGlobalCubeActual {n : ℕ} {β ρ c L Δ : ℝ} (hn : 2 ≤ n) (hβ : 1 < β)
    (hc : 1 ≤ c) (hcβ : β ≤ c) (hρ : hardStart n ≤ ρ) (ht : ρ ≤ scheduledTilt n)
    (D : Trial) (hNode : AtTimeSumNode n β ρ D) (i : ℕ) (hL : 1 ≤ L)
    (hΔ : 0 ≤ Δ) (hWidth : Δ ≤ L*c*pressureWidth D) :
    ρ*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ))*(bandValue D.s i)^(-(5/9:ℝ))*
      (Δ/(clockMass D.N D.β D.ρ*D.s))^(2/9:ℝ) ≤
      L*c^3*(pressureBudget n*(radius n)^(1/100:ℝ)*(defectRatio D)^(2/9:ℝ)) := by
  obtain ⟨hN,hB,hTime,hFloor⟩ := hNode
  have hn0 : 0 < n := by omega
  have hr := radius_pos hn0
  have hρ' := (sq_pos_of_pos hr).trans_le hρ
  let r := radius n
  let a := ρ/hardStart n
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let Z := defectRatio D
  have hNρ : r^2*a = ρ := mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')
  have hDef := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hZ : 1 ≤ Z := by
    unfold Z defectRatio
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg D.timeRange.1 hDef)
      (pow_nonneg (radius_pos D.positiveSize).le _))
  have hs : r^(4/5:ℝ)/c ≤ D.s := by
    have he : r^(4/5:ℝ) = scheduledTilt n := by
      unfold r scheduledTilt
      rw [radius_rpow hn0]
      norm_num
    rw [he,hFloor]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (zero_lt_one.trans hβ) hcβ
  have hV : D.s ≤ v := le_mul_of_one_le_left D.floorRange.1.le (one_le_pow₀ (by norm_num))
  have hL₀ := zero_lt_one.trans_le hL
  have hW := farScaleWidth D hn0 hρ' hN hTime
  have hW' : Δ/L ≤ c*(r^2/a*Z)^(1/5:ℝ) := (div_le_iff₀ hL₀).2 (hWidth.trans_eq (by rw [hW]; ring))
  have hM : r^(-(3:ℝ))*a ≤ M := by
    unfold M
    rw [hN,hB,hTime]
    exact farClockMass hn0 hβ hρ'
  have hBaseM := mul_pos (Real.rpow_pos_of_pos hr (-(3:ℝ)))
    (zero_lt_one.trans_le (farScaleA hn0 hρ ht).1)
  have hM₀ : 0 < M := hBaseM.trans_le hM
  have hEss := farGlobalCubePower hc hr (radius_le hn0) (farScaleA hn0 hρ ht).1 hZ
    (farScaleA hn0 hρ ht).2 hM hs hV (div_nonneg hΔ hL₀.le) hW'
  rw [hNρ] at hEss
  have hLocal : 0 ≤ (Δ/L)/(M*D.s) :=
    div_nonneg (div_nonneg hΔ hL₀.le) (mul_nonneg hM₀.le D.floorRange.1.le)
  have hScale : Δ/(M*D.s) = L*((Δ/L)/(M*D.s)) := by
    field_simp [hL₀.ne',hM₀.ne',D.floorRange.1.ne']
  change ρ*M^(-(2/3:ℝ))*v^(-(5/9:ℝ))*(Δ/(M*D.s))^(2/9:ℝ) ≤ _
  rw [hScale,Real.mul_rpow hL₀.le hLocal]
  calc
    _ = L^(2/9:ℝ)*(ρ*M^(-(2/3:ℝ))*v^(-(5/9:ℝ))*((Δ/L)/(M*D.s))^(2/9:ℝ)) := by ring
    _ ≤ L*(c^3*(r^(4+1/100:ℝ)*Z^(2/9:ℝ))) :=
      mul_le_mul (Real.rpow_le_self_of_one_le hL (by norm_num)) hEss
        (mul_nonneg (mul_nonneg (mul_nonneg hρ'.le (Real.rpow_nonneg hM₀.le _))
          (Real.rpow_nonneg ((Geometry.bandValue_pos D i).le) _)) (Real.rpow_nonneg hLocal _)) hL₀.le
    _ = _ := by
      rw [Real.rpow_add hr,show r^(4:ℝ) = pressureBudget n by
        simp [r,radius,pressureBudget,endpointWidth]]
      dsimp [Z]
      ring

end
end SKSharp
