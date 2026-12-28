module
public import UFarMixedPower
public import UFarBalance

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section

theorem farShellError_nonneg (D : Trial) (i m : ℕ) (k Δ : ℝ)
    (hΔ : 0 ≤ Δ) (hPad : 0 ≤ paddedDefect D) : 0 ≤ farShellError D i m k Δ := by
  have hv := (Geometry.bandValue_pos D i).le
  have hM : 0 ≤ clockMass D.N D.β D.ρ :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  unfold farShellError
  exact add_nonneg (add_nonneg (mul_nonneg hv hPad)
    (div_nonneg (add_nonneg zero_le_one (div_nonneg hΔ hv)) hM))
    (mul_nonneg D.timeRange.1 (integral_nonneg fun _ => abs_nonneg _))

theorem farShellActualMixedPrice {n : ℕ} {β ρ c F L S : ℝ} (hn : 2 ≤ n) (hβ : 1 < β)
    (hc : 1 ≤ c) (hcβ : β ≤ c) (hρ : hardStart n ≤ ρ) (ht : ρ ≤ scheduledTilt n) (ht' : ρ ≤ 1)
    (D : Trial) (hNode : AtTimeSumNode n β ρ D) {i m : ℕ} {k Δ b : ℝ}
    (hΔ : 0 ≤ Δ) (hb : 0 ≤ b) (hF : 0 ≤ F)
    (hL : 1 ≤ L)
    (hWidth : Δ ≤ L*c*pressureWidth D) (hRadius : farRadius m ≤ L*c*pressureWidth D)
    (hAll : (∫ q : Level, (expectedSelfOverlap D q - (q:ℝ))^2 ∂freeMeasure D) ≤ b^2)
    (hEarly : ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)) →
      b ≤ c*radius n*(ρ/hardStart n)^(-(253/250:ℝ)))
    (hLate : (radius n)^(-(7/20:ℝ)) < ρ/hardStart n → b ≤ c*(radius n)^(15:ℝ))
    (hCut : ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)))
    (hPrice : S ≤
      F*((clockMass D.N D.β D.ρ * bandValue D.s i)⁻¹ +
        (clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) * (bandValue D.s i)^(-(5/9:ℝ)) *
          (farShellError D i m k Δ + Real.sqrt (bandValue D.s i) * paddedDefect D)^(2/9:ℝ) +
        (clockMass D.N D.β D.ρ)^(-(6/7:ℝ)) * (bandValue D.s i)^(-(5/7:ℝ)) *
          (farRadius m)^(2/7:ℝ))) :
    ρ * S ≤
      8*(F*L)*c^3*(pressureBudget n * (radius n)^(1/100:ℝ) * (defectRatio D)^(2/9:ℝ)) := by
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let E := farShellError D i m k Δ
  let X := Real.sqrt v * paddedDefect D
  let Q := M^(-(2/3:ℝ))*v^(-(5/9:ℝ))
  let J := M^(-(6/7:ℝ))*v^(-(5/7:ℝ))*(farRadius m)^(2/7:ℝ)
  let P := pressureBudget n * (radius n)^(1/100:ℝ) * (defectRatio D)^(2/9:ℝ)
  have hD := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val
    D.s D.β (oldTime D) (oldTimeBound D)
  have hPad : 0 ≤ paddedDefect D := add_nonneg hD (sq_nonneg _)
  have hE : 0 ≤ E := farShellError_nonneg D i m k Δ hΔ hPad
  have hX : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _) hPad
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  have hQ : 0 ≤ Q := mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg (Geometry.bandValue_pos D i).le _)
  have hs := Real.rpow_add_le_add_rpow hE hX (by norm_num : (0:ℝ) ≤ 2/9) (by norm_num)
  change S ≤ F*((M*v)⁻¹ + Q*(E+X)^(2/9:ℝ) + J) at hPrice
  have hSimple : S - F*Q*X^(2/9:ℝ) ≤ F*((M*v)⁻¹ + Q*E^(2/9:ℝ) + J) := by
    have hLift := mul_le_mul_of_nonneg_left
      (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left hs hQ) ((M*v)⁻¹)) J) hF
    linear_combination hPrice + hLift
  have hB := farShellActualPrice_of_bound hn hβ hc hcβ hρ ht ht' D hNode hΔ hb hF hL
    hWidth hRadius hAll hEarly hLate hSimple
  have hXbound := farMixedActualTerm hn hβ hc hcβ hρ ht ht' hCut D hNode i
  have hXscaled := mul_le_mul_of_nonneg_left hXbound hF
  change ρ*(S-F*Q*X^(2/9:ℝ)) ≤ 7*(F*L)*c^3*P at hB
  have hXscaled' : ρ*(F*Q*X^(2/9:ℝ)) ≤ F*c^3*P := by
    change F*(ρ*(M^(-(2/3:ℝ)))*v^(-(5/9:ℝ))*X^(2/9:ℝ)) ≤ F*(c^3*P) at hXscaled
    unfold Q
    linear_combination hXscaled
  have hRatio : 0 ≤ defectRatio D := by
    unfold defectRatio
    exact add_nonneg zero_le_one (div_nonneg (mul_nonneg D.timeRange.1 hD)
      (by unfold pressureBudget; positivity))
  have hP : 0 ≤ P := mul_nonneg
    (mul_nonneg (by unfold pressureBudget; positivity) (Real.rpow_nonneg (radius_pos (by omega)).le _))
    (Real.rpow_nonneg hRatio _)
  have hXF : F*c^3*P ≤ F*L*c^3*P :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hF hL)
      (pow_nonneg (zero_le_one.trans hc) 3)) hP
  linarith only [hB,hXscaled',hXF]

end
end SKSharp
