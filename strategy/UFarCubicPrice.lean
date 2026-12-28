module
public import UFarGlobalCube

@[expose] public section

open Set MeasureTheory SKUpper

namespace SKSharp
noncomputable section

theorem farShellActualMixedCubicPrice {n : ℕ} {β ρ c F L S : ℝ} (hn : 2 ≤ n) (hβ : 1 < β)
    (hc : 1 ≤ c) (hcβ : β ≤ c) (hρ : hardStart n ≤ ρ) (ht : ρ ≤ scheduledTilt n) (ht' : ρ ≤ 1)
    (D : Trial) (hNode : AtTimeSumNode n β ρ D) {i m : ℕ} {k Δ b : ℝ}
    (hΔ : 0 ≤ Δ) (hb : 0 ≤ b) (hF : 0 ≤ F) (hL : 1 ≤ L)
    (hWidth : Δ ≤ L*c*pressureWidth D) (hRadius : farRadius m ≤ L*c*pressureWidth D)
    (hAll : (∫ q : Level, (expectedSelfOverlap D q - (q:ℝ))^2 ∂freeMeasure D) ≤ b^2)
    (hEarly : ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)) →
      b ≤ c*radius n*(ρ/hardStart n)^(-(253/250:ℝ)))
    (hLate : (radius n)^(-(7/20:ℝ)) < ρ/hardStart n → b ≤ c*(radius n)^(15:ℝ))
    (hCut : ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)))
    (hPrice : S ≤
      F*((clockMass D.N D.β D.ρ * bandValue D.s i)⁻¹ +
        (clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) * (bandValue D.s i)^(-(5/9:ℝ)) *
          (farShellError D i m k Δ + Real.sqrt (bandValue D.s i) * paddedDefect D +
            Δ/(clockMass D.N D.β D.ρ*D.s))^(2/9:ℝ) +
        (clockMass D.N D.β D.ρ)^(-(6/7:ℝ)) * (bandValue D.s i)^(-(5/7:ℝ)) *
          (farRadius m)^(2/7:ℝ))) :
    ρ*S ≤ 9*(F*L)*c^3*(pressureBudget n*(radius n)^(1/100:ℝ)*(defectRatio D)^(2/9:ℝ)) := by
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let E := farShellError D i m k Δ+Real.sqrt v*paddedDefect D
  let Y := Δ/(M*D.s)
  let Q := M^(-(2/3:ℝ))*v^(-(5/9:ℝ))
  let J := M^(-(6/7:ℝ))*v^(-(5/7:ℝ))*(farRadius m)^(2/7:ℝ)
  let P := pressureBudget n*(radius n)^(1/100:ℝ)*(defectRatio D)^(2/9:ℝ)
  have hD := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val
    D.s D.β (oldTime D) (oldTimeBound D)
  have hPad : 0 ≤ paddedDefect D := add_nonneg hD (sq_nonneg _)
  have hE : 0 ≤ E := add_nonneg (farShellError_nonneg D i m k Δ hΔ hPad)
    (mul_nonneg (Real.sqrt_nonneg _) hPad)
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  have hY : 0 ≤ Y := div_nonneg hΔ (mul_nonneg hM D.floorRange.1.le)
  have hQ : 0 ≤ Q := mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg (Geometry.bandValue_pos D i).le _)
  have hs := Real.rpow_add_le_add_rpow hE hY (by norm_num : (0:ℝ) ≤ 2/9) (by norm_num)
  change S ≤ F*((M*v)⁻¹ + Q*(E+Y)^(2/9:ℝ) + J) at hPrice
  have hSimple : S-F*Q*Y^(2/9:ℝ) ≤ F*((M*v)⁻¹ + Q*E^(2/9:ℝ) + J) := by
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left hs hQ) ((M*v)⁻¹)) J) hF
    linear_combination hPrice+hh
  have hBase := farShellActualMixedPrice hn hβ hc hcβ hρ ht ht' D hNode hΔ hb hF hL
    hWidth hRadius hAll hEarly hLate hCut hSimple
  have hCube := farGlobalCubeActual hn hβ hc hcβ hρ ht D hNode i hL hΔ hWidth
  have hCube' : ρ*Q*Y^(2/9:ℝ) ≤ L*c^3*P := by simpa only [Q,M,v,Y,P,mul_assoc] using hCube
  have hExtra := mul_le_mul_of_nonneg_left hCube' hF
  change ρ*(S-F*Q*Y^(2/9:ℝ)) ≤ 8*(F*L)*c^3*P at hBase
  change ρ*S ≤ 9*(F*L)*c^3*P
  linear_combination hBase+hExtra

end
end SKSharp
