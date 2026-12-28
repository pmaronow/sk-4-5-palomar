module
public import EnergySecularUpper
public import EnergyLateShell

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem midpointCDF_of_rightCDF (D : Trial) (p : Level) {C Δ : ℝ} (hC : 0 < C)
    (hRoot : RightCDFComparisonOn (cdf D) Δ C) (hΔ : 4*C*Δ ≤ (p:ℝ)) :
    (p:ℝ)/(4*C) ≤ cdf D ((p:ℝ)/2) := by
  have h := (hRoot ((p:ℝ)/2) (levelMidpoint p).property).2
  apply (div_le_iff₀ (by positivity : 0 < 4*C)).mpr
  nlinarith only [h,hΔ]

theorem earlierResolution_price_eq {M B G c W K C v : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (hG : 0 ≤ G) (hc : 0 < c) (hW : 0 ≤ W) (hv : 0 < v) :
    (C*v) * Real.sqrt (4320*B*(G*v)/(M*(c*v)^2)) * (2*K*Real.sqrt (W*v)) =
      (2*K*C*Real.sqrt (4320*B*G*W/c^2))*(v/Real.sqrt M) := by
  have he : (4320*B*(G*v)/(M*(c*v)^2))*(W*v) = (4320*B*G*W/c^2)/M := by
    field_simp [hM.ne',hc.ne',hv.ne']
  have hn : 0 ≤ 4320*B*(G*v)/(M*(c*v)^2) := by positivity
  have hk : 0 ≤ 4320*B*G*W/c^2 := by positivity
  calc
    _ = (2*K*C*v)*(Real.sqrt (4320*B*(G*v)/(M*(c*v)^2))*Real.sqrt (W*v)) := by ring
    _ = (2*K*C*v)*(Real.sqrt (4320*B*G*W/c^2)/Real.sqrt M) := by
      rw [← Real.sqrt_mul hn,he,Real.sqrt_div hk]
    _ = _ := by ring

theorem farLateResolution_price_eq {M B G c K C v w : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (hG : 0 ≤ G) (hc : 0 < c) (hv : 0 < v) (hw : 0 < w) :
    (K*v)*(C*v)*(2*Real.sqrt (4320*B*(G*v)/(M*(c*w)^2*w))) =
      (2*K*C*Real.sqrt (4320*B*G/c^2))*(v/Real.sqrt M)*((v/w)*Real.sqrt (v/w)) := by
  have he : (4320*B*(G*v)/(M*(c*w)^2*w)) = ((4320*B*G/c^2)*((v/w)/w^2))/M := by
    field_simp [hM.ne',hc.ne',hw.ne']
  have hC : 0 ≤ 4320*B*G/c^2 := by positivity
  have hR : 0 ≤ v/w := by positivity
  rw [he,Real.sqrt_div (by positivity : 0 ≤ (4320*B*G/c^2)*((v/w)/w^2)),Real.sqrt_mul hC,
    Real.sqrt_div hR,Real.sqrt_sq hw.le]
  ring

theorem farLate_clock_lower (D : Trial) (hρ : 0 < D.ρ) (p q : Level)
    (hp : (p:ℝ) ≤ (q:ℝ)/2) {c : ℝ} (hc : 0 ≤ c) (hCDF : c*(q:ℝ) ≤ cdf D ((q:ℝ)/2)) :
    clockMass D.N D.β D.ρ*(c*(q:ℝ))^2*((q:ℝ)/2) ≤ elapsedClock D (resolvedStart q p) q := by
  have hm : levelMidpoint q ≤ q := by
    change (q:ℝ)/2 ≤ (q:ℝ)
    linarith only [q.property.1]
  have hp' : p ≤ levelMidpoint q := hp
  have h := elapsedClock_lower D hρ (mul_nonneg hc q.property.1) (levelMidpoint q) q hm hCDF
  rw [show (q:ℝ)-(levelMidpoint q:ℝ) = (q:ℝ)/2 by unfold levelMidpoint; ring] at h
  rw [resolvedStart,max_eq_right hp']
  exact h

end
end SKSharp.Energy
