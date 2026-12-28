module
public import LowBands
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section

open private lowNearCore lowBandNoisePower lowBandSpatialPower from LowBands

theorem lowNearVariance_penalized {β k : ℝ} (hβ : 1 < β) (hk : 0 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, hardStart n ≤ ρ →
      ∀ D : Trial, AtTimeSumNode n β ρ D →
      ∀ C : ℝ → ℝ, Penalized D C →
        ρ * integratedVariance D
          ((freeMeasure D).restrict (lowNearLevels D (rankCut (ρ/hardStart n)) k)) ≤
          K * (pressureBudget n * (ρ/hardStart n)^(-(1/5000:ℝ))) := by
  obtain ⟨C,hC,hBound⟩ := lowNearCore hβ hk
  refine ⟨3*C,by positivity,?_⟩
  have hClip := eventuallyClip (show 0 < (1:ℝ) by norm_num) hC.le
  filter_upwards [hClip,eventually_ge_atTop (2:ℕ)] with n hLog hn
  intro ρ hρ D hO F hp
  obtain ⟨hnO,hβO,hρO,hsO⟩ := hO
  have hnD : D.N = n := hnO
  have hβD : D.β = β := hβO
  have hρD : D.ρ = ρ := hρO
  have hsD : D.s = scheduledFloor n β := hsO
  have hnpos : 0 < n := by omega
  have hρ0 : 0 < ρ := (pow_pos (radius_pos hnpos) 2).trans_le hρ
  have hMoment : MomentTrial D :=
    ⟨by simpa only [hnD] using hn,hβD.symm ▸ hβ,hp.1,(native.slope.1 D F hp).2⟩
  have hStart : hardStart D.N ≤ D.ρ := by rwa [hnO,hρO]
  have hA := (centerScales D hStart).2.1
  rw [hnO,hρO] at hA
  let u := rankCut (ρ/hardStart n)
  have hu : 0 ≤ u :=
    Real.rpow_nonneg (div_nonneg hρ0.le (pow_pos (radius_pos hnpos) 2).le) _
  have h := hBound D hβD hMoment u hu
  rw [hnD,hβD,hρD,hsD] at h
  have hDen : 0 ≤ clockMass n β ρ * scheduledFloor n β := by
    have hβ0 := zero_lt_one.trans hβ
    unfold clockMass fieldSpeed scheduledFloor scheduledTilt
    positivity
  rw [one_mul] at hLog
  have hNoise := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLog hDen) hρ0.le).trans
    (lowBandNoisePower hnpos hβ hρ hA)
  have hSpatial := lowBandSpatialPower hnpos hβ hρ
  have hFull := mul_le_mul_of_nonneg_left h hρ0.le
  change ρ * integratedVariance D ((freeMeasure D).restrict (lowNearLevels D u k)) ≤ _
  linarith only [hFull,mul_le_mul_of_nonneg_left hNoise hC.le,mul_le_mul_of_nonneg_left hSpatial hC.le]

end
end SKSharp
