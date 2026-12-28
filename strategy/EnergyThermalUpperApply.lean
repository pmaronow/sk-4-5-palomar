module
public import EnergyThermalCutoffRates
public import EnergyThermalActualCutoff
public import HeatRankUpperTrial
public import LowerScale

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Energy SKSharp.LowerTruncation
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency false

private theorem smallRadius_power {e : ℝ} (he : 0 < e) : Tendsto (fun n => radius n ^ e) atTop (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const (0:ℝ) e (Or.inr he.le)).tendsto.comp smallRadius
  simpa only [Function.comp_def,Real.zero_rpow he.ne'] using h

private theorem thermalUpperScales {β κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,
      2*parameter n ≤ κ*radius n^(1/4000:ℝ) ∧
      β^2*(parameter n)^32 ≤ radius n^(1/4000:ℝ) ∧ parameter n≤1/2 := by
  have hκ₀ : Tendsto (fun n => 2*radius n^((1/64:ℝ)-1/4000)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (smallRadius_power (by norm_num : 0 < (1/64:ℝ)-1/4000)).const_mul 2
  have hβ₀ : Tendsto (fun n => β^2*radius n^((1/2:ℝ)-1/4000)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (smallRadius_power (by norm_num : 0 < (1/2:ℝ)-1/4000)).const_mul (β^2)
  filter_upwards [hκ₀.eventually_le_const hκ,hβ₀.eventually_le_const (by norm_num : (0:ℝ) < 1),
    parameter_tendsto.eventually_le_const (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop (1:ℕ)]
    with n hκN hβN hnP hn
  have hr := radius_pos (by omega : 0 < n)
  have hr₀ : 0 ≤ radius n^(1/4000:ℝ) := Real.rpow_nonneg hr.le _
  refine ⟨?_,?_,hnP⟩
  · unfold parameter
    have h := mul_le_mul_of_nonneg_right hκN hr₀
    change (2*radius n^((1/64:ℝ)-1/4000))*radius n^(1/4000:ℝ) ≤ _ at h
    rw [mul_assoc,← Real.rpow_add hr,show (1/64:ℝ)-1/4000+1/4000=1/64 by ring] at h
    exact h
  · rw [parameter_sqrt,Real.sqrt_eq_rpow]
    have h := mul_le_mul_of_nonneg_right hβN hr₀
    change (β^2*radius n^((1/2:ℝ)-1/4000))*radius n^(1/4000:ℝ) ≤ _ at h
    rw [mul_assoc,← Real.rpow_add hr,show (1/2:ℝ)-1/4000+1/4000=1/2 by ring,one_mul] at h
    exact h

theorem actualUpperThermalTail {β : ℝ} (hβ : 1 < β) :
    ∃ W K : ℝ, 0 < W ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ parameter n ^ 32 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
    ∀ v : ℝ, radius n^(1/4000:ℝ) ≤ v → 2*v ≤ 1 → W*pressureWidth (atProfile O μ) ≤ v^2 →
      let D := atProfile O μ
      (∫ p in cutoffBand (2*v), physicalThermalSquare D p ∂freeMeasure D) ≤
        K*(1+Real.log (1/v))/(clockMass D.N D.β D.ρ*v) := by
  obtain ⟨W,C,d,hW,hC,hd,hGeom⟩ := actualUpperCutoffGeometry hβ
  let A := 1/(2*C)
  let G := 64*C^2
  let E := thermalRankEConstant β A (2*C)
  let L := thermalRankLConstant β
  let K := thermalUnweightedConstant β A (2*C) G d E L
  have hC₀ := zero_lt_one.trans_le hC
  have hA : 0 < A := by unfold A; positivity
  have hCC : 0 ≤ 2*C := by positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hE : 0 ≤ E := by
    unfold E thermalRankEConstant thermalRankHeatConstant thermalRankRestoreConstant restorationFactor
      SKSharp.Heat.jointRemainderFactor SKSharp.Heat.SKRow.Schedule.partitionLoss
    positivity
  have hL : 0 ≤ L := by
    unfold L thermalRankLConstant thermalRankHeatConstant
      SKSharp.Heat.jointRemainderFactor SKSharp.Heat.SKRow.Schedule.partitionLoss
    positivity
  have hK : 0 < K := by
    unfold K thermalUnweightedConstant
    have hT := add_nonneg (thermalTraceConstant_nonneg β A (2*C) hA hCC)
      (thermalFutureConstant_nonneg β A (2*C) G hG)
    positivity
  refine ⟨W,K,hW,hK,?_⟩
  filter_upwards [trialCenter_rankFourth_saved hβ,thermalUpperScales (β:=β) hA,eventually_ge_atTop (2:ℕ)]
    with n hF hBand hn
  intro ρ hρ hρ' O hNode hOrd μ hPen v hvLow hv1 hWidth
  dsimp only
  let D := atProfile O μ
  let M := clockMass D.N D.β D.ρ
  have hDn : D.N = n := hNode.1
  have hDβ : D.β = β := hNode.2.1
  have hDρ : D.ρ = ρ := hNode.2.2.1
  have hn₀ : 0 < n := by omega
  have hN : 2 ≤ D.N := hDn.symm ▸ hn
  have ht : 0 < D.ρ := hPen.1
  have hHalf : ρ ≤ 1/2 := hρ'.trans
    ((pow_le_of_le_one (parameter_pos hn₀).le (parameter_le hn₀) (by decide : (32:ℕ) ≠ 0)).trans hBand.2.2)
  have hρHalf : D.ρ ≤ 1/2 := hDρ.symm ▸ hHalf
  have hr := radius_pos hn₀
  have hv : 0 < v := (Real.rpow_pos_of_pos hr _).trans_le hvLow
  have hv₁ : v ≤ 1 := by linarith only [hv1,hv.le]
  obtain ⟨hClock,hν,hCDF,hMean,hGap⟩ := hGeom n hn ρ hρ hHalf O hNode hOrd μ hPen v ⟨hv,hv₁⟩ hWidth
  have hOρ : hardStart O.N ≤ O.ρ := hNode.1.symm ▸ hNode.2.2.1.symm ▸ hρ
  have hAtom := trialCenterAtomless O D hOρ hPen
  have hTransport := (trialCenterClock O D hOρ hN hρHalf hPen).2
  have hcont := hTransport.2.2.2.1
  have hSpeeds := thermalSpeed_bounds D hDβ hN hρHalf
  have hSpeed : scalarSpeed D ≤ β^2 := hSpeeds.2.1.2
  have hα : incidentVariance D ∈ Icc 0 (β^2) :=
    ⟨hClock.2.1.le,hSpeeds.2.2.trans hSpeed⟩
  have hB : (thermalBeta D)^2 ≤ β^2 := by
    rw [thermalBeta,Real.sq_sqrt hClock.2.2.1.le]
    exact hSpeed
  have hNv : (D.N:ℝ)⁻¹ ≤ v := by
    rw [hDn,← radius_five,← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_ge hr (radius_le hn₀) (by norm_num)).trans hvLow
  have hMv : M ≤ (D.N:ℝ)*v := by
    unfold M clockMass fieldSpeed
    rw [hDβ,hDρ]
    exact mul_le_mul_of_nonneg_left
      (((mul_le_mul_of_nonneg_left hρ' (sq_nonneg β)).trans hBand.2.1).trans hvLow) (Nat.cast_nonneg _)
  have hCdf (p : Level) (hp : p ∈ cutoffBand v) : A*(p:ℝ) ≤ cdf D p :=
    hCDF p ⟨(show v/2 ≤ v by linarith only [hv.le]).trans hp,p.property.2⟩
  let δ := parameter n
  have hδ : 0 < δ := parameter_pos hn₀
  have hδ₁ : δ ≤ 1 := parameter_le hn₀
  let Q := thermalRankTest D hδ hδ₁ hcont
  have hBase (p : Level) (hp : p ∈ cutoffBand v) : rankBump D δ p = 0 := by
    have hSplit : 2*δ ≤ cdf D p :=
      (hBand.1.trans (mul_le_mul_of_nonneg_left (hvLow.trans hp) hA.le)).trans (hCdf p hp)
    exact rankBump_zero D hδ hδ₁ ((min_le_left _ _).trans hSplit)
  have hFr : radius n^(1/500:ℝ) ≤ v^3 := by
    have h := Real.rpow_le_rpow_of_exponent_ge hr (radius_le hn₀)
      (by norm_num : 3*(1/4000:ℝ) ≤ 1/500)
    refine h.trans_eq ?_ |>.trans (pow_le_pow_left₀ (Real.rpow_nonneg hr.le _) hvLow 3)
    rw [mul_comm]
    exact Real.rpow_mul_natCast hr.le (1/4000:ℝ) 3
  have hFour : rankFourthIntegral D (rankCharge D δ) ≤ v^3/M :=
    (hF ρ hρ hρ' O hNode hOrd μ hPen).trans (div_le_div_of_nonneg_right hFr (clockMass_pos D ht).le)
  have hErr := actualRankCutoffResidual_le_thermalCost D (n:=n-1) (by omega)
    (by rw [hDn]; omega) ⟨ht,hρHalf.trans_lt (by norm_num)⟩ hClock hAtom hv hv₁ hA hCC hν hCdf
    hNv hMv hα hSpeed (by rw [hDβ]) Q hBase hFour
  have hgp : ∀ᵐ (p : Level) ∂(freeMeasure D).restrict (cutoffBand v),
      d*(p:ℝ)^2 ≤ 1-incidentVariance D*scalarDiagonalCoefficient (thermalBeta D) (imageProfile D)
        (varianceMap D p) (cdf D p) :=
    (ae_restrict_mem (μ:=freeMeasure D) (cutoffBand_measurable v)).mono (fun p hp => hGap p hp)
  exact actualThermalTail_rate D hN ht hClock hAtom hv hv1 hd hA hCC hG hE hL hα.2 hB hν hMean hCDF hgp hErr

end
end SKSharp.Thermal
