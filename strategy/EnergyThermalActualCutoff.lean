module
public import EnergyThermalMean
public import EnergyThermalUpperGeometry

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology

namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

theorem actualUpperCutoffGeometry {β : ℝ} (hβ : 1 < β) :
    ∃ W C δ : ℝ, 0 < W ∧ 1 ≤ C ∧ 0 < δ ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
    ∀ v ∈ Ioc (0:ℝ) 1, W*pressureWidth (atProfile O μ) ≤ v^2 →
    let D := atProfile O μ
    VarianceClockGeometry D ∧
    Thermal.CutoffMassBound (freeMeasure D) v (2*C) ∧
    (∀ x ∈ Icc (v/2) 1, (1/(2*C))*x ≤ cdf D x) ∧
    (∀ p : Level, expectedSelfOverlap D p ≤ (64*C^2)*max (p:ℝ) v) ∧
    ∀ p : Level, v ≤ (p:ℝ) →
    δ*(p:ℝ)^2 ≤ 1-incidentVariance D*Thermal.scalarDiagonalCoefficient
      (Real.sqrt (scalarSpeed D)) (imageProfile D) (varianceMap D p) (cdf D p) := by
  obtain ⟨W,C,hW,hC,hRoot⟩ := trialCenterCDFEnvelope hβ
  obtain ⟨K,hK,hKupper⟩ := actualImageMultiplier_upper hβ
  have hW₀ := zero_lt_one.trans_le hW
  have hC₀ := zero_lt_one.trans_le hC
  have hβ₀ := zero_lt_one.trans hβ
  obtain ⟨δ,hδ,hGap⟩ := thermalCutoff_gap_of_multiplier (κ:=1/(2*C)) (c:=1/(2*C^2))
    hβ₀ (by positivity) (by positivity)
  let W₁ := 4*C^2*W + K/δ
  refine ⟨W₁,C,δ,by unfold W₁; positivity,hC,hδ,?_⟩
  intro n hn ρ hρ hρ₁ O hO hOrd μ hp v hv hSmall
  dsimp only at hSmall ⊢
  let D := atProfile O μ
  have hN : 2 ≤ D.N := hO.1 ▸ hn
  have hDB : D.β = β := hO.2.1
  have hDT : D.ρ ≤ 1/2 := hO.2.2.1 ▸ hρ₁
  have hTO : hardStart O.N ≤ O.ρ := hO.1.symm ▸ hO.2.2.1.symm ▸ hρ
  obtain ⟨hClock,hMass⟩ := trialCenterClock O D hTO hN hDT hp
  obtain ⟨hD₁,hRootD⟩ := hRoot n hn ρ hρ hρ₁ O hO hOrd μ hp
  have hd0 : 0 ≤ W*pressureWidth D := (inv_nonneg.mpr (Nat.cast_nonneg n)).trans hD₁
  have hP : 0 ≤ pressureWidth D := nonneg_of_mul_nonneg_right hd0 hW₀
  have hΔ : W*pressureWidth D ≤ v/(4*C^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hl := mul_le_mul_of_nonneg_right (show 4*C^2*W ≤ W₁ from le_add_of_nonneg_right (by positivity)) hP
    have hvv : v^2 ≤ v := by nlinarith only [mul_nonneg hv.1.le (sub_nonneg.mpr hv.2)]
    exact (le_of_eq (by ring)).trans ((hl.trans hSmall).trans hvv)
  have hV : W*pressureWidth D ≤ v := by
    refine hΔ.trans (div_le_self hv.1.le ?_)
    have h := one_le_pow₀ (n:=2) hC
    linarith only [h]
  obtain ⟨hm,hCDF,hφ⟩ := thermalCutoff_of_rootWidth D hC hv.1 hd0 hΔ hRootD hMass
  refine ⟨hClock,hm,hCDF,mean_le_cutoff_of_rootWidth D hClock hC hv.1 hV hRootD
    (expectedSelfOverlap_monotone_of_penalized D (trialCenter O) hp) (fun p => (expectedSelfOverlap_bounds_of_deps D p).2),?_⟩
  intro p hpv
  have hcdf : (1/(2*C))*(p:ℝ) ≤ cdf D p := hCDF p
    ⟨(by linarith only [hv.1.le] : v/2 ≤ v).trans hpv,p.property.2⟩
  refine hGap D hDB hN hDT v hv.1 p hpv hcdf (hφ p hpv) ?_
  have hKp : K*pressureWidth D ≤ δ*v^2 := by
    have hl := (mul_le_mul_of_nonneg_right (show K/δ ≤ W₁ from le_add_of_nonneg_left (by positivity)) hP).trans hSmall
    have hh := mul_le_mul_of_nonneg_left hl hδ.le
    exact (le_of_eq (by field_simp [hδ.ne'])).trans hh
  exact (hKupper n hn ρ hρ hρ₁ O hO hOrd μ hp (varianceMap D p) (varianceMap D p).property).trans
    (add_le_add le_rfl hKp)

end
end SKSharp.Energy
