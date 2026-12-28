module
public import EnergyScalarDistance
public import EnergyThermalGeometry
public import KTrialStability

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 790000
set_option backward.isDefEq.respectTransparency false

theorem thermalSpeed_half_le (D : Trial) (hN : 2 ≤ D.N) : D.β^2/2 ≤ scalarSpeed D := by
  have hN' : (2:ℝ) ≤ (D.N:ℝ) := by exact_mod_cast hN
  have hd : |scalarSpeed D-D.β^2| ≤ D.β^2/2 := (scalarSpeed_error_le D).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hN')
  linarith only [(abs_le.mp hd).1]

theorem actualImageMultiplier_upper {β : ℝ} (hβ : 1 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
    let D := atProfile O μ
    ∀ z ∈ Icc (0:ℝ) 1, imageMultiplier D z ≤ 1+C*pressureWidth D := by
  obtain ⟨J⟩ := hasCore hβ
  obtain ⟨K,hK,hStab⟩ := Scalar.multiplier_stability_near_support hβ J
  obtain ⟨C,hC,hDist⟩ := trialCenter_imageCDFDistance hβ
  obtain ⟨W,C₀,hW,hC₀,hWidth⟩ := trialCenterCDFEnvelope hβ
  refine ⟨K*(C+β^2*W),by positivity,?_⟩
  intro n hn ρ hρ hρ₁ O ho hOrd μ hp
  dsimp only
  let D := atProfile O μ
  have hN : D.N = n := ho.1
  have hβD : D.β = β := ho.2.1
  have hTime : D.ρ = ρ := ho.2.2.1
  have hN₀ : 2 ≤ D.N := hN.symm ▸ hn
  have hρD : D.ρ ≤ 1/2 := hTime.symm ▸ hρ₁
  have hSpeed : scalarSpeed D ∈ Icc (β^2/2) (β^2) :=
    ⟨by rw [← hβD]; exact thermalSpeed_half_le D hN₀,(thermalSpeed_bounds D hβD hN₀ hρD).2.1.2⟩
  obtain ⟨hΔ,_,_,_⟩ := hWidth n hn ρ hρ hρ₁ O ho hOrd μ hp
  have hError : |scalarSpeed D-β^2| ≤ β^2*(W*pressureWidth D) := calc
    _ ≤ D.β^2/(D.N:ℝ) := by rw [← hβD]; exact scalarSpeed_error_le D
    _ = β^2*(n:ℝ)⁻¹ := by rw [hβD,hN,div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left hΔ (sq_nonneg _)
  intro z hz
  have h := (hStab (scalarSpeed D) hSpeed (imageProfile D) z hz).1
  change imageMultiplier D z ≤ 1+K*(Paper.parisiCDFDistance (imageProfile D) (scalarReference β)+|scalarSpeed D-β^2|) at h
  exact h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (hDist n hn ρ hρ hρ₁ O ho hOrd μ hp) hError) hK.le)).trans_eq (by ring))

end
end SKSharp.Energy
