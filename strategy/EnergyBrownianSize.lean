module
public import QuantitativePaper.VectorTiltedIncrementMoments

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper
open scoped NNReal
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

theorem increment_norm_L2 (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (r u : ℝ≥0) (hru : r ≤ u) :
    let b := fun ω : VectorDisorderBrownianSample n => ‖disorderVectorBrownianIncrement r u ω‖
    let P := vectorMeasureDisorderTilt μ β t a
    MemLp b 2 P ∧ lpNorm b 2 P =
      Real.sqrt ((u:ℝ)-r) * Real.sqrt (vectorGaussianNormMoment n 2) := by
  let b := fun ω : VectorDisorderBrownianSample n => ‖disorderVectorBrownianIncrement r u ω‖
  let P := vectorMeasureDisorderTilt (n := n) μ β t a
  have hd : 0 ≤ (u:ℝ)-r := sub_nonneg.mpr (show (r:ℝ) ≤ u from hru)
  have hb : ∀ ω, 0 ≤ b ω := fun _ => norm_nonneg _
  have hm : AEStronglyMeasurable b P :=
    (measurable_disorderVectorBrownianIncrement r u).norm.aestronglyMeasurable
  have hi : Integrable (fun ω => b ω^2) P := integrable_tilted_increment_norm_pow μ β t a ht r u hru 2
  have hk : MemLp b 2 P := by
    apply (integrable_norm_rpow_iff hm (by norm_num : (2:ENNReal) ≠ 0) (by norm_num)).mp
    simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat,Real.norm_of_nonneg (hb _)] using hi
  refine ⟨hk,?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm]
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat,Real.norm_of_nonneg (hb _)]
  rw [show (2:ℝ)⁻¹ = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  have he : (∫ ω, b ω^2 ∂P) = ((u:ℝ)-r) * vectorGaussianNormMoment n 2 := by
    rw [show (∫ ω, b ω^2 ∂P) = Real.sqrt ((u:ℝ)-r)^2 * vectorGaussianNormMoment n 2 from
      integral_tilted_increment_norm_pow μ β t a ht r u hru 2,Real.sq_sqrt hd]
  rw [he,Real.sqrt_mul hd]

theorem increment_normSq_L2 (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (r u : ℝ≥0) (hru : r ≤ u) :
    let b := fun ω : VectorDisorderBrownianSample n => ‖disorderVectorBrownianIncrement r u ω‖^2
    let P := vectorMeasureDisorderTilt μ β t a
    MemLp b 2 P ∧ lpNorm b 2 P =
      ((u:ℝ)-r) * Real.sqrt (vectorGaussianNormMoment n 4) := by
  let b := fun ω : VectorDisorderBrownianSample n => ‖disorderVectorBrownianIncrement r u ω‖^2
  let P := vectorMeasureDisorderTilt (n := n) μ β t a
  have hd : 0 ≤ (u:ℝ)-r := sub_nonneg.mpr (show (r:ℝ) ≤ u from hru)
  have hb : ∀ ω, 0 ≤ b ω := fun _ => sq_nonneg _
  have hm : AEStronglyMeasurable b P :=
    ((measurable_disorderVectorBrownianIncrement r u).norm.pow_const 2).aestronglyMeasurable
  have hi : Integrable (fun ω => b ω^2) P := by
    unfold b
    simpa only [← pow_mul, show 2*2=4 by decide] using
      integrable_tilted_increment_norm_pow μ β t a ht r u hru 4
  have hk : MemLp b 2 P := by
    apply (integrable_norm_rpow_iff hm (by norm_num : (2:ENNReal) ≠ 0) (by norm_num)).mp
    simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat,Real.norm_of_nonneg (hb _)] using hi
  refine ⟨hk,?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm]
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat,Real.norm_of_nonneg (hb _)]
  rw [show (2:ℝ)⁻¹ = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  have he₀ : (∫ ω, b ω^2 ∂P) = Real.sqrt ((u:ℝ)-r)^4 * vectorGaussianNormMoment n 4 := by
    unfold b
    simpa only [← pow_mul, show 2*2=4 by decide] using
      integral_tilted_increment_norm_pow μ β t a ht r u hru 4
  have he : (∫ ω, b ω^2 ∂P) = ((u:ℝ)-r)^2 * vectorGaussianNormMoment n 4 := by
    rw [he₀,show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hd]
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd]

end
end SKSharp.Energy
