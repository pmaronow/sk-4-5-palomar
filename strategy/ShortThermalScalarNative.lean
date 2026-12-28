module
public import ShortThermalScalar
public import FRSB.GammaHigher

@[expose] public section

open Set MeasureTheory FRSB
open scoped NNReal

namespace SKSharp.Thermal
noncomputable section

abbrev ScalarTime := Icc (0 : ℝ≥0) 1

def scalarMagnetization (β : ℝ) (μ : Paper.ParisiMeasure) (s : ScalarTime) :
    Paper.BrownianSample → ℝ := M β μ (s.val : ℝ)

theorem scalarMagnetization_abs_le (β : ℝ) (μ : Paper.ParisiMeasure) (s : ScalarTime)
    (ω : Paper.BrownianSample) : |scalarMagnetization β μ s ω| ≤ 1 := by
  have h := Paper.norm_parisiGradient_le_one β μ ((s.val : ℝ), optimalStateReal β μ ω (s.val : ℝ))
  simpa [scalarMagnetization, M, jetProcess, parisiSpatialJet_one, Real.norm_eq_abs] using h

theorem gammaPrime_bound (β : ℝ) (μ : Paper.ParisiMeasure) (s : ℝ) :
    ‖GammaPrime β μ s‖ ≤ β^2 := by
  change ‖β^2*(∫ ω, (jetProcess β μ 2 s ω)^2 ∂Paper.canonicalBrownianMeasure)‖ ≤ _
  have hn : 0 ≤  ∫ ω, (jetProcess β μ 2 s ω)^2 ∂Paper.canonicalBrownianMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hn)]
  calc
    _ ≤ β^2 * (∫ _ : Paper.BrownianSample, (1 : ℝ) ∂Paper.canonicalBrownianMeasure) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _)
      filter_upwards with ω
      have h := Paper.norm_parisiHessian_le_one_all β μ (s, optimalStateReal β μ ω s)
      have hh : |jetProcess β μ 2 s ω| ≤ 1 := by
        simpa [jetProcess, parisiSpatialJet_two, Real.norm_eq_abs] using h
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq (one_pow _)
    _ = _ := by simp [integral_const]

theorem nativeScalar_increment_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p u : ScalarTime} (hpu : p ≤ u) :
    (∫ ω, (scalarMagnetization β μ u ω - scalarMagnetization β μ p ω)^2
      ∂Paper.canonicalBrownianMeasure) ≤ β^2 * ((u.val : ℝ) - (p.val : ℝ)) := by
  let U := (u.val : ℝ)
  let P := (p.val : ℝ)
  have hp : P ∈ Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg _, by exact_mod_cast p.property.2⟩
  have hu : U ∈ Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg _, by exact_mod_cast u.property.2⟩
  have hPU : P ≤ U := by exact_mod_cast hpu
  have hDelta :
      (∫ ω, (scalarMagnetization β μ u ω - scalarMagnetization β μ p ω)^2
        ∂Paper.canonicalBrownianMeasure) = Gamma β μ U - Gamma β μ P :=
    incrementSquare_eq_diff (martingale_M β hβ μ) (scalarMagnetization_abs_le β μ) hpu
  rw [hDelta]
  have hLip := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => hasDerivWithinAt_Gamma_GammaPrime β hβ μ hs)
    (fun s _ => gammaPrime_bound β μ s) hp hu
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hPU)] at hLip
  exact (le_abs_self _).trans hLip

theorem nativeScalar_common_coefficients (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p q u : ScalarTime} (hpq : p ≤ q) (hqu : q ≤ u) :
    |scalarB Paper.canonicalBrownianMeasure (scalarMagnetization β μ) p q +
      scalarE Paper.canonicalBrownianMeasure (scalarMagnetization β μ) p q u| +
      |scalarE Paper.canonicalBrownianMeasure (scalarMagnetization β μ) p q u| ≤
      4*β^2*((u.val : ℝ) - (p.val : ℝ)) := by
  refine (scalar_common_coefficients (martingale_M β hβ μ)
    (scalarMagnetization_abs_le β μ) hpq hqu).trans ?_
  exact (mul_le_mul_of_nonneg_left (nativeScalar_increment_le β hβ μ (hpq.trans hqu))
    (by norm_num)).trans_eq (mul_assoc _ _ _).symm

end
end SKSharp.Thermal
