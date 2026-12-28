module
public import QuantitativeFollowup.ScalarFutureContinuity
public import QuantitativeFollowup.AnisotropicRecordedProfileTree
public import QuantitativeFollowup.FollowupCavityDecouplingGradient

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory QuantitativeFollowup QuantitativePaper FourPapersCommon Paper
open scoped NNReal

namespace SKUpper

def scalarRestartSpinModel (β : ℝ) (hβ : 0 < β) : AnisotropicSpinModel 1 :=
  followupCavitySpinModel 0 β 1 hβ (by norm_num) 0 (by simp)

private theorem scalarRestartTemperature (β : ℝ) (hβ : 0 < β) :
    followupCavityScalarBeta 0 β 1 = β := by
  simp [followupCavityScalarBeta, followupCavityD, followupCavityC, followupCavityAlpha,
    Real.sqrt_sq_eq_abs, abs_of_pos hβ]

theorem scalarRestartSpinModel_variance (β : ℝ) (hβ : 0 < β) (i : Fin 1) :
    (scalarRestartSpinModel β hβ).variance i = β ^ 2 := by
  rw [show i = Fin.last 0 from Subsingleton.elim _ _]
  rw [scalarRestartSpinModel, followupCavitySpinModel_variance_last, followupCavityB_zero]
  simp [followupCavityD, followupCavityC, followupCavityAlpha]

private theorem scalarRestartNoise (β : ℝ) (hβ : 0 < β) (x : Field 1) :
    anisotropicNoiseMap (scalarRestartSpinModel β hβ) x 0 = β * x 0 := by
  rw [anisotropicNoiseMap_apply, scalarRestartSpinModel_variance, Real.sqrt_sq_eq_abs,
    abs_of_pos hβ]

private theorem scalarRestartMagnetization (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) (g : AnisotropicDisorder 1) (x : Field 1) :
    anisotropicMeasureTailMagnetization (scalarRestartSpinModel β hβ) μ q
      (anisotropicParameterPoint g x) 0 = Paper.parisiGradient β μ (q, x 0) := by
  simpa only [scalarRestartSpinModel, scalarRestartTemperature β hβ,
    show Fin.last 0 = (0 : Fin 1) from rfl] using
    followupCavityMeasureGradient_last_zero μ 0 β 1 hβ (by norm_num) q g x

theorem scalarRestart_endpoint (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure)
    (r z : Paper.Overlap) (hrz : r ≤ z) (g : AnisotropicDisorder 1) (x : Field 1)
    (V : VectorWienerPath 1) (hV : V 0 0 = 0) :
    anisotropicNoiseMap (scalarRestartSpinModel β hβ)
      (anisotropicRestartNoiseStatePath (scalarRestartSpinModel β hβ) μ r
        ((g, anisotropicInverseNoiseMap (scalarRestartSpinModel β hβ) x), V)
        ((z : ℝ) - (r : ℝ))) 0 =
      scalarFutureEndpointExtended β μ r z (x 0) (V 0) := by
  let A := scalarRestartSpinModel β hβ
  let d := vectorTimeShiftDriftData (anisotropicWhitenedDriftData A μ g) (r : ℝ).toNNReal
  let H := vectorRestartHorizon r
  let X₀ : VectorNoiseInitialData 1 := ((0, anisotropicInverseNoiseMap A x), V)
  let Y := vectorNoiseStatePath d 1 H X₀
  let read := (EuclideanSpace.proj (0 : Fin 1)).comp (anisotropicNoiseMap A)
  let X := fun s : ℝ => read (Y s)
  let W := Paper.parisiNoiseExtension zero_le_one (V 0)
  have hY : Continuous Y := continuous_vectorNoiseStatePath d 1 H X₀
  have hX : Continuous X := read.continuous.comp hY
  have hH : (H : ℝ) = 1 - (r : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr r.property.2)
  have hW : Continuous W := Paper.continuous_parisiNoiseExtension zero_le_one _
  have hInit : read X₀.1.2 = x 0 := by
    change anisotropicNoiseMap A (anisotropicInverseNoiseMap A x) 0 = x 0
    rw [anisotropicNoiseMap_inverseNoise]
  have hDrift (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 - (r : ℝ))) :
      read (d.drift s.toNNReal X₀.1.1 (Y s)) =
        β ^ 2 * Paper.parisiCDF (parisiRestartMeasure μ r r.property.1) s *
          parisiRestartGradient β μ r s (X s) := by
    have hs' : (r : ℝ) + s ∈ Icc (0 : ℝ) 1 :=
      ⟨add_nonneg r.property.1 hs.1, by linarith [hs.2]⟩
    change anisotropicNoiseMap A (anisotropicWhitenedDrift A μ g
      ((r : ℝ).toNNReal + s.toNNReal) 0 (Y s)) 0 = _
    have htime : (((r : ℝ).toNNReal + s.toNNReal : ℝ≥0) : ℝ) = (r : ℝ) + s := by
      rw [NNReal.coe_add, Real.coe_toNNReal _ r.property.1, Real.coe_toNNReal _ hs.1]
    dsimp only [A, anisotropicWhitenedDrift]
    rw [scalarRestartNoise, PiLp.smul_apply, smul_eq_mul, scalarRestartNoise, htime,
      projIcc_of_mem zero_le_one hs']
    have hParam : anisotropicDisorderInjection 1 g +
        anisotropicFieldInjection 1 (anisotropicNoiseMap A (Y s)) =
        anisotropicParameterPoint g (anisotropicNoiseMap A (Y s)) :=
      (anisotropicParameterPoint_field g _).symm
    change β * (Paper.parisiCDF μ ((r : ℝ) + s) *
      (β * anisotropicMeasureTailMagnetization A μ ⟨(r : ℝ) + s, hs'⟩
        (anisotropicDisorderInjection 1 g + anisotropicFieldInjection 1 (anisotropicNoiseMap A (Y s))) 0)) = _
    rw [hParam, scalarRestartMagnetization β hβ, parisiCDF_restart μ r r.property.1 s hs.1]
    change β * (Paper.parisiCDF μ ((r : ℝ) + s) *
      (β * Paper.parisiGradient β μ ((r : ℝ) + s, X s))) =
      β ^ 2 * Paper.parisiCDF μ ((r : ℝ) + s) *
        Paper.parisiGradient β μ ((r : ℝ) + s, X s)
    ring
  have hXeq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 - (r : ℝ))) :
      X t = x 0 + β * W t +
        ∫ s in 0..t, β ^ 2 * Paper.parisiCDF (parisiRestartMeasure μ r r.property.1) s *
          parisiRestartGradient β μ r s (X s) := by
    have htH : t ∈ Icc (0 : ℝ) (H : ℝ) := hH ▸ ht
    have hIntegrable :
        IntervalIntegrable (fun s : ℝ => d.drift s.toNNReal X₀.1.1 (Y s)) volume 0 t := by
      apply (intervalIntegrable_const (c := (d.bound : ℝ))).mono_fun'
        (d.measurable.comp (continuous_real_toNNReal.measurable.prodMk
          (measurable_const.prodMk hY.measurable))).aestronglyMeasurable
      exact .of_forall fun s => d.norm_le _ _ _
    have hEq := congrArg read (vectorNoiseStatePath_equation d 1 H X₀ t htH)
    change X t = read (X₀.1.2 + (1 : ℝ) • vectorContinuousNoise V t +
      ∫ s in 0..t, d.drift s.toNNReal X₀.1.1 (Y s)) at hEq
    rw [map_add, map_add, one_smul, hInit, ← read.intervalIntegral_comp_comm hIntegrable] at hEq
    have hNoise : read (vectorContinuousNoise V t) = β * W t := by
      change anisotropicNoiseMap A (vectorContinuousNoise V t) 0 = β * W t
      rw [show A = scalarRestartSpinModel β hβ from rfl, scalarRestartNoise]
      change β * (V 0 (projIcc (0 : ℝ) 1 zero_le_one t) - V 0 0) = _
      rw [hV, sub_zero]
      rfl
    rw [hEq, hNoise]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hDrift s ⟨hs.1, hs.2.trans ht.2⟩
  have he := Paper.parisiStateReal_unique β (x 0) (parisiRestartMeasure μ r r.property.1)
    (parisiRestartGradient β μ r) (continuous_parisiRestartGradient β μ r)
    (norm_parisiRestartGradient_le_one β μ r) (lipschitzWith_parisiRestartGradient β μ r)
    (1 - (r : ℝ)) (sub_nonneg.mpr r.property.2) W hW X hX hXeq
  let t := (z : ℝ) - (r : ℝ)
  have ht : t ∈ Icc (0 : ℝ) (1 - (r : ℝ)) :=
    ⟨sub_nonneg.mpr hrz, sub_le_sub_right z.property.2 _⟩
  let S := scalarRestartFlow β μ r r.property.1 (x 0) (V 0)
  have hs := Paper.parisiStateReal_unique β (x 0) (parisiRestartMeasure μ r r.property.1)
    (parisiRestartGradient β μ r) (continuous_parisiRestartGradient β μ r)
    (norm_parisiRestartGradient_le_one β μ r) (lipschitzWith_parisiRestartGradient β μ r)
    (1 - (r : ℝ)) (sub_nonneg.mpr r.property.2) W hW S
    (continuous_scalarRestartFlow β μ r r.property.1 (x 0) (V 0)) (by
      intro u hu
      exact scalarRestartFlow_equation β μ r r.property.1 (x 0) (V 0) u
        ⟨hu.1, by linarith [hu.2, r.property.1]⟩)
  rw [scalarFutureEndpointExtended_eq β μ r z hrz, scalarPhysicalRestartEndpoint_eq_flow]
  exact (he ht).trans (hs ht).symm

end SKUpper
