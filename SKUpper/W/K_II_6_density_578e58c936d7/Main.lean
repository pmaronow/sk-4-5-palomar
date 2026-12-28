module
public import SKUpper.Statements.II.MomentWindowGoals

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

public theorem SKUpper.W.K_II_6_density_578e58c936d7.main :
    SKUpper.RestrictedWindowDensityStatement := by
  intro D π r hr hdom
  let μ : Measure SKUpper.Level := SKUpper.freeMeasure D
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / r)
  let ν : Measure SKUpper.Level := c • μ
  let g : SKUpper.Level → ℝ≥0∞ := π.rnDeriv ν
  let f : SKUpper.Level → ℝ := fun w => (c * g w).toReal
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  have hc0 : c ≠ 0 := ne_of_gt hcpos
  have hcTop : c ≠ ∞ := by
    dsimp [c]
    exact ENNReal.ofReal_ne_top
  have hπν : π ≪ ν := by
    exact Measure.absolutelyContinuous_of_le hdom
  letI : IsFiniteMeasure μ := by
    dsimp [μ, SKUpper.freeMeasure]
    infer_instance
  letI : IsFiniteMeasure ν := by
    dsimp [ν]
    exact μ.smul_finite hcTop
  letI : SigmaFinite ν := by infer_instance
  have hμν : μ ≪ ν := by
    exact Measure.absolutelyContinuous_smul hc0
  letI : IsFiniteMeasure π := isFiniteMeasure_of_le ν hdom
  have hgMeas : Measurable g := by
    exact Measure.measurable_rnDeriv _ _
  have hgBoundν : g ≤ᵐ[ν] 1 := by
    exact Measure.rnDeriv_le_one_of_le hdom
  have hgBoundμ : g ≤ᵐ[μ] 1 := hμν.ae_le hgBoundν
  have hfMeas : Measurable f := by
    dsimp [f]
    exact (measurable_const.mul hgMeas).ennreal_toReal
  have hπeq : π = ν.withDensity g := by
    exact (Measure.withDensity_rnDeriv_eq π ν hπν).symm
  have hconvert : ν.withDensity g = μ.withDensity (fun w => c * g w) := by
    calc
      ν.withDensity g = c • μ.withDensity g := by
        dsimp [ν]
        exact withDensity_smul_measure c g
      _ = μ.withDensity (fun w => c * g w) := by
        symm
        exact withDensity_smul c hgMeas
  have hfg : (fun w => ENNReal.ofReal (f w)) =ᵐ[μ] (fun w => c * g w) := by
    filter_upwards [hgBoundμ] with w hw
    have hle : c * g w ≤ c := by
      calc
        c * g w ≤ c * 1 := by gcongr; simpa using hw
        _ = c := by simp
    have hfinite : c * g w ≠ ∞ := by
      exact ne_of_lt (lt_of_le_of_lt hle (by finiteness))
    change ENNReal.ofReal ((c * g w).toReal) = c * g w
    exact ENNReal.ofReal_toReal hfinite
  have hrange : ∀ᵐ w ∂μ, f w ∈ Icc 0 (1 / r) := by
    filter_upwards [hgBoundμ] with w hw
    have hle : c * g w ≤ c := by
      calc
        c * g w ≤ c * 1 := by gcongr; simpa using hw
        _ = c := by simp
    have hbound := ENNReal.toReal_mono hcTop hle
    have hcReal : c.toReal = 1 / r := by
      dsimp [c]
      exact ENNReal.toReal_ofReal (le_of_lt (one_div_pos.mpr hr))
    change (c * g w).toReal ∈ Icc 0 (1 / r)
    exact ⟨ENNReal.toReal_nonneg, by simpa [hcReal] using hbound⟩
  refine ⟨f, hfMeas, ?_, hrange⟩
  calc
    π = ν.withDensity g := hπeq
    _ = μ.withDensity (fun w => c * g w) := hconvert
    _ = μ.withDensity (fun w => ENNReal.ofReal (f w)) :=
      withDensity_congr_ae hfg.symm

end
