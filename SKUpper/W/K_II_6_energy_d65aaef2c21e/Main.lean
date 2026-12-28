module
public import SKUpper.Statements.II.WeightedPlantedVarianceParts
public import SKUpper.Statements.II.MomentWindowGoals

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace SKUpper.W.K_II_6_energy_d65aaef2c21e

abbrev K6Space {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) : MeasurableSpace Ω :=
  @NullMeasurableSpace.instMeasurableSpace Ω m0 μ

abbrev K6Meas {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) :
    @Measure Ω (K6Space μ) :=
  @Measure.completion Ω m0 μ

theorem K6_le {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) : m0 ≤ K6Space μ :=
  fun _ hs => hs.nullMeasurableSet

theorem K6_trim {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) :
    (K6Meas μ).trim (K6_le μ) = μ :=
  Measure.ext fun s hs => by
    rw [trim_measurableSet_eq (K6_le μ) hs]
    rfl

theorem K6_condExp_rep {Ω : Type*} (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) (g : Ω → ℝ) :
    ∃ h0 : Ω → ℝ, Measurable[m0] h0 ∧ (K6Meas μ)[g | m] =ᵐ[μ] h0 := by
  by_cases hm : m ≤ K6Space μ
  · have hmeas : Measurable[K6Space μ] ((K6Meas μ)[g | m]) :=
      ((stronglyMeasurable_condExp (m := m) (μ := K6Meas μ) (f := g)).mono hm).measurable
    have hae : AEMeasurable ((K6Meas μ)[g | m]) μ :=
      NullMeasurable.aemeasurable hmeas
    exact ⟨hae.mk _, hae.measurable_mk, hae.ae_eq_mk⟩
  · refine ⟨fun _ => 0, measurable_const, ?_⟩
    rw [condExp_of_not_le hm]
    exact Filter.Eventually.of_forall fun _ => rfl

theorem K6_core {Ω : Type*} (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) (g : Ω → ℝ) (hg : MemLp g 2 μ) :
    MemLp ((K6Meas μ)[g | m]) 2 μ ∧
      ∫ z, ((K6Meas μ)[g | m] z) ^ 2 ∂μ ≤ ∫ z, g z ^ 2 ∂μ := by
  have hgc : MemLp g 2 (K6Meas μ) := by
    refine memLp_of_memLp_trim (K6_le μ) ?_
    rw [K6_trim μ]
    exact hg
  have hPc : MemLp ((K6Meas μ)[g | m]) 2 (K6Meas μ) :=
    MemLp.condExp (m := m) (by norm_num) hgc
  have hint : Integrable (fun z => ‖g z‖ ^ (2 : ℝ)) (K6Meas μ) := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hgc.integrable_sq
  have hJ := integral_norm_condExp_rpow_le (m := m) (μ := K6Meas μ) (p := 2)
    (by norm_num) hint
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs] at hJ

  have hsqRaw : AEStronglyMeasurable[m0] (fun z => g z ^ 2) ((K6Meas μ).trim (K6_le μ)) := by
    rw [K6_trim μ]
    exact hg.integrable_sq.aestronglyMeasurable
  have hRhs : ∫ z, g z ^ 2 ∂(K6Meas μ) = ∫ z, g z ^ 2 ∂μ := by
    have h := integral_trim_ae (K6_le μ) hsqRaw
    rw [K6_trim μ] at h
    exact h

  obtain ⟨h0, hh0, hPh0⟩ := K6_condExp_rep m μ g
  have hPh0' : (K6Meas μ)[g | m] =ᵐ[K6Meas μ] h0 := hPh0
  have hLhs : ∫ z, ((K6Meas μ)[g | m] z) ^ 2 ∂(K6Meas μ) = ∫ z, h0 z ^ 2 ∂μ := by
    have h1 : ∫ z, ((K6Meas μ)[g | m] z) ^ 2 ∂(K6Meas μ) =
        ∫ z, h0 z ^ 2 ∂(K6Meas μ) :=
      integral_congr_ae (hPh0'.mono fun z hz => by simp only [hz])
    have hsq0 : AEStronglyMeasurable[m0] (fun z => h0 z ^ 2) ((K6Meas μ).trim (K6_le μ)) := by
      rw [K6_trim μ]
      exact (hh0.pow_const 2).aestronglyMeasurable
    have h2 := integral_trim_ae (K6_le μ) hsq0
    rw [K6_trim μ] at h2
    rw [h1]
    exact h2

  have hPraw : MemLp ((K6Meas μ)[g | m]) 2 μ := by
    have hh0tr : MemLp h0 2 ((K6Meas μ).trim (K6_le μ)) := by
      unfold MemLp
      rw [eLpNorm_trim (K6_le μ) hh0.stronglyMeasurable, ← eLpNorm_congr_ae hPh0']
      exact hPc.eLpNorm_lt_top
    rw [K6_trim μ] at hh0tr
    exact MemLp.ae_eq hPh0.symm hh0tr
  refine ⟨hPraw, ?_⟩
  have hPμ : ∫ z, ((K6Meas μ)[g | m] z) ^ 2 ∂μ = ∫ z, h0 z ^ 2 ∂μ :=
    integral_congr_ae (hPh0.mono fun z hz => by simp only [hz])
  rw [hPμ, ← hLhs, ← hRhs]
  exact hJ

public theorem main : SKUpper.WeightedPlantedVarianceContinuumWeightedEnergyStatement →
    SKUpper.RestrictedWindowDensityStatement →
    SKUpper.ProjectedWindowEnergyOfDepsStatement := by
  intro hEnergyOuter hDensityOuter
  unfold SKUpper.ProjectedWindowEnergyOfDepsStatement
  intro hEnergy hDensity D hD q π v r hπ hv hr hdom hcdf
  have : IsProbabilityMeasure π := hπ
  obtain ⟨f, hfm, hπeq, hfband⟩ := hDensity D π r hr hdom
  have : IsFiniteMeasure (freeMeasure D) := by
    change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
    exact ⟨by
      rw [QuantitativeFollowup.parisiFreeMeasure_univ]
      exact ENNReal.ofReal_lt_top⟩
  let d : Level → ℝ≥0∞ := fun w => ENNReal.ofReal (f w)
  have hdm : Measurable d := ENNReal.measurable_ofReal.comp hfm
  have hdtop : ∀ᵐ w ∂freeMeasure D, d w < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hfzero : ∀ᵐ w ∂freeMeasure D, 0 ≤ f w := hfband.mono fun _ hw => hw.1
  have hfto : ∀ᵐ w ∂freeMeasure D, (d w).toReal = f w :=
    hfzero.mono fun _ hw => ENNReal.toReal_ofReal hw
  have hmemf : MemLp f 2 (freeMeasure D) := by
    apply MemLp.of_bound hfm.aestronglyMeasurable (1 / r)
    filter_upwards [hfband] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
    exact hw.2
  have hwscore := hEnergy D hD f hfm hmemf
  have hrawmean : (∫ z, weightedPlantedScore D f z ∂physicalLaw D) = 0 := hwscore.2.1
  have hrawvar : variance (weightedPlantedScore D f) (physicalLaw D) ≤
      (16 / clockMass D.N D.β D.ρ) *
        ∫ w, (f w)^2 / cdf D w ∂freeMeasure D := hwscore.2.2.2
  have hinner (z : Sample D) :
      (∫ w, 2 * spinScore D w z - expectedSelfOverlap D w ∂π) =
        weightedPlantedScore D f z := by
    rw [hπeq, integral_withDensity_eq_integral_toReal_smul hdm hdtop]
    calc
      (∫ w, (d w).toReal • (2 * spinScore D w z - expectedSelfOverlap D w) ∂freeMeasure D) =
          ∫ w, f w * (2 * spinScore D w z - expectedSelfOverlap D w) ∂freeMeasure D := by
            apply integral_congr_ae
            filter_upwards [hfto] with w hw
            rw [hw, smul_eq_mul]
      _ = weightedPlantedScore D f z := rfl
  have hprojEq : projectedWindowScore D q π =
      physicalProjection D q (weightedPlantedScore D f) := by
    have hfun : (fun z => ∫ w, 2 * spinScore D w z - expectedSelfOverlap D w ∂π) =
        weightedPlantedScore D f := funext hinner
    unfold projectedWindowScore
    rw [hfun]
  have hvarianceSq : (∫ z, (weightedPlantedScore D f z)^2 ∂physicalLaw D) =
      variance (weightedPlantedScore D f) (physicalLaw D) := by
    symm
    exact variance_of_integral_eq_zero hwscore.1.aemeasurable hrawmean
  have hlowfree : ∀ᵐ w ∂freeMeasure D, d w ≠ 0 → v ≤ cdf D w := by
    rw [hπeq] at hcdf
    exact (ae_withDensity_iff hdm).1 hcdf
  have hpoint : ∀ᵐ w ∂freeMeasure D,
      (f w)^2 / cdf D w ≤ (1 / (v * r)) * f w := by
    filter_upwards [hfband, hlowfree] with w hw hlow
    by_cases hf : f w = 0
    · simp [hf]
    · have hfpos : 0 < f w := lt_of_le_of_ne hw.1 (Ne.symm hf)
      have hdnz : d w ≠ 0 := (ENNReal.ofReal_pos.mpr hfpos).ne'
      have hcv : v ≤ cdf D w := hlow hdnz
      have hcvpos : 0 < cdf D w := lt_of_lt_of_le hv hcv
      have hsqle : (f w)^2 ≤ (1 / r) * f w := by
        nlinarith [mul_le_mul_of_nonneg_left hw.2 hw.1]
      calc
        (f w)^2 / cdf D w ≤ (f w)^2 / v := by
          exact div_le_div_of_nonneg_left (sq_nonneg _) hv hcv
        _ ≤ ((1 / r) * f w) / v := (div_le_div_iff_of_pos_right hv).2 hsqle
        _ = (1 / (v * r)) * f w := by field_simp
  have henergyInt : Integrable (fun w : Level => (1 / (v * r)) * f w) (freeMeasure D) := by
    have hf1 : Integrable f (freeMeasure D) :=
      memLp_one_iff_integrable.mp
        (hmemf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    exact hf1.const_mul _
  have henergyNonneg : 0 ≤ᵐ[freeMeasure D] (fun w : Level => (f w)^2 / cdf D w) := by
    filter_upwards [hfband, hlowfree] with w hw hlow
    by_cases hf : f w = 0
    · simp [hf]
    · have hfpos : 0 < f w := lt_of_le_of_ne hw.1 (Ne.symm hf)
      have hdnz : d w ≠ 0 := (ENNReal.ofReal_pos.mpr hfpos).ne'
      have hcvpos : 0 < cdf D w := lt_of_lt_of_le hv (hlow hdnz)
      positivity
  have henergyBound :
      (∫ w, (f w)^2 / cdf D w ∂freeMeasure D) ≤ 1 / (v * r) := by
    have hmass : (∫ w, f w ∂freeMeasure D) = 1 := by
      have hformula : (∫ w, (1 : ℝ) ∂π) = ∫ w, (d w).toReal ∂freeMeasure D := by
        rw [hπeq]
        simpa only [smul_eq_mul, mul_one] using
          (integral_withDensity_eq_integral_toReal_smul hdm hdtop (fun _ : Level => (1 : ℝ)))
      calc
        _ = ∫ w, (d w).toReal ∂freeMeasure D := by
          apply integral_congr_ae
          filter_upwards [hfto] with w hw
          exact hw.symm
        _ = ∫ w, (1 : ℝ) ∂π := hformula.symm
        _ = 1 := by simp [integral_const]
    calc
      (∫ w, (f w)^2 / cdf D w ∂freeMeasure D) ≤
          ∫ w, (1 / (v * r)) * f w ∂freeMeasure D :=
        integral_mono_of_nonneg henergyNonneg henergyInt hpoint
      _ = (1 / (v * r)) * 1 := by rw [integral_const_mul, hmass]
      _ = 1 / (v * r) := by ring
  have hclock : 0 < clockMass D.N D.β D.ρ := by
    rcases hD with ⟨hN, hβ, hρ, _⟩
    have hN' : (0 : ℝ) < D.N := by exact_mod_cast (show 0 < D.N by omega)
    unfold clockMass fieldSpeed
    exact mul_pos hN' (mul_pos (pow_pos (by linarith) 2) hρ)
  have hcoef : 0 ≤ 16 / clockMass D.N D.β D.ρ := div_nonneg (by norm_num) hclock.le

  have hcore := K6_core (augmentedPast (physicalLaw D) (observedPast D) q) (physicalLaw D)
    (weightedPlantedScore D f) hwscore.1
  have hPD : physicalProjection D q (weightedPlantedScore D f) =
      (K6Meas (physicalLaw D))[weightedPlantedScore D f |
        augmentedPast (physicalLaw D) (observedPast D) q] := rfl
  rw [hprojEq, hPD]
  refine ⟨hcore.1, ?_⟩
  have hvarBound : variance (weightedPlantedScore D f) (physicalLaw D) ≤
      16 / (clockMass D.N D.β D.ρ * v * r) := by
    have hEq : 16 / clockMass D.N D.β D.ρ * (1 / (v * r)) =
        16 / (clockMass D.N D.β D.ρ * v * r) := by
      rw [div_mul_div_comm, mul_one, mul_assoc]
    exact hrawvar.trans ((mul_le_mul_of_nonneg_left henergyBound hcoef).trans (le_of_eq hEq))
  exact hcore.2.trans (hvarianceSq.le.trans hvarBound)

end SKUpper.W.K_II_6_energy_d65aaef2c21e
