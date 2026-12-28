module
public import SX.Long.Statements.Pin

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
open SKUpper

private lemma ae_le_of_le_restrict {α : Type*} [MeasurableSpace α] (ν μ : Measure α)
    (S : Set α) (g : α → ℝ) (hg : Measurable g) (v : ℝ) (hμ : μ ≤ ν.restrict S)
    (hS : ∀ x ∈ S, v ≤ g x) : ∀ᵐ x ∂μ, v ≤ g x := by
  have hT : MeasurableSet {x | g x < v} := measurableSet_lt hg measurable_const
  have hinter : {x | g x < v} ∩ S = ∅ := by
    ext x
    constructor
    · rintro ⟨hx, hxS⟩
      exact absurd (hS x hxS) (not_le.mpr hx)
    · intro h
      simp at h
  have h0 : μ {x | g x < v} = 0 := by
    refine le_antisymm ?_ zero_le
    calc μ {x | g x < v} ≤ ν.restrict S {x | g x < v} := hμ _
      _ = ν ({x | g x < v} ∩ S) := Measure.restrict_apply hT
      _ = 0 := by rw [hinter, measure_empty]
  rw [ae_iff]
  simpa only [not_le] using h0

private lemma pointwise_sq_le (a b c v : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hv : 0 < v) (hA : a ≠ 0 → v ≤ c) (hB : b ≠ 0 → v ≤ c) :
    (a + b) ^ 2 / c ≤ 2 / v * (a + b) := by
  by_cases h0 : a + b = 0
  · rw [h0]
    simp
  have hvc : v ≤ c := by
    by_cases ha : a = 0
    · exact hB (fun hb => h0 (by simp [ha, hb]))
    · exact hA ha
  have hc : 0 < c := lt_of_lt_of_le hv hvc
  have hpos : 0 ≤ a + b := by linarith
  have hv0 : v ≠ 0 := hv.ne'
  rw [div_le_iff₀ hc]
  have e1 : 2 / v * (a + b) * v = 2 * (a + b) := by
    field_simp
  have e2 : 2 / v * (a + b) * v ≤ 2 / v * (a + b) * c :=
    mul_le_mul_of_nonneg_left hvc (mul_nonneg (div_nonneg (by norm_num) hv.le) hpos)
  nlinarith [mul_nonneg hpos (by linarith : (0:ℝ) ≤ 2 - (a + b))]

private lemma density_core {α : Type*} [MeasurableSpace α] (ν μ₁ μ₂ : Measure α)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (c : α → ℝ) (hc : Measurable c) (hc0 : ∀ x, 0 ≤ c x) (v : ℝ) (hv : 0 < v) (S : Set α)
    (hS : ∀ x ∈ S, v ≤ c x) (h₁ : μ₁ ≤ ν.restrict S) (h₂ : μ₂ ≤ ν.restrict S) :
    MemLp (fun x => (μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) 2 ν ∧
      Integrable (fun x => ((μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) ^ 2 / c x) ν ∧
      ∫ x, ((μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) ^ 2 / c x ∂ν ≤
        2 / v * (μ₁.real univ + μ₂.real univ) := by
  have hν₁ : μ₁ ≤ ν := h₁.trans Measure.restrict_le_self
  have hν₂ : μ₂ ≤ ν := h₂.trans Measure.restrict_le_self
  have hac₁ : μ₁ ≪ ν := Measure.absolutelyContinuous_of_le hν₁
  have hac₂ : μ₂ ≪ ν := Measure.absolutelyContinuous_of_le hν₂
  have hm₁ : Measurable (fun x => (μ₁.rnDeriv ν x).toReal) :=
    (Measure.measurable_rnDeriv μ₁ ν).ennreal_toReal
  have hm₂ : Measurable (fun x => (μ₂.rnDeriv ν x).toReal) :=
    (Measure.measurable_rnDeriv μ₂ ν).ennreal_toReal
  have hmeas : Measurable (fun x => (μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) :=
    hm₁.add hm₂
  have hi₁ : Integrable (fun x => (μ₁.rnDeriv ν x).toReal) ν :=
    integrableOn_univ.1 (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ₁ univ))
  have hi₂ : Integrable (fun x => (μ₂.rnDeriv ν x).toReal) ν :=
    integrableOn_univ.1 (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ₂ univ))
  have hi : Integrable (fun x => (μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) ν :=
    hi₁.add hi₂
  have hA : ∀ᵐ x ∂ν, μ₁.rnDeriv ν x ≠ 0 → v ≤ c x :=
    Measure.ae_rnDeriv_ne_zero_imp_of_ae ν (ae_le_of_le_restrict ν μ₁ S c hc v h₁ hS)
  have hB : ∀ᵐ x ∂ν, μ₂.rnDeriv ν x ≠ 0 → v ≤ c x :=
    Measure.ae_rnDeriv_ne_zero_imp_of_ae ν (ae_le_of_le_restrict ν μ₂ S c hc v h₂ hS)
  have hle₁ : ∀ᵐ x ∂ν, μ₁.rnDeriv ν x ≤ 1 := Measure.rnDeriv_le_one_of_le hν₁
  have hle₂ : ∀ᵐ x ∂ν, μ₂.rnDeriv ν x ≤ 1 := Measure.rnDeriv_le_one_of_le hν₂
  have htoR : ∀ y : ENNReal, y ≤ 1 → y.toReal ≤ 1 := fun y hy => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hy
  have hbd : ∀ᵐ x ∂ν, ((μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) ^ 2 / c x ≤
      2 / v * ((μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) := by
    filter_upwards [hA, hB, hle₁, hle₂] with x h1 h2 h3 h4
    exact pointwise_sq_le _ _ _ _ ENNReal.toReal_nonneg (htoR _ h3) ENNReal.toReal_nonneg
      (htoR _ h4) hv (fun h => h1 (fun h0 => h (by rw [h0]; simp)))
      (fun h => h2 (fun h0 => h (by rw [h0]; simp)))
  have hnorm : ∀ᵐ x ∂ν, ‖((μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) ^ 2 / c x‖ ≤
      2 / v * ((μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) := by
    filter_upwards [hbd] with x hx
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hc0 x))]
    exact hx
  have hint : Integrable
      (fun x => ((μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) ^ 2 / c x) ν :=
    Integrable.mono' (hi.const_mul (2 / v))
      ((hmeas.pow_const 2).div hc).aestronglyMeasurable hnorm
  have hmem : MemLp (fun x => (μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) 2 ν := by
    refine MemLp.of_bound hmeas.aestronglyMeasurable 2 ?_
    filter_upwards [hle₁, hle₂] with x h3 h4
    rw [Real.norm_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    linarith [htoR _ h3, htoR _ h4]
  have hsum : ∫ x, ((μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) ∂ν =
      μ₁.real univ + μ₂.real univ := by
    rw [integral_add hi₁ hi₂, Measure.integral_toReal_rnDeriv hac₁,
      Measure.integral_toReal_rnDeriv hac₂]
  refine ⟨hmem, hint, ?_⟩
  calc ∫ x, ((μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) ^ 2 / c x ∂ν
      ≤ ∫ x, 2 / v * ((μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) ∂ν :=
        integral_mono_ae hint (hi.const_mul (2 / v)) hbd
    _ = 2 / v * ∫ x, ((μ₁.rnDeriv ν x).toReal + (μ₂.rnDeriv ν x).toReal) ∂ν :=
        integral_const_mul _ _
    _ = 2 / v * (μ₁.real univ + μ₂.real univ) := by rw [hsum]

public theorem Density : SKSharp.Long.DensityStatement := by
  unfold SKSharp.Long.DensityStatement
  intro D i χ hχ
  have : IsFiniteMeasure χ := hχ.finite
  have : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have hcdf : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe
  have hv : 0 < bandValue D.s i := by
    unfold bandValue
    exact mul_pos (pow_pos (by norm_num) i) D.floorRange.1
  have hS : ∀ q ∈ cdfBand D i, bandValue D.s i ≤ cdf D q := fun q hq => hq.2.1
  obtain ⟨h1, h2, h3⟩ := density_core (freeMeasure D) (χ.map Prod.fst) (χ.map Prod.snd)
    (fun q => cdf D q) hcdf (fun q => Paper.parisiCDF_nonneg _ _) (bandValue D.s i) hv
    (cdfBand D i) hS hχ.fst hχ.snd
  have hm₁ : (χ.map Prod.fst).real univ = χ.real univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ]
  have hm₂ : (χ.map Prod.snd).real univ = χ.real univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_snd MeasurableSet.univ,
      Set.preimage_univ]
  unfold SKSharp.Long.DensityData SKSharp.Long.density
  dsimp only
  refine ⟨h1, h2, le_trans h3 (le_of_eq ?_)⟩
  rw [hm₁, hm₂]
  ring

end SKSharp.Long.Proofs
