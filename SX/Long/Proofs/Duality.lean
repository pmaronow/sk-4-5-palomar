module
public import SX.Long.Statements.Projection

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Set SKUpper

noncomputable section

private theorem law_prob (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)
  exact ⟨(Measure.completion_apply (physicalLaw D) Set.univ).trans measure_univ⟩

private theorem prod_integrable_of_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : α × β → ℝ} (hg : Measurable g) {c : ℝ}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, |g (x, y)| ≤ c) : Integrable g (μ.prod ν) := by
  have hset : MeasurableSet {p : α × β | |g p| ≤ c} :=
    measurableSet_le (continuous_abs.measurable.comp hg) measurable_const
  refine (integrable_const c).mono' hg.aestronglyMeasurable ?_
  filter_upwards [(Measure.ae_prod_iff_ae_ae hset).2 h] with p hp
  rw [Real.norm_eq_abs]
  exact hp

private theorem fiber_eq {Ω : Type*} {m : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {f Z V P : Ω → ℝ} {c B : ℝ}
    (hf : Measurable f) (hfb : ∀ᵐ ω ∂μ, |f ω| ≤ c)
    (hZ : Measurable Z) (hZb : ∀ᵐ ω ∂μ, |Z ω| ≤ B)
    (hV : V =ᵐ[μ] μ[Z|m]) (hP : P =ᵐ[μ] μ[f|m]) :
    ∫ ω, f ω * V ω ∂μ = ∫ ω, P ω * Z ω ∂μ := by
  have hfi : Integrable f μ :=
    (integrable_const c).mono' hf.aestronglyMeasurable
      (by filter_upwards [hfb] with ω hω; rw [Real.norm_eq_abs]; exact hω)
  have hZi : Integrable Z μ :=
    (integrable_const B).mono' hZ.aestronglyMeasurable
      (by filter_upwards [hZb] with ω hω; rw [Real.norm_eq_abs]; exact hω)
  have hGi : Integrable (μ[Z|m]) μ := integrable_condExp
  have hQi : Integrable (μ[f|m]) μ := integrable_condExp
  have hGsm : StronglyMeasurable[m] (μ[Z|m]) := stronglyMeasurable_condExp
  have hQsm : StronglyMeasurable[m] (μ[f|m]) := stronglyMeasurable_condExp
  have hfG : Integrable (fun ω => f ω * μ[Z|m] ω) μ :=
    Integrable.bdd_mul (c := c) hGi hf.aestronglyMeasurable
      (by filter_upwards [hfb] with ω hω; rw [Real.norm_eq_abs]; exact hω)
  have hGf : Integrable (fun ω => μ[Z|m] ω * f ω) μ :=
    hfG.congr (.of_forall fun ω => mul_comm _ _)
  have hQZ : Integrable (fun ω => μ[f|m] ω * Z ω) μ :=
    (Integrable.bdd_mul (c := B) hQi hZ.aestronglyMeasurable
      (by filter_upwards [hZb] with ω hω; rw [Real.norm_eq_abs]; exact hω)).congr
      (.of_forall fun ω => mul_comm _ _)
  have s1 : ∫ ω, f ω * V ω ∂μ = ∫ ω, f ω * μ[Z|m] ω ∂μ :=
    integral_congr_ae (by filter_upwards [hV] with ω hω; rw [hω])
  have s2 : ∫ ω, f ω * μ[Z|m] ω ∂μ = ∫ ω, μ[Z|m] ω * f ω ∂μ :=
    integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  have s3 : ∫ ω, μ[(fun ω => μ[Z|m] ω * f ω)|m] ω ∂μ =
      ∫ ω, μ[Z|m] ω * f ω ∂μ := integral_condExp (f := fun ω => μ[Z|m] ω * f ω) hm
  have s4 : ∫ ω, μ[(fun ω => μ[Z|m] ω * f ω)|m] ω ∂μ =
      ∫ ω, μ[Z|m] ω * μ[f|m] ω ∂μ :=
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hGsm hGf hfi)
  have s5 : ∫ ω, μ[f|m] ω * Z ω ∂μ =
      ∫ ω, μ[(fun ω => μ[f|m] ω * Z ω)|m] ω ∂μ :=
    (integral_condExp (f := fun ω => μ[f|m] ω * Z ω) hm).symm
  have s6 : ∫ ω, μ[(fun ω => μ[f|m] ω * Z ω)|m] ω ∂μ =
      ∫ ω, μ[f|m] ω * μ[Z|m] ω ∂μ :=
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hQsm hQZ hZi)
  have s7 : ∫ ω, μ[Z|m] ω * μ[f|m] ω ∂μ =
      ∫ ω, μ[f|m] ω * μ[Z|m] ω ∂μ :=
    integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  have s8 : ∫ ω, P ω * Z ω ∂μ = ∫ ω, μ[f|m] ω * Z ω ∂μ :=
    integral_congr_ae (by filter_upwards [hP] with ω hω; rw [hω])
  calc ∫ ω, f ω * V ω ∂μ = ∫ ω, f ω * μ[Z|m] ω ∂μ := s1
    _ = ∫ ω, μ[Z|m] ω * f ω ∂μ := s2
    _ = ∫ ω, μ[Z|m] ω * μ[f|m] ω ∂μ := s3.symm.trans s4
    _ = ∫ ω, μ[f|m] ω * μ[Z|m] ω ∂μ := s7
    _ = ∫ ω, μ[f|m] ω * Z ω ∂μ := (s5.trans s6).symm
    _ = ∫ ω, P ω * Z ω ∂μ := s8.symm

public theorem Duality : SKSharp.Long.DualityStatement := by
  unfold SKSharp.Long.DualityStatement SKSharp.Long.Local
  intro D i t hB χ hχ L f hT hbd w P hS V hV
  unfold SectionData at hS
  unfold Terminal at hV
  unfold Bounded at hbd
  obtain ⟨hPb, hPm, hPa⟩ := hS
  obtain ⟨hPb1, -, hPb3⟩ := hPb
  obtain ⟨hZm, hZb, -, -, hVm, hVb, hVc⟩ := hV
  obtain ⟨hFm, -, hFb⟩ := hbd
  have hMT := hB.moment
  unfold MomentTrial at hMT
  obtain ⟨hN, -, hρ, -⟩ := hMT
  have := law_prob D
  have := hχ.finite
  have hm_le : ∀ a, Path.past D a ≤ (inferInstance : MeasurableSpace (Path.Point D)) :=
    fun a => Path.pastLe (D := D) hN hρ a
  have hFs : ∀ z, Measurable (longCenteredTest D f z) := fun z => hFm.of_uncurry_left
  have hVp : Measurable (fun p : LongList × Path.Point D => V (atList w p.1) p.2) :=
    hVm.comp ((hPm.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable (fun p : LongList × Path.Point D =>
      longCenteredTest D f p.1 p.2 * V (atList w p.1) p.2) := hFm.mul hVp
  have hGint : Integrable (fun p : LongList × Path.Point D =>
      longCenteredTest D f p.1 p.2 * V (atList w p.1) p.2) (χ.prod (Path.law D)) := by
    refine prod_integrable_of_bound (c := 4*L*(4*L*χ.real univ)) χ (Path.law D) hG ?_
    filter_upwards [hFb] with z hz
    filter_upwards [hz] with ω hω
    rw [abs_mul]
    exact mul_le_mul hω (hVb _ _) (abs_nonneg _) (by linarith [hT.pos])
  have hdualint : Integrable (fun ω =>
      ∫ z, longCenteredTest D f z ω * V (atList w z) ω ∂χ) (Path.law D) :=
    hGint.integral_prod_right
  have hHint : Integrable (fun p : LongList × Path.Point D =>
      P p.1 p.2 * average χ P p.2) (χ.prod (Path.law D)) := by
    refine prod_integrable_of_bound (c := 4*L*(4*L*χ.real univ)) χ (Path.law D)
      (hPb1.mul (hZm.comp measurable_snd)) ?_
    filter_upwards [hPb3] with z hz
    filter_upwards [hz, hZb] with ω h1 h2
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith [hT.pos])
  have hzgood : ∀ᵐ z ∂χ, ∫ ω,
      longCenteredTest D f z ω * V (atList w z) ω ∂Path.law D =
      ∫ ω, P z ω * average χ P ω ∂Path.law D := by
    filter_upwards [hPa, hFb] with z hPz hFz
    exact fiber_eq (hm_le (atList w z)) (hFs z) hFz hZm hZb
      (hVc (atList w z)) hPz
  have hpt : ∀ ω, average χ P ω ^ 2 = ∫ z, P z ω * average χ P ω ∂χ := by
    intro ω
    rw [integral_mul_const]
    unfold average
    ring
  refine ⟨hdualint, ?_⟩
  calc ∫ ω, average χ P ω ^ 2 ∂Path.law D
      = ∫ ω, ∫ z, P z ω * average χ P ω ∂χ ∂Path.law D :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ z, ∫ ω, P z ω * average χ P ω ∂Path.law D ∂χ :=
        (integral_integral_swap (f := fun z ω => P z ω * average χ P ω) hHint).symm
    _ = ∫ z, ∫ ω, longCenteredTest D f z ω * V (atList w z) ω ∂Path.law D ∂χ :=
        integral_congr_ae (by filter_upwards [hzgood] with z hz; exact hz.symm)
    _ = ∫ ω, ∫ z, longCenteredTest D f z ω * V (atList w z) ω ∂χ ∂Path.law D :=
        integral_integral_swap
          (f := fun z ω => longCenteredTest D f z ω * V (atList w z) ω) hGint

end

end SKSharp.Long.Proofs
