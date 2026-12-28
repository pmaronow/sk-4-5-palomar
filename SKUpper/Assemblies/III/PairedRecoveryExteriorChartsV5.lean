module
public import SKUpper.Assemblies.III.PairedExteriorChartsV5
public import SKUpper.Assemblies.III.PairedResponseV5

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper

theorem PairedAppendExteriorChartV5.bounded {D : Trial} {value : Level × Level → ℝ}
    (chart : PairedAppendExteriorChartV5 D value)
    (bound : ∀ c, ∃ B : ℝ, ∀ r, |chart.density c r| ≤ B) :
    ∃ B : ℝ, ∀ x, |value x| ≤ B := by
  choose B hB using bound
  let μ (c : Fin chart.cellCount) := (pairedAppendRankMeasureV5 D (chart.firstSlots c)).prod
    (pairedAppendRankMeasureV5 D (chart.secondSlots c))
  refine ⟨∑ c, B c * (μ c).real univ, fun x => ?_⟩
  have hint (c : Fin chart.cellCount) : Integrable
      (fun r : (ℝ × ℝ) × (ℝ × ℝ) => chart.density c ((x,r.1),r.2)) (μ c) := by
    have h : Measurable (fun r : (ℝ × ℝ) × (ℝ × ℝ) => chart.density c ((x,r.1),r.2)) :=
      (chart.measurableDensity c).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact (integrable_const (B c)).mono' h.aestronglyMeasurable
      (ae_of_all _ fun r => by simpa only [Real.norm_eq_abs] using hB c ((x,r.1),r.2))
  rw [chart.integrate_product x hint]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro c _
  have h := norm_integral_le_of_norm_le_const (μ := μ c)
    (f := fun r => chart.density c ((x,r.1),r.2))
    (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hB c ((x,r.1),r.2))
  simpa only [Real.norm_eq_abs, integral_const, smul_eq_mul, mul_comm] using h

structure PairedRecoveryExteriorChartsOnV5 (D : Trial) (selection : ProtectedReuseSelectionV2 D) : Prop where
  quadratic : ∀ tied : Bool, Nonempty
    (PairedAppendExteriorChartV5 D (pairedQuadraticPhaseV5 selection tied))
  reserved : ∀ c : Fin 13, c = 3 ∨ c = 6 →
    ∃ chart : PairedAppendExteriorChartV5 D (pairedSignedClassV2 selection c),
      ∀ cell, ∃ B : ℝ, ∀ r, |chart.density cell r| ≤ B

def PairedRecoveryExteriorChartsV5Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∃ (source : SourceChoices D) (realized : RealizedSourceChoices D source),
      let selection := protectedReuseSelectionOfRealizedV5 D source realized
      PairedExteriorChartsOnV5 D selection ∧ PairedRecoveryExteriorChartsOnV5 D selection

def PairedSitePhysicalMeasurableOnV5 (D : Trial) (π : Measure (Level × Level)) : Prop :=
  ∀ tied : Bool, AEStronglyMeasurable (fun z => responseWeight D z *
    orderedEvaluation tied
      (fun p q => multiplierGap D p * clippedCovariance D p q - columnResponse D p q) z) π

theorem pairedSitePhase_aestronglyMeasurable_of_chartsV5 {D : Trial}
    {selection : ProtectedReuseSelectionV2 D} {π : Measure (Level × Level)}
    (charts : PairedRecoveryExteriorChartsOnV5 D selection)
    (gap : Measurable (multiplierGap D))
    (physical : PairedSitePhysicalMeasurableOnV5 D π)
    (higher : ∀ b : Bool, AEStronglyMeasurable
      (fun z => responseWeight D z * orderedEvaluation b (orderedHigher D) z) π) :
    ∀ tied : Bool, AEStronglyMeasurable
      (fun z => responseWeight D z * pairedSitePhaseV5 selection tied z) π := by
  intro tied
  obtain ⟨quad⟩ := charts.quadratic tied
  have hw : Measurable (responseWeight D) :=
    measurable_const.div (gap.comp measurable_snd)
  change AEStronglyMeasurable (fun z => responseWeight D z *
    (orderedEvaluation tied (fun p q => multiplierGap D p * clippedCovariance D p q -
      columnResponse D p q) z - pairedQuadraticPhaseV5 selection tied z -
        orderedEvaluation tied (orderedHigher D) z)) π
  simp only [mul_sub]
  exact ((physical tied).sub (hw.mul quad.measurable).aestronglyMeasurable).sub (higher tied)

theorem pairedReservedClasses_integrable_of_chartsV5 {D : Trial}
    {selection : ProtectedReuseSelectionV2 D} {π : Measure (Level × Level)}
    [IsFiniteMeasure π] (charts : PairedRecoveryExteriorChartsOnV5 D selection)
    (gap : Measurable (multiplierGap D)) (weight : ∀ᵐ x ∂π, |responseWeight D x| ≤ 2)
    (c : Fin 13) (hc : c = 3 ∨ c = 6) :
    Integrable (fun z => responseWeight D z * pairedSignedClassV2 selection c z) π := by
  obtain ⟨chart, bound⟩ := charts.reserved c hc
  obtain ⟨B, hB⟩ := chart.bounded bound
  have hw : Measurable (responseWeight D) :=
    measurable_const.div (gap.comp measurable_snd)
  refine (integrable_const (2 * B)).mono' (hw.mul chart.measurable).aestronglyMeasurable ?_
  filter_upwards [weight] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hx (hB x) (abs_nonneg _) (by norm_num)

theorem pairedReservedClasses_integrable_of_actualBandV5 {D : Trial} {K : Constants D.β}
    {tag : TrialClass} {i : ℕ} {E : ExtractionInput} {Kext Δ Cw Cg : ℝ}
    {selection : ProtectedReuseSelectionV2 D}
    (charts : PairedRecoveryExteriorChartsOnV5 D selection) (gap : Measurable (multiplierGap D))
    (domain : NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg)
    (c : Fin 13) (hc : c = 3 ∨ c = 6) :
    Integrable (fun z => responseWeight D z * pairedSignedClassV2 selection c z)
      (orderedTest (extractIndexedV2 D E Kext)) := by
  let π := orderedTest (extractIndexedV2 D E Kext)
  obtain ⟨_, _, _, _, _, _, ⟨_, _, _, input⟩, _, earlier, _, pairs, _, _⟩ := domain.1
  have hfree : IsFiniteMeasure (freeMeasure D) := by
    change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
    infer_instance
  have hπ : IsFiniteMeasure π := by
    constructor
    calc
      π univ = (π.map Prod.snd) univ := by
        rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
      _ ≤ (freeMeasure D) univ := (earlier.trans (input.1.trans Measure.restrict_le_self)) univ
      _ < ⊤ := measure_lt_top _ _
  exact pairedReservedClasses_integrable_of_chartsV5 charts gap
    (pairs.mono fun _ hx => hx.2.2.2.2.2.2.1) c hc

end SKUpper
