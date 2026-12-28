module

public import SKPortable.ConditionalFubini
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

open MeasureTheory
open scoped ENNReal

theorem SKPortable.W.K_II_conditional_rank_fiber_b4beb8219034.main :
    SKPortable.RankFiberL2ContractionStatement := by
  intro Θ Ω mΘ mΩ ρ hρ q w hq hw
  let mQ : MeasurableSpace Θ := MeasurableSpace.comap q mΩ
  have hle : mQ ≤ mΘ := hq.comap_le
  let c : Θ → ℝ := condExp mQ ρ w
  letI : IsFiniteMeasure (ρ.trim hle) := isFiniteMeasure_trim hle
  have hwint : Integrable w ρ :=
    memLp_one_iff_integrable.mp (hw.mono_exponent (by norm_num))
  have hcmeas : Measurable[mQ] c := by
    exact stronglyMeasurable_condExp.measurable
  obtain ⟨g, hgmeas, hfac⟩ := hcmeas.exists_eq_measurable_comp
  have hcMem : MemLp c 2 ρ := hw.condExp (by norm_num)
  have hgcompMem : MemLp (g ∘ q) 2 ρ := by
    apply hcMem.congr_enorm ((hgmeas.comp hq).aestronglyMeasurable)
    filter_upwards with r
    rw [hfac]
  let μq : Measure Ω := @Measure.map Θ Ω mΘ mΩ q ρ
  have hgmem : MemLp g 2 μq :=
    (memLp_map_measure_iff hgmeas.aestronglyMeasurable hq.aemeasurable).2 hgcompMem
  have hgint : Integrable g μq :=
    memLp_one_iff_integrable.mp (hgmem.mono_exponent (by norm_num))
  have hwSq : Integrable (fun r => ‖w r‖ ^ (2 : ℝ)) ρ := by
    have h := (integrable_norm_rpow_iff hw.aestronglyMeasurable (by norm_num)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).2 hw
    simpa using h
  have hj : (fun r => ‖c r‖ ^ (2 : ℝ)) ≤ᵐ[ρ]
      condExp mQ ρ (fun r => ‖w r‖ ^ (2 : ℝ)) :=
    Integrable.norm_condExp_rpow_le (m := mQ) (f := w) (p := 2) (by norm_num) hwSq
  have hceSq : Integrable (fun r => ‖c r‖ ^ (2 : ℝ)) ρ := by
    have h := (integrable_norm_rpow_iff hcMem.aestronglyMeasurable (by norm_num)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).2 hcMem
    simpa using h
  have hineq : (∫ r, ‖c r‖ ^ (2 : ℝ) ∂ρ) ≤ ∫ r, ‖w r‖ ^ (2 : ℝ) ∂ρ := by
    calc
      (∫ r, ‖c r‖ ^ (2 : ℝ) ∂ρ) ≤
          ∫ r, condExp mQ ρ (fun r => ‖w r‖ ^ (2 : ℝ)) r ∂ρ :=
        integral_mono_ae hceSq integrable_condExp hj
      _ = ∫ r, ‖w r‖ ^ (2 : ℝ) ∂ρ := integral_condExp hle
  have henergy : (∫ z, g z ^ 2 ∂μq) ≤ ∫ r, w r ^ 2 ∂ρ := by
    calc
      (∫ z, g z ^ 2 ∂μq) = ∫ r, ‖c r‖ ^ (2 : ℝ) ∂ρ := by
        rw [integral_map hq.aemeasurable (hgmeas.pow_const 2).aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards with r
        have hr := congrFun hfac r
        rw [hr]
        simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∫ r, ‖w r‖ ^ (2 : ℝ) ∂ρ := hineq
      _ = ∫ r, w r ^ 2 ∂ρ := by
        apply integral_congr_ae
        filter_upwards with r
        simp [Real.norm_eq_abs, sq_abs]
  refine ⟨g, hgmeas, hgmem, ?_, henergy⟩
  change (ρ.withDensityᵥ w).map q = μq.withDensityᵥ g
  ext s hs
  have hpre : MeasurableSet[mQ] (q ⁻¹' s) := ⟨s, hs, rfl⟩
  have hpre' : @MeasurableSet Θ mΘ (q ⁻¹' s) := hs.preimage hq
  calc
    ((ρ.withDensityᵥ w).map q) s = ∫ r in q ⁻¹' s, w r ∂ρ := by
      rw [VectorMeasure.map_apply _ hq hs, withDensityᵥ_apply hwint hpre']
    _ = ∫ r in q ⁻¹' s, c r ∂ρ :=
      (setIntegral_condExp hle hwint hpre).symm
    _ = ∫ r in q ⁻¹' s, g (q r) ∂ρ := by
      apply setIntegral_congr_ae hpre'
      filter_upwards with r hr
      exact congrFun hfac r
    _ = ∫ z in s, g z ∂μq :=
      (MeasureTheory.setIntegral_map hs hgmeas.aestronglyMeasurable hq.aemeasurable).symm
    _ = μq.withDensityᵥ g s := (withDensityᵥ_apply hgint hs).symm
