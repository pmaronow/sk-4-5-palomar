module
public import SKUpper.Definitions.MarkedHistory
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SKUpper

theorem comparison_freeRanks_map (D : Trial) :
    (freeRanks D.s).map (freeQuantile D) = freeMeasure D := by
  unfold freeRanks freeQuantile freeMeasure
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, QuantitativeFollowup.parisiFreeQuantile_map]

theorem RetainedMesh.eventually_round_lt {fixed : Set Level} (M : RetainedMesh fixed)
    {u v : Level} (h : u < v) : ∀ᶠ n in atTop, M.round n u < M.round n v := by
  have hu : (u : ℝ) < (v : ℝ) := h
  filter_upwards [M.uniform (((v : ℝ) - (u : ℝ)) / 3) (by linarith)] with n hn
  change (M.round n u : ℝ) < (M.round n v : ℝ)
  have h₁ := (abs_le.mp (hn u)).2
  have h₂ := (abs_le.mp (hn v)).1
  linarith

private theorem tendsto_real_measure_of_eventually_mem
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {A : ℕ → Set α} {B : Set α} (hA : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (h : ∀ x, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ B) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 (μ.real B)) := by
  simp_rw [← integral_indicator_one (hA _), ← integral_indicator_one hB]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact ((measurable_const (a := (1 : ℝ))).indicator (hA n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ A n <;> simp [Set.indicator, hx]
  · exact Filter.Eventually.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [h x] with n hn
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hn.mpr hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun hn' => hx (hn.mp hn'))]

theorem retainedGridRankFiber : RetainedGridRankFiberStatement := by
  intro D fixed M z
  let Q := freeQuantile D
  let μ := freeRanks D.s
  have hQ : Measurable Q := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  let _ : IsFiniteMeasure μ :=
    ⟨by change (volume.restrict (Ioo (0 : ℝ) (1-D.s))) Set.univ < ⊤; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; finiteness⟩
  have hpush : μ.map Q = freeMeasure D := comparison_freeRanks_map D
  have hmap (A : Set Level) (hA : MeasurableSet A) :
      (freeMeasure D).real A = μ.real (Q ⁻¹' A) := by
    rw [← hpush, measureReal_def, Measure.map_apply hQ hA, measureReal_def]
  have hlevel (x : ℝ) : (Q x ∈ Iic z) ↔ Q x ≤ z := Iff.rfl
  constructor
  · rw [hmap _ (measurableSet_singleton z)]
    apply tendsto_real_measure_of_eventually_mem
    · intro n
      exact (measurableSet_singleton (M.round n z)).preimage ((M.measurable n).comp hQ)
    · exact (measurableSet_singleton z).preimage hQ
    · intro x
      change ∀ᶠ n in atTop, M.round n (Q x) = M.round n z ↔ Q x = z
      rcases lt_trichotomy (Q x) z with h | h | h
      · filter_upwards [M.eventually_round_lt h] with n hn
        simp [hn.ne, h.ne]
      · exact Filter.Eventually.of_forall fun n => by simp [h]
      · filter_upwards [M.eventually_round_lt h] with n hn
        simp [hn.ne', h.ne']
  · have hs : D.s ∈ Icc (0 : ℝ) 1 :=
      ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
    have hmass : (freeMeasure D).real (Iic z) = cdf D z - D.s := by
      rw [measureReal_def]
      change (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s
        {r : Level | (r : ℝ) ≤ (z : ℝ)}).toReal = _
      rw [QuantitativeFollowup.parisiFreeMeasure_cdf _ _ _ hs D.profile.property z.property,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (QuantitativePaper.scalarFloor_cdf_lower D.profile.property z.property.1))]
      rfl
    rw [hmap _ measurableSet_Iic] at hmass
    have hlimit : Tendsto (fun n => μ.real {w | M.round n (Q w) ≤ M.round n z})
        atTop (𝓝 (μ.real (Q ⁻¹' Iic z))) := by
      apply tendsto_real_measure_of_eventually_mem
      · intro n
        exact (measurableSet_Iic (a := M.round n z)).preimage ((M.measurable n).comp hQ)
      · exact measurableSet_Iic.preimage hQ
      · intro x
        by_cases hx : Q x ≤ z
        · exact Filter.Eventually.of_forall fun n => by
            simp [hlevel, hx, M.monotone n hx]
        · filter_upwards [M.eventually_round_lt (lt_of_not_ge hx)] with n hn
          simp [hlevel, hx, hn.not_ge]
    have h := (tendsto_const_nhds (x := D.s)).add hlimit
    rw [hmass, add_sub_cancel] at h
    exact h

end SKUpper
