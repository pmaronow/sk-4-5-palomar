module
public import DelayProjection

@[expose] public section

open MeasureTheory Set
namespace SKSharp.Delay
noncomputable section

def step (A : ℝ → ℝ) (h t : ℝ) := A (t+h) - A (t-h)

variable {h : ℝ} {A : ℝ → ℝ}

lemma step_meas (ha : Monotone A) (h : ℝ) : Measurable (step A h) :=
  (ha.measurable.comp (measurable_id.add_const h)).sub
    (ha.measurable.comp (measurable_id.sub_const h))

lemma step_bdd (ha : Monotone A) (hA : ∀ t, A t ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ h) (t : ℝ) : step A h t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (ha (by linarith)), sub_le_self _ (hA _).1 |>.trans (hA _).2⟩

theorem step_length (ha : Monotone A) (hA : ∀ t, A t ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ h) :
    (∫ t in Ioc (0:ℝ) 1, step A h t) ≤ 2*h := by
  have hp : Monotone (fun t => A (t+h)) := fun _ _ hi => ha (add_le_add_left hi _)
  have hm : Monotone (fun t => A (t-h)) := fun _ _ hi => ha (sub_le_sub_right hi _)
  unfold step
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub hp.intervalIntegrable hm.intervalIntegrable,
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right]
  have hadd (u v w : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (a := u) (b := v) (c := w) (μ := volume) ha.intervalIntegrable ha.intervalIntegrable
  have hu := intervalIntegral.integral_mono_on (show 1-h ≤ 1+h by linarith)
    (μ := volume) ha.intervalIntegrable intervalIntegrable_const (fun x _ => (hA x).2)
  have hl := intervalIntegral.integral_nonneg (show 0-h ≤ (0:ℝ)+h by linarith)
    (μ := volume) (fun x _ => (hA x).1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hu
  linarith only [hadd (0-h) (0+h) (1+h),hadd (0-h) (1-h) (1+h),hu,hl]

variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {t : T → ℝ} {L : ℝ}

structure Marginal (χ : Measure T) (t : T → ℝ) (L : ℝ) : Prop where
  measurable : AEMeasurable t χ
  mass : χ.real univ ≤ 1
  bound : 0 ≤ L
  dominates : χ.map t ≤ ENNReal.ofReal L • volume.restrict (Ioc (0:ℝ) 1)

theorem Marginal.shift (c : Marginal χ t L) (ha : Monotone A)
    (hA : ∀ t, A t ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) :
    Integrable (fun z => step A h (t z)) χ ∧
    (∫ z, step A h (t z) ∂χ) ≤ L * (2*h) := by
  have hm := step_meas ha h
  have hi (Q : Measure ℝ) [IsFiniteMeasure Q] : Integrable (step A h) Q := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (step_bdd ha hA hh x).1]
      exact (step_bdd ha hA hh x).2
  refine ⟨(hi _).comp_aemeasurable c.measurable,?_⟩
  rw [← integral_map c.measurable hm.aestronglyMeasurable]
  refine (integral_mono_measure c.dominates (.of_forall fun x =>
    (step_bdd ha hA hh x).1) ((hi _).smul_measure ENNReal.ofReal_ne_top)).trans ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal c.bound,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (step_length ha hA hh) c.bound

end
end SKSharp.Delay
