module
public import LowerProfileDensity

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal NNReal

namespace SKSharp.LowerDensity
noncomputable section

def tent (a h x : ℝ) : ℝ := max 0 (min (x-a) (a+h-x))

theorem tent_cont (a h : ℝ) : Continuous (tent a h) := by unfold tent; fun_prop

theorem tent_nonneg (a h x : ℝ) : 0 ≤ tent a h x := le_max_left _ _

theorem tent_le {a h : ℝ} (hh : 0 ≤ h) (x : ℝ) : tent a h x ≤ h/2 := by
  unfold tent
  refine max_le (by positivity) ?_
  by_cases hx : x ≤ a + h/2
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith only [le_of_not_ge hx])

theorem tent_eq_zero {a h x : ℝ} (hx : x ∉ Ioo a (a+h)) : tent a h x = 0 := by
  unfold tent
  apply max_eq_left
  by_cases ha : x ≤ a
  · exact (min_le_left _ _).trans (sub_nonpos.mpr ha)
  · exact (min_le_right _ _).trans (sub_nonpos.mpr (le_of_not_gt (fun ht => hx ⟨lt_of_not_ge ha,ht⟩)))

def tentMass (μ : Measure Level) (a h : ℝ) : ℝ :=
  ∫ q, tent a h (q:ℝ) ∂μ

def tentWeight (μ : Measure Level) (a h : ℝ) (q : Level) : ℝ :=
  tent a h (q:ℝ) / tentMass μ a h

theorem tentWeight_cont (μ : Measure Level) (a h : ℝ) : Continuous (tentWeight μ a h) :=
  ((tent_cont a h).comp continuous_subtype_val).div_const _

theorem tentMass_nonneg (μ : Measure Level) (a h : ℝ) : 0 ≤ tentMass μ a h :=
  integral_nonneg fun _ => tent_nonneg _ _ _

theorem tentMass_lower (μ : Measure Level) [IsFiniteMeasure μ] {k a h : ℝ}
    (hk : 0 < k) (hh : 0 < h)
    (hν : ENNReal.ofReal k • volume.restrict (Ioc a (a+h)) ≤
      (μ.map (Subtype.val : Level → ℝ)).restrict (Ioc a (a+h))) :
    k*h^2/8 ≤ tentMass μ a h := by
  let ν := μ.map (Subtype.val : Level → ℝ)
  let U := Ioc (a+h/4) (a+3*h/4)
  let H := Ioc a (a+h)
  have hU : U ⊆ H := fun _ hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hmass := hν U
  change (ENNReal.ofReal k • volume.restrict H) U ≤ (ν.restrict H) U at hmass
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hU,Real.volume_Ioc,
    show a+3*h/4 - (a+h/4) = h/2 by ring] at hmass
  have hmass' : k*(h/2) ≤ ν.real U := by
    have ht := ENNReal.toReal_mono (measure_ne_top ν U) hmass
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hk.le,
      ENNReal.toReal_ofReal (div_nonneg hh.le (by norm_num : (0:ℝ) ≤ 2)),measureReal_def] using ht
  have hi : Integrable (tent a h) ν :=
    Integrable.of_bound (tent_cont a h).aestronglyMeasurable (h/2)
      (.of_forall fun x => by rw [Real.norm_of_nonneg (tent_nonneg _ _ _)]; exact tent_le hh.le x)
  have hI : ∀ x, U.indicator (fun _ => h/4) x ≤ tent a h x := by
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (le_min (by linarith [hx.1]) (by linarith [hx.2])).trans (le_max_right _ _)
    · rw [indicator_of_notMem hx]
      exact tent_nonneg _ _ _
  have hM := integral_mono ((integrable_const (h/4)).indicator (s := U) measurableSet_Ioc) hi hI
  rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul] at hM
  have he : (∫ x, tent a h x ∂ν) = tentMass μ a h :=
    integral_map measurable_subtype_coe.aemeasurable (tent_cont a h).aestronglyMeasurable
  rw [he] at hM
  nlinarith only [mul_le_mul_of_nonneg_right hmass' (show 0 ≤ h/4 by positivity),hM]

theorem tentWeight_integral (μ : Measure Level) {a h : ℝ} (hm : 0 < tentMass μ a h) :
    ∫ q, tentWeight μ a h q ∂μ = 1 := by
  unfold tentWeight
  rw [integral_div, show (∫ q : Level, tent a h (q:ℝ) ∂μ) = tentMass μ a h from rfl,
    div_self hm.ne']

theorem tentWeight_bounds (μ : Measure Level) {k a h : ℝ} (hk : 0 < k) (hh : 0 < h)
    (hm : k*h^2/8 ≤ tentMass μ a h) (q : Level) : tentWeight μ a h q ∈ Icc 0 (4/(k*h)) := by
  have hP : 0 < k*h^2/8 := by positivity
  have hM : 0 < tentMass μ a h := hP.trans_le hm
  exact ⟨div_nonneg (tent_nonneg a h q) hM.le,
    (div_le_div_of_nonneg_right (tent_le hh.le q) hM.le).trans
      ((div_le_div_of_nonneg_left (div_nonneg hh.le (by norm_num : (0:ℝ) ≤ 2)) hP hm).trans_eq (by field_simp; ring))⟩

end
end SKSharp.LowerDensity
