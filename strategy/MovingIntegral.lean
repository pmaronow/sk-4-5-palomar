module
public import MovingPrimitive

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : StieltjesFunction Level} {ν : Measure Level} [IsFiniteMeasure ν]
  {Y : Level → Ω → ℝ} {Q : Level → ℝ} {u : Level}

def cut (ν : Measure Level) (Y : Level → Ω → ℝ) (s : Set Level) (ω : Ω) :=
  ∫ x in s, Y x ω ∂ν

namespace Control

omit [IsProbabilityMeasure P] in
lemma meas (d : Control P ν Y Q) (s : Set Level) : Measurable (cut ν Y s) :=
  (d.measurable.stronglyMeasurable.integral_prod_left' (μ := ν.restrict s)).measurable

omit [IsProbabilityMeasure P] in
lemma cut_bound (d : Control P ν Y Q) (s : Set Level) (ω : Ω) : |cut ν Y s ω| ≤ 4 := by
  have hi := (d.path_int ω).abs.integrableOn (s := s)
  have hh := integral_mono hi (integrable_const (4:ℝ)) (fun z => d.bounded z ω)
  rw [setIntegral_const,smul_eq_mul] at hh
  exact (abs_integral_le_integral_abs.trans hh).trans
    (mul_le_of_le_one_left (by norm_num) ((measureReal_mono (subset_univ s)).trans d.mass))

omit [IsProbabilityMeasure P] [IsFiniteMeasure ν] in
lemma cut_energy (d : Control P ν Y Q) (s : Set Level) :
    (∫ ω, cut ν Y s ω^2 ∂P) ≤ ∫ z, Q z ∂ν :=
  (d.test s).trans (setIntegral_le_integral d.integrable (.of_forall d.nonneg))

omit [IsProbabilityMeasure P] in
lemma cut_mark (d : Control P ν Y Q) (s : Set Level) :
    Delay.Mark P (fun ω => cut ν Y s ω^2) 16 := by
  refine ⟨by norm_num,((d.meas s).pow_const 2).aestronglyMeasurable,.of_forall fun ω =>
    ⟨sq_nonneg _,?_⟩⟩
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (d.cut_bound s ω) 2).trans (by norm_num)

omit [IsProbabilityMeasure P] in
theorem left_joint (d : Control P ν Y Q) :
    Measurable (fun z : Level × Ω => cut ν Y (Iio z.1) z.2) := by
  let F := fun x : (Level × Ω) × Level => Y x.2 x.1.2
  let s : Set ((Level × Ω) × Level) := {x | x.2 < x.1.1}
  have hF : Measurable F := d.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hs : MeasurableSet s := measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)
  have h := ((hF.indicator hs).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have he (z : Level × Ω) : (fun x => s.indicator F (z,x)) = (Iio z.1).indicator (fun x => Y x z.2) := by
    ext x
    by_cases hx : x < z.1 <;> simp [s,F,hx]
  simp_rw [he,integral_indicator measurableSet_Iio] at h
  exact h

end Control

end
end SKSharp.Moving
