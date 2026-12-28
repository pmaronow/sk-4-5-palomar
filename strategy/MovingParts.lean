module
public import MovingVariation

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

open scoped Topology NNReal
variable {L : StieltjesFunction Level} {ν : Measure Level} [IsFiniteMeasure ν]
  {B : ℝ} {a f : Level → ℝ}

def leftValue (ν : Measure Level) (f : Level → ℝ) (q : Level) :=
  ∫ x in Iio q, f x ∂ν

lemma parts_joint (hf : Integrable f ν) (μ : Measure Level) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry fun q x => (Iio q).indicator f x) (μ.prod ν) := by
  have h := (hf.comp_snd μ).indicator
    (measurableSet_lt (measurable_snd (α := Level) (β := Level)) measurable_fst)
  exact h

lemma leftValue_int (hf : Integrable f ν) (μ : Measure Level) [IsFiniteMeasure μ] :
    Integrable (leftValue ν f) μ := by
  have h := (parts_joint hf μ).integral_prod_left
  simp only [Function.uncurry_apply_pair,integral_indicator measurableSet_Iio] at h
  exact h

lemma parts_at (L : StieltjesFunction Level) (b x : Level) (f : Level → ℝ) :
    (∫ q in Iic b, (Iio q).indicator f x ∂L.measure) =
      (Iic b).indicator (fun x => (L b-L x)*f x) x := by
  have he : (fun q => (Iio q).indicator f x) = (Ioi x).indicator (fun _ => f x) := by
    funext q
    by_cases h : x < q
    · simp [h]
    simp [h]
  have hs : Iic b ∩ Ioi x = Ioc x b := by
    ext y
    exact and_comm
  rw [he,setIntegral_indicator measurableSet_Ioi,hs,setIntegral_const,smul_eq_mul,
    Measure.real,StieltjesFunction.measure_Ioc]
  by_cases h : x ≤ b
  · rw [indicator_of_mem (show x ∈ Iic b from h),ENNReal.toReal_ofReal (sub_nonneg.mpr (L.mono h))]
  rw [indicator_of_notMem (show x ∉ Iic b from h),ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr
    (L.mono (le_of_not_ge h))),ENNReal.toReal_zero,zero_mul]

theorem parts (L : StieltjesFunction Level) (b : Level) (hf : Integrable f ν) :
    (∫ q in Iic b, leftValue ν f q ∂L.measure) =
      ∫ x in Iic b, (L b-L x)*f x ∂ν := by
  have he := integral_integral_swap (parts_joint hf (L.measure.restrict (Iic b)))
  simp only [integral_indicator measurableSet_Iio,parts_at,integral_indicator measurableSet_Iic] at he
  exact he

end
end SKSharp.Moving
