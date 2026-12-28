module
public import MovingApplication

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Moving
noncomputable section

open SKSharp.Path

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {D : Trial}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : StieltjesFunction Level} {ν : Measure Level} [IsFiniteMeasure ν]
  {Y : Level → Ω → ℝ} {C : ℝ}

omit [IsProbabilityMeasure P] in
lemma envelope_left_meas (hm : Measurable (Function.uncurry Y)) :
    Measurable (fun z : Level × Ω => cut ν Y (Iio z.1) z.2) := by
  let F := fun x : (Level × Ω) × Level => Y x.2 x.1.2
  let s : Set ((Level × Ω) × Level) := {x | x.2 < x.1.1}
  have hF : Measurable F := hm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hs : MeasurableSet s := measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)
  have h := ((hF.indicator hs).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have he (z : Level × Ω) : (fun x => s.indicator F (z,x)) = (Iio z.1).indicator (fun x => Y x z.2) := by
    ext x
    by_cases hx : x < z.1 <;> simp [s,F,hx]
  simp_rw [he,integral_indicator measurableSet_Iio] at h
  exact h

omit [IsProbabilityMeasure P] in
theorem envelope_meas (hm : Measurable (Function.uncurry Y)) (l r : Level) :
    Measurable (fun ω => envelope L ν (fun z => Y z ω) l r) := by
  have hc (s : Set Level) : Measurable (cut ν Y s) :=
    (hm.stronglyMeasurable.integral_prod_left' (μ := ν.restrict s)).measurable
  have hv : Measurable (variationValue ν L Y) :=
    (envelope_left_meas hm).abs.stronglyMeasurable.integral_prod_left'.measurable
  exact ((hc _).abs.add (hc _).abs).add (hv.const_mul 2)

theorem cut_average (hm : Measurable (Function.uncurry Y))
    (hb : ∀ z ω, |Y z ω| ≤ C) (s : Set Level) :
    |∫ z in s, ∫ ω, Y z ω ∂P ∂ν| ≤ ∫ ω, |cut ν Y s ω| ∂P := by
  have hi : Integrable (Function.uncurry Y) ((ν.restrict s).prod P) :=
    Integrable.of_bound hm.aestronglyMeasurable C
      (.of_forall fun z => (Real.norm_eq_abs _).trans_le (hb z.1 z.2))
  rw [integral_integral_swap hi]
  exact abs_integral_le_integral_abs

theorem envelope_average (hm : Measurable (Function.uncurry Y))
    (hb : ∀ z ω, |Y z ω| ≤ C) (l r : Level) :
    envelope L ν (fun z => ∫ ω, Y z ω ∂P) l r ≤
      ∫ ω, envelope L ν (fun z => Y z ω) l r ∂P := by
  have hi (s : Set Level) : Integrable (Function.uncurry Y) ((ν.restrict s).prod P) :=
    Integrable.of_bound hm.aestronglyMeasurable C
      (.of_forall fun z => (Real.norm_eq_abs _).trans_le (hb z.1 z.2))
  have hj : Integrable (fun z : Level × Ω => |cut ν Y (Iio z.1) z.2|) (L.measure.prod P) := by
    apply Integrable.of_bound (envelope_left_meas hm).abs.aestronglyMeasurable (ν.real univ * |C|)
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun x =>
      (Real.norm_eq_abs _).trans_le ((hb x z.2).trans (le_abs_self _)))).trans ?_
    rw [measureReal_restrict_apply_univ,mul_comm |C|]
    exact mul_le_mul_of_nonneg_right (measureReal_mono (μ:=ν) (subset_univ _)) (abs_nonneg _)
  have hcut (s : Set Level) : Integrable (fun ω => |cut ν Y s ω|) P := (hi s).integral_prod_right.abs
  have hvar : Integrable (variationValue ν L Y) P := hj.integral_prod_right
  have hf : Integrable (fun z => ∫ ω, Y z ω ∂P) ν := by
    have hu := (hi univ).integral_prod_left
    rwa [Measure.restrict_univ] at hu
  have hv : variationIntegral L ν (fun z => ∫ ω, Y z ω ∂P) ≤ ∫ ω, variationValue ν L Y ω ∂P := by
    change _ ≤ ∫ ω, ∫ x, |cut ν Y (Iio x) ω| ∂L.measure ∂P
    rw [← integral_integral_swap (f := fun x ω => |cut ν Y (Iio x) ω|) hj]
    exact integral_mono (leftValue_int hf L.measure).abs hj.integral_prod_left
      (fun x => cut_average hm hb (Iio x))
  have he := add_le_add (add_le_add (cut_average (ν:=ν) (P:=P) hm hb (Iic l))
    (cut_average (ν:=ν) (P:=P) hm hb (Iic r))) (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
  rw [← integral_add' (hcut _) (hcut _),← integral_const_mul,
    ← integral_add ((hcut _).add (hcut _)) (hvar.const_mul 2)] at he
  exact he

end
end SKSharp.Moving
