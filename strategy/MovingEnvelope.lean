module
public import MovingSplit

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

def variationIntegral (L : StieltjesFunction Level) (ν : Measure Level) (f : Level → ℝ) :=
  ∫ q, |leftValue ν f q| ∂L.measure

def envelope (L : StieltjesFunction Level) (ν : Measure Level) (f : Level → ℝ) (l r : Level) :=
  |∫ q in Iic l, f q ∂ν| + |∫ q in Iic r, f q ∂ν| + 2*variationIntegral L ν f

omit [IsFiniteMeasure ν] in
lemma envelope_nonneg (L : StieltjesFunction Level) (ν : Measure Level) (f : Level → ℝ) (l r : Level) :
    0 ≤ envelope L ν f l r :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))

lemma prefix_cost (hf : Integrable f ν) (L : StieltjesFunction Level) (b : Level) :
    |∫ q in Iic b, leftValue ν f q ∂L.measure| ≤ variationIntegral L ν f :=
  abs_integral_le_integral_abs.trans (setIntegral_le_integral
    (leftValue_int hf L.measure).abs (.of_forall fun _ => abs_nonneg _))

theorem Change.prefix_bound (h : Change L B a) (b : Level) (hf : Integrable f ν) :
    |∫ x in Iic b, a x*f x ∂ν| ≤ B * (|∫ x in Iic b, f x ∂ν| + variationIntegral L ν f) := by
  have he : variationIntegral h.rising ν f + variationIntegral h.falling ν f =
      2*B*variationIntegral L ν f := by
    unfold variationIntegral
    rw [← integral_add_measure (leftValue_int hf _).abs (leftValue_int hf _).abs,
      h.total,integral_smul_nnreal_measure]
    rfl
  have hp := h.parts b hf
  have hb := mul_le_mul_of_nonneg_right (h.size b) (abs_nonneg (∫ x in Iic b, f x ∂ν))
  rw [← abs_mul] at hb
  obtain ⟨hl,hr⟩ := abs_le.mp hb
  have hr' := (abs_le.mp (prefix_cost hf h.rising b))
  have hf' := (abs_le.mp (prefix_cost hf h.falling b))
  exact abs_le.mpr ⟨by linarith only [hp,he,hl,hr'.2,hf'.1],
    by linarith only [hp,he,hr,hr'.1,hf'.2]⟩

theorem Change.interval_bound (h : Change L B a) {l r : Level} (hlr : l ≤ r)
    (hf : Integrable f ν) :
    |∫ x in Ioc l r, a x*f x ∂ν| ≤ B * envelope L ν f l r := by
  rw [← Iic_sdiff_Iic, setIntegral_sdiff measurableSet_Iic (h.int hf).integrableOn
    (Iic_subset_Iic.mpr hlr)]
  exact ((abs_sub _ _).trans (add_le_add (h.prefix_bound _ hf)
    (h.prefix_bound _ hf))).trans_eq (by unfold envelope; ring)

end
end SKSharp.Moving
