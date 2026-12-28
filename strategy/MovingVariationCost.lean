module
public import MovingIntegral
public import MovingRectangle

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

def variationValue (ν : Measure Level) (L : StieltjesFunction Level) (Y : Level → Ω → ℝ)
    (ω : Ω) := variationIntegral L ν (fun q => Y q ω)

namespace Control

omit [IsProbabilityMeasure P] in
lemma variation_meas (d : Control P ν Y Q) (L : StieltjesFunction Level) :
    Measurable (variationValue ν L Y) :=
  d.left_joint.abs.stronglyMeasurable.integral_prod_left'.measurable

omit [IsProbabilityMeasure P] in
theorem variation_bound (d : Control P ν Y Q) (hL : L.measure.real univ ≤ 1)
    (ω : Ω) : |variationValue ν L Y ω| ≤ 4 := by
  have hh := integral_mono (leftValue_int (d.path_int ω) L.measure).abs
    (integrable_const (4:ℝ)) (fun q => d.cut_bound (Iio q) ω)
  rw [integral_const,smul_eq_mul] at hh
  refine (abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)).trans_le ?_
  exact hh.trans (mul_le_of_le_one_left (by norm_num) hL)

omit [IsProbabilityMeasure P] in
lemma variation_mark (d : Control P ν Y Q) (hL : L.measure.real univ ≤ 1) :
    Delay.Mark P (fun ω => variationValue ν L Y ω^2) 16 := by
  refine ⟨by norm_num,((d.variation_meas L).pow_const 2).aestronglyMeasurable,
    .of_forall fun ω => ⟨sq_nonneg _,?_⟩⟩
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (d.variation_bound hL ω) 2).trans (by norm_num)

theorem variation_energy (d : Control P ν Y Q) (hL : L.measure.real univ ≤ 1) :
    (∫ ω, variationValue ν L Y ω^2 ∂P) ≤ ∫ q, Q q ∂ν := by
  let V (q : Level) := cut ν Y (Iio q)
  have hi : Integrable (Function.uncurry (fun q ω => V q ω^2)) (L.measure.prod P) :=
    Integrable.of_bound (d.left_joint.pow_const 2).aestronglyMeasurable 16
      (.of_forall fun z => by
        change ‖V z.1 z.2^2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (d.cut_bound _ _) 2).trans (by norm_num))
  calc
    _ ≤ ∫ ω, ∫ q, V q ω^2 ∂L.measure ∂P := by
      refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi.integral_prod_right ?_
      filter_upwards [hi.prod_left_ae] with ω hw
      have hv : Integrable (fun q => |V q ω|) L.measure :=
        (leftValue_int (d.path_int ω) L.measure).abs
      have hw' : Integrable (fun q => abs (|V q ω|)^2) L.measure := by
        simpa only [sq_abs,Function.uncurry] using hw
      have hj := MomentBound.jensen hL hv hw' (by norm_num)
      simp only [sq_abs] at hj
      exact hj
    _ = ∫ q, ∫ ω, V q ω^2 ∂P ∂L.measure := (integral_integral_swap hi).symm
    _ ≤ ∫ _ : Level, ∫ q, Q q ∂ν ∂L.measure :=
      integral_mono hi.integral_prod_left (integrable_const _) (fun _ => d.cut_energy _)
    _ ≤ _ := by
      rw [integral_const,smul_eq_mul]
      exact mul_le_of_le_one_left (integral_nonneg d.nonneg) hL

end Control

end
end SKSharp.Moving
