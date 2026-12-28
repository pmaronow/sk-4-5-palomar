module
public import ShortThermalOldNewResponse

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.Thermal
noncomputable section

variable {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [Fintype ι]

theorem average_coordinates_integrable {μ : Measure Ω} [IsFiniteMeasure μ] (c : ℝ)
    (a : ι → Ω → ℝ) (ha : ∀ i, Integrable (a i) μ) :
    Integrable (fun z => c * ∑ i, a i z) μ :=
  (integrable_finsetSum _ fun i _ => ha i).const_mul c

theorem signed_average_transport {ν : Measure α} {μ : Measure Ω}
    (c : ℝ) (a : ι → α → ℝ) (A : ι → Ω → ℝ) (ha : ∀ i, Integrable (a i) ν)
    (hA : ∀ i, Integrable (A i) μ) (h : ∀ i, ∫ z, a i z ∂ν = ∫ z, A i z ∂μ) :
    (∫ z, c*(∑ i, a i z) ∂ν) = ∫ z, c*(∑ i, A i z) ∂μ := by
  simp only [integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => ha i), integral_finsetSum _ (fun i _ => hA i)]
  simp only [h]

omit [MeasurableSpace α] in
private theorem averageProduct_decomp (c b : ℝ) (a d : ι → α → ℝ) (z : α) :
    (c*(∑ i, a i z)-b)*(c*(∑ j, d j z)) =
      c^2*(∑ i, ∑ j, a i z*d j z)-b*(c*(∑ j, d j z)) := by
  rw [← Finset.sum_mul_sum]
  ring

theorem centered_twoAverage_transport [Finite α] [MeasurableSingletonClass α]
    {ν : Measure α} [IsFiniteMeasure ν] {μ : Measure Ω} [IsFiniteMeasure μ]
    (c b : ℝ) (u v : ι → α → ℝ) (U V : ι → Ω → ℝ)
    (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (bU : ∀ i z, ‖U i z‖ ≤ 1) (bV : ∀ i z, ‖V i z‖ ≤ 2)
    (hV' : ∀ j, (∫ z, v j z ∂ν) = ∫ z, V j z ∂μ)
    (hUV : ∀ i j, (∫ z, u i z*v j z ∂ν) = ∫ z, U i z*V j z ∂μ) :
    (∫ z, (c*(∑ i, u i z)-b)*(c*(∑ j, v j z)) ∂ν) =
      ∫ z, (c*(∑ i, U i z)-b)*(c*(∑ j, V j z)) ∂μ := by
  have hVint (i : ι) : Integrable (V i) μ :=
    Integrable.of_bound (hV i).aestronglyMeasurable 2 (.of_forall (bV i))
  have hUVint (i j : ι) : Integrable (fun z => U i z*V j z) μ :=
    (hVint j).bdd_mul (hU i).aestronglyMeasurable (.of_forall (bU i))
  have hLinear : (∫ z, b*(c*(∑ j, v j z)) ∂ν) = ∫ z, b*(c*(∑ j, V j z)) ∂μ := by
    have h := signed_average_transport c v V (fun _ => Integrable.of_finite) hVint hV'
    simp only [integral_const_mul] at h ⊢
    exact congrArg (b * ·) h
  simp_rw [averageProduct_decomp c b u v, averageProduct_decomp c b U V]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_sub ?_ ?_, hLinear]
  · apply congrArg (· - _)
    refine signed_average_transport (c^2) (fun i z => ∑ j, u i z*v j z)
      (fun i z => ∑ j, U i z*V j z) (fun _ => Integrable.of_finite)
      (fun i => integrable_finsetSum _ fun j _ => hUVint i j) ?_
    intro i
    rw [integral_finsetSum _ (fun _ _ => (Integrable.of_finite : Integrable _ ν)),
      integral_finsetSum _ (fun j _ => hUVint i j)]
    simp only [hUV]
  · exact average_coordinates_integrable (c^2) _
      fun i => integrable_finsetSum _ fun j _ => hUVint i j
  · exact (average_coordinates_integrable c V hVint).const_mul b

theorem spinProduct_abs_le_one {D : Trial}
    {a b : Sample D → ℝ} (ha : ∀ z, ‖a z‖ ≤ 1) (hb : ∀ z, ‖b z‖ ≤ 1) (z : Sample D) :
    ‖a z*b z‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul (ha z) (hb z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem spinDifference_abs_le_two {D : Trial}
    {a b : Sample D → ℝ} (ha : ∀ z, ‖a z‖ ≤ 1) (hb : ∀ z, ‖b z‖ ≤ 1) (z : Sample D) :
    ‖a z-b z‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add (ha z) (hb z)).trans (by norm_num))

end
end SKSharp.Thermal
