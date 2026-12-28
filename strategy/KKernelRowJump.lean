module
public import KKernelRowDerivative

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativeFollowup
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

abbrev kernelRowDomain (t a b : Paper.Overlap) : Set Paper.Overlap := Ioi t ∩ Ico a b

def movingKernelRowRemainder (β : ℝ) (μ : Paper.ParisiMeasure) (t : Paper.Overlap)
    (ν : Measure Paper.Overlap) (W : Paper.Overlap → ℝ) (a b : Paper.Overlap) : ℝ :=
  ∫ z in Ioi t,W z*movingKernelRemainder β μ a b z ∂ν

def movingKernelRowJump (β : ℝ) (μ : Paper.ParisiMeasure) (t : Paper.Overlap)
    (ν : Measure Paper.Overlap) (W : Paper.Overlap → ℝ) (a b : Paper.Overlap) : ℝ :=
  ∫ z in kernelRowDomain t a b,W z*movingKernelStep β μ z ∂ν

set_option maxHeartbeats 900000 in
theorem movingKernelRowSlope_sub (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (t : Paper.Overlap)
    (ν : Measure Paper.Overlap) (W : Paper.Overlap → ℝ) (hW : Integrable W ν)
    {a b : Paper.Overlap} (hab : a≤b) :
    movingKernelRowSlope β μ t ν W b-movingKernelRowSlope β μ t ν W a =
      movingKernelRowRemainder β μ t ν W a b-movingKernelRowJump β μ t ν W a b := by
  let η := ν.restrict (Ioi t)
  let S (q : ℝ) (z : Paper.Overlap) := movingKernelSlope β μ q z
  let J (z : Paper.Overlap) := movingKernelStep β μ z
  let R (z : Paper.Overlap) := movingKernelRemainder β μ a b z
  let I : Set Paper.Overlap := Ico a b
  obtain ⟨B,_,hB⟩ := movingKernelSlope_bounds β
  obtain ⟨C,_,hC⟩ := movingKernelRemainder_bound β hβ
  have hS (q : ℝ) : Measurable (S q) := (measurable_movingKernelSlope_old β hβ μ q).comp measurable_subtype_coe
  have hJ : Measurable J := (continuous_movingKernelStep β hβ μ).measurable.comp measurable_subtype_coe
  have hR : Measurable R := (measurable_movingKernelRemainder β hβ μ a b).comp measurable_subtype_coe
  have hI : MeasurableSet I := measurableSet_Ico
  have hWi : Integrable W η := hW.integrableOn
  have hSi (q : ℝ) : Integrable (fun z => W z*S q z) η := by
    simpa only [mul_comm (W _)] using hWi.bdd_mul (hS q).aestronglyMeasurable
      (.of_forall fun z => (hB μ q z).1)
  have hJi : Integrable (fun z => W z*J z) η := by
    simpa only [mul_comm (W _)] using hWi.bdd_mul hJ.aestronglyMeasurable
      (.of_forall fun z => (hB μ z z).2)
  have hRi : Integrable (fun z => W z*R z) η := by
    simpa only [mul_comm (W _)] using hWi.bdd_mul hR.aestronglyMeasurable
      (.of_forall fun z => hC μ a.property b.property z.property hab)
  have hE (z : Paper.Overlap) :
      W z*S b z-W z*S a z=W z*R z-I.indicator (fun v => W v*J v) z := by
    unfold S R movingKernelRemainder J
    by_cases hz : z∈I
    · have hz' : (z:ℝ)∈Ico (a:ℝ) (b:ℝ) := hz
      rw [indicator_of_mem hz,indicator_of_mem hz']
      ring
    · have hz' : (z:ℝ)∉Ico (a:ℝ) (b:ℝ) := hz
      rw [indicator_of_notMem hz,indicator_of_notMem hz',add_zero,sub_zero,mul_sub]
  have hRestr : (∫ z in I,W z*J z ∂η)=(∫ z in kernelRowDomain t a b,W z*J z ∂ν) := by
    simp only [η,Measure.restrict_restrict hI,kernelRowDomain,inter_comm I,I]
  change (∫ z,W z*S b z ∂η)-(∫ z,W z*S a z ∂η) =
    (∫ z,W z*R z ∂η)-(∫ z in kernelRowDomain t a b,W z*J z ∂ν)
  rw [←integral_sub (hSi b) (hSi a),integral_congr_ae (.of_forall hE),
    integral_sub hRi (hJi.indicator hI),integral_indicator hI,hRestr]

theorem movingKernelRowRemainder_bound (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (t : Paper.Overlap) (ν : Measure Paper.Overlap) (W : Paper.Overlap → ℝ) (hW : Integrable W ν)
    {a b : Paper.Overlap} {C : ℝ}
    (hC : ∀ z : Paper.Overlap,‖movingKernelRemainder β μ a b z‖≤C*((b:ℝ)-a)) :
    ‖movingKernelRowRemainder β μ t ν W a b‖≤C*((b:ℝ)-a)*(∫ z in Ioi t,‖W z‖ ∂ν) := by
  let η := ν.restrict (Ioi t)
  let R (z : Paper.Overlap) := movingKernelRemainder β μ a b z
  let K := C*((b:ℝ)-a)
  have hR : Measurable R := (measurable_movingKernelRemainder β hβ μ a b).comp measurable_subtype_coe
  have hWi : Integrable W η := hW.integrableOn
  have hi : Integrable (fun z => W z*R z) η := by
    simpa only [mul_comm (W _)] using hWi.bdd_mul hR.aestronglyMeasurable (.of_forall hC)
  change ‖∫ z,W z*R z ∂η‖≤K*(∫ z,‖W z‖ ∂η)
  rw [←integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hi.norm (hWi.norm.const_mul K) fun z => by
    rw [norm_mul,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _))

end
end SKSharp.Scalar
