module
public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SKSharp.LowerTruncation
noncomputable section

theorem moment_average_le {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω]
    (Q : Measure ι) (P : Measure Ω) [IsProbabilityMeasure Q] [IsFiniteMeasure P]
    (F : ι → Ω → ℝ) (hm : Measurable (Function.uncurry F)) {C : ℝ}
    (hF : ∀ i ω, F i ω ∈ Icc 0 C) (k : ℕ) {B : ℝ}
    (hB : ∀ᵐ i ∂Q, (∫ ω, F i ω^k ∂P) ≤ B) :
    (∫ ω, (∫ i, F i ω ∂Q)^k ∂P) ≤ B := by
  have hM : Integrable (fun z : ι × Ω => F z.1 z.2^k) (Q.prod P) := by
    refine Integrable.of_bound (hm.pow_const k).aestronglyMeasurable (C^k) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hF z.1 z.2).1 _)]
    exact pow_le_pow_left₀ (hF z.1 z.2).1 (hF z.1 z.2).2 _
  have hJ (ω : Ω) : (∫ i, F i ω ∂Q)^k ≤ ∫ i, F i ω^k ∂Q := by
    have hf : Measurable (fun i => F i ω) := hm.comp (measurable_id.prodMk measurable_const)
    have hfi : Integrable (fun i => F i ω) Q :=
      Integrable.of_bound hf.aestronglyMeasurable C
        (.of_forall fun i => (Real.norm_of_nonneg (hF i ω).1).trans_le (hF i ω).2)
    have hfip : Integrable (fun i => F i ω^k) Q :=
      Integrable.of_bound (hf.pow_const k).aestronglyMeasurable (C^k)
        (.of_forall fun i => (Real.norm_of_nonneg (pow_nonneg (hF i ω).1 _)).trans_le
          (pow_le_pow_left₀ (hF i ω).1 (hF i ω).2 _))
    exact (convexOn_pow (𝕜 := ℝ) k).map_integral_le (by fun_prop) isClosed_Ici
      (.of_forall fun i => (hF i ω).1) hfi hfip
  calc
    _ ≤ ∫ ω, ∫ i, F i ω^k ∂Q ∂P :=
      integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg
        (integral_nonneg fun i => (hF i ω).1) _) hM.integral_prod_right (.of_forall hJ)
    _ = ∫ i, ∫ ω, F i ω^k ∂P ∂Q := (integral_integral_swap hM).symm
    _ ≤ _ :=
      (integral_mono_of_nonneg (.of_forall fun i => integral_nonneg (fun ω => pow_nonneg (hF i ω).1 _))
        (integrable_const _) hB).trans_eq (by simp)

end
end SKSharp.LowerTruncation
