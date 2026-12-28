module
public import LowerFiniteMomentSum

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set

namespace SKSharp.LowerTruncation
noncomputable section

theorem moment_average_le_sum {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (Q : Measure α) (P : Measure Ω) [IsProbabilityMeasure Q] [IsFiniteMeasure P]
    (s : Finset ι) (F : ι → α → Ω → ℝ) (T : α → Ω → ℝ) (j : ℕ) (B C : ι → ℝ)
    (hTm : Measurable (Function.uncurry T))
    (hT : ∀ q ω, 0 ≤ T q ω)
    (hFm : ∀ i ∈ s, Measurable (Function.uncurry (F i)))
    (hF : ∀ i ∈ s, ∀ q ω, F i q ω ∈ Set.Icc 0 (B i))
    (hdom : ∀ᵐ q ∂Q, ∀ᵐ ω ∂P, T q ω ≤ ∑ i ∈ s, F i q ω)
    (hC : ∀ i ∈ s, (∫ ω, (∫ q, F i q ω ∂Q)^(j+1) ∂P) ≤ C i) :
    (∫ ω, (∫ q, T q ω ∂Q)^(j+1) ∂P) ≤ (s.card:ℝ)^j * ∑ i ∈ s, C i := by
  let U (i : ι) (ω : Ω) := ∫ q, F i q ω ∂Q
  let A (ω : Ω) := ∫ q, T q ω ∂Q
  have hU (i : ι) (hi : i ∈ s) (ω : Ω) : 0 ≤ U i ω :=
    integral_nonneg fun q => (hF i hi q ω).1
  have hUb (i : ι) (hi : i ∈ s) (ω : Ω) : U i ω ≤ B i :=
    (integral_mono_of_nonneg (.of_forall fun q => (hF i hi q ω).1) (integrable_const _)
      (.of_forall fun q => (hF i hi q ω).2)).trans_eq (by simp)
  have hDom : ∀ᵐ ω ∂P, A ω ≤ ∑ i ∈ s, U i ω := by
    have hDset : MeasurableSet {z : α × Ω | T z.1 z.2 ≤ ∑ i ∈ s, F i z.1 z.2} :=
      measurableSet_le hTm (Finset.measurable_sum _ hFm)
    have hDAE := (Measure.ae_ae_comm hDset).mp hdom
    filter_upwards [hDAE] with ω hω
    have hFi (i : ι) (hi : i ∈ s) : Integrable (fun q => F i q ω) Q :=
      Integrable.of_bound ((hFm i hi).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (B i) (.of_forall fun q => (Real.norm_of_nonneg (hF i hi q ω).1).trans_le (hF i hi q ω).2)
    exact (integral_mono_of_nonneg (.of_forall fun q => hT q ω) (integrable_finsetSum s hFi) hω).trans_eq
      (integral_finsetSum s hFi)
  refine moment_le_sum P s U A j C (.of_forall fun ω => integral_nonneg fun q => hT q ω)
    (fun ω i hi => hU i hi ω) hDom ?_ hC
  intro i hi
  have hm : Measurable (U i) := (hFm i hi).stronglyMeasurable.integral_prod_left'.measurable
  refine Integrable.of_bound (hm.pow_const (j+1)).aestronglyMeasurable (B i^(j+1)) (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (hU i hi ω) _)]
  exact pow_le_pow_left₀ (hU i hi ω) (hUb i hi ω) _

end
end SKSharp.LowerTruncation
