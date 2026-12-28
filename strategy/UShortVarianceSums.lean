module
public import UShortCenteredSquares

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

theorem finite_sum_square {I : Type*} (s : Finset I) (f : I → ℝ) :
    (∑ i ∈ s,f i)^2 ≤ (s.card:ℝ)*(∑ i ∈ s,(f i)^2) := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) s (fun _ => (1:ℝ)) f

theorem variance_finset_sum_le {I Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (s : Finset I) (f : I → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    variance (fun ω => ∑ i ∈ s,f i ω) P ≤ (s.card:ℝ)*(∑ i ∈ s,variance (f i) P) := by
  have hfI (i : I) (hi : i∈s) : Integrable (f i) P :=
    (hf i hi).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hfS : MemLp (fun ω => ∑ i ∈ s,f i ω) 2 P := memLp_finsetSum s hf
  let g (i : I) (ω : Ω) := f i ω-∫ u,f i u ∂P
  have hg (i : I) (hi : i∈s) : MemLp (g i) 2 P := (hf i hi).sub (memLp_const _)
  have hgS : MemLp (fun ω => ∑ i ∈ s,g i ω) 2 P := memLp_finsetSum s hg
  have he (ω : Ω) : (∑ i ∈ s,f i ω)-(∫ u,∑ i ∈ s,f i u ∂P) = ∑ i ∈ s,g i ω := by
    rw [integral_finsetSum s hfI,← Finset.sum_sub_distrib]
  rw [variance_eq_integral hfS.aemeasurable]
  simp_rw [he]
  calc
    _ ≤ ∫ ω,(s.card:ℝ)*(∑ i ∈ s,(g i ω)^2) ∂P :=
      integral_mono hgS.integrable_sq
        ((integrable_finsetSum s (fun i hi => (hg i hi).integrable_sq)).const_mul _)
        (fun ω => finite_sum_square s (fun i => g i ω))
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum s (fun i hi => (hg i hi).integrable_sq)]
      congr 1
      exact Finset.sum_congr rfl fun i hi => (variance_eq_integral (hf i hi).aemeasurable).symm

theorem partition_variance_finset_sum_le {T Ω I J : Type*} [MeasurableSpace T]
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P]
    (η : I → Measure T) [∀ i, IsFiniteMeasure (η i)] (s : Finset J)
    (F : J → T → Ω → ℝ) (hF : ∀ j ∈ s, Measurable (Function.uncurry (F j)))
    {B : J → ℝ} (hB : ∀ j ∈ s, ∀ z p, |F j z p| ≤ B j)
    (w : I → T → ℝ) (hw : ∀ i, Measurable (w i)) (hW : ∀ i z, |w i z| ≤ 1) :
    (∑ i,variance (fun p => ∫ z,w i z*(∑ j ∈ s,F j z p) ∂(η i)) P) ≤
      (s.card:ℝ)*(∑ j ∈ s,∑ i,variance (fun p => ∫ z,w i z*F j z p ∂(η i)) P) := by
  let H (i : I) (j : J) (z : T) (p : Ω) := w i z*F j z p
  have hm (i : I) (j : J) (hj : j∈s) : Measurable (Function.uncurry (H i j)) :=
    ((hw i).comp measurable_fst).mul (hF j hj)
  have hb (i : I) (j : J) (hj : j∈s) (z : T) (p : Ω) : |H i j z p| ≤ B j :=
    (abs_mul _ _).trans_le ((mul_le_mul (hW i z) (hB j hj z p) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have hi (i : I) (j : J) (hj : j∈s) (p : Ω) : Integrable (fun z => H i j z p) (η i) :=
    Integrable.of_bound ((hm i j hj).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      _ (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb i j hj z p)
  have hLp (i : I) (j : J) (hj : j∈s) : MemLp (fun p => ∫ z,H i j z p ∂(η i)) 2 P :=
    MemLp.of_bound (hm i j hj).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (B j*(η i).real univ) (.of_forall fun p =>
        norm_integral_le_of_norm_le_const (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb i j hj z p))
  have he (i : I) (p : Ω) :
      (∫ z,w i z*(∑ j ∈ s,F j z p) ∂(η i)) = ∑ j ∈ s,∫ z,H i j z p ∂(η i) := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum s (fun j hj => hi i j hj p)
  simp_rw [he]
  calc
    _ ≤ ∑ i,(s.card:ℝ)*(∑ j ∈ s,variance (fun p => ∫ z,H i j z p ∂(η i)) P) :=
      Finset.sum_le_sum fun i _ => variance_finset_sum_le P s _ (hLp i)
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_comm]

end
end SKSharp.UpperFlank
