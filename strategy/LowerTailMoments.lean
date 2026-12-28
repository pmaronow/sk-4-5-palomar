module
public import LowerWindowProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SKSharp.LowerTruncation
noncomputable section

theorem bounded_power_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hB : ∀ ω, f ω ∈ Icc 0 1) {a e : ℝ} (ha : 0 ≤ a)
    (he : P.real {ω | a < f ω} ≤ e) (k : ℕ) :
    (∫ ω, f ω^k ∂P) ≤ a^k+e := by
  let S : Set Ω := {ω | a < f ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  have hI : Integrable (fun ω => f ω^k) P := Integrable.of_bound (hf.pow_const k).aestronglyMeasurable 1
    (.of_forall fun ω => (Real.norm_of_nonneg (pow_nonneg (hB ω).1 _)).trans_le
      (pow_le_one₀ (hB ω).1 (hB ω).2))
  have hR : Integrable (fun ω => a^k+(S.indicator (fun _ => (1:ℝ))) ω) P :=
    (integrable_const _).add ((integrable_const _).indicator hS)
  calc
    _ ≤ ∫ ω, a^k+S.indicator (fun _ => (1:ℝ)) ω ∂P := integral_mono hI hR fun ω => by
      by_cases hω : ω ∈ S
      · rw [indicator_of_mem hω]
        exact (pow_le_one₀ (hB ω).1 (hB ω).2).trans (le_add_of_nonneg_left (pow_nonneg ha _))
      · rw [indicator_of_notMem hω,add_zero]
        exact pow_le_pow_left₀ (hB ω).1 (le_of_not_gt hω) _
    _ = a^k+P.real S := by
      rw [integral_add (integrable_const _) ((integrable_const (1:ℝ)).indicator hS),
        integral_const,probReal_univ,one_smul,integral_indicator_const _ hS,smul_eq_mul,mul_one]
    _ ≤ _ := add_le_add le_rfl he

theorem ofReal_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {S : Set Ω} {e : ℝ} (he : P.real S ≤ e) :
    P S ≤ ENNReal.ofReal e :=
  (le_of_eq (ENNReal.ofReal_toReal (measure_ne_top P S)).symm).trans (ENNReal.ofReal_le_ofReal he)

end
end SKSharp.LowerTruncation
