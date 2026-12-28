module
public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SKSharp.LowerTruncation
noncomputable section

theorem fourthMoment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) {B H e : ℝ}
    (hB : ∀ ω, |X ω| ≤ B)
    (htail : P.real {ω | H < |X ω|} ≤ e) :
    (∫ ω, X ω^4 ∂P) ≤ H^2*(∫ ω, X ω^2 ∂P)+B^4*e := by
  let E := {ω | H < |X ω|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hX.abs
  have hi (k : ℕ) : Integrable (fun ω => X ω^k) P := by
    refine Integrable.of_bound (hX.pow_const k).aestronglyMeasurable (B^k) (.of_forall fun ω => ?_)
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) _
  have hE' : Integrable (E.indicator (fun _ => B^4)) P := (integrable_const _).indicator hE
  have h := integral_mono (hi 4) (((hi 2).const_mul (H^2)).add hE') (fun ω => by
    change X ω^4 ≤ H^2*X ω^2+ E.indicator (fun _ => B^4) ω
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw]
      calc
        _ = |X ω|^4 := by rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ X ω^4)]
        _ ≤ B^4 := pow_le_pow_left₀ (abs_nonneg _) (hB ω) _
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · rw [indicator_of_notMem hw,add_zero,pow_succ' (X ω) 3]
      have hH' : |X ω| ≤ H := le_of_not_gt hw
      have hq : X ω^2 ≤ H^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hH' _
      have hmul := mul_le_mul_of_nonneg_right hq (sq_nonneg (X ω))
      nlinarith only [hmul])
  have he := integral_add (((hi 2).const_mul (H^2))) hE'
  rw [integral_const_mul,integral_indicator_const _ hE,smul_eq_mul] at he
  rw [mul_comm (P.real E)] at he
  exact (h.trans_eq he).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left htail (show 0 ≤ B^4 by positivity)) _)

end
end SKSharp.LowerTruncation
