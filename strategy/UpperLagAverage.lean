module
public import LowerWindowMomentSum
public import LowerAverageMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

open LowerTruncation

theorem mesh_average {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (Q : Measure α) (P : Measure Ω) [IsProbabilityMeasure Q] [IsFiniteMeasure P]
    (T A B : α → Ω → ℝ) (k : ℕ) {X Y : ℝ}
    (hTm : Measurable (Function.uncurry T)) (hT : ∀ q ω, 0 ≤ T q ω)
    (hAm : Measurable (Function.uncurry A)) (hA : ∀ q ω, A q ω ∈ Icc 0 4)
    (hBm : Measurable (Function.uncurry B)) (hB : ∀ q ω, B q ω ∈ Icc 0 4)
    (hdom : ∀ᵐ q ∂Q, ∀ᵐ ω ∂P, T q ω ≤ 3*A q ω + 12*B q ω)
    (hX : ∀ᵐ q ∂Q, (∫ ω, A q ω^(k+1) ∂P) ≤ X)
    (hY : (∫ ω, (∫ q, B q ω ∂Q)^(k+1) ∂P) ≤ Y) :
    (∫ ω, (∫ q, T q ω ∂Q)^(k+1) ∂P) ≤ 2^k*(3^(k+1)*X + 12^(k+1)*Y) := by
  let F (i : Bool) := if i then (fun q ω => 12*B q ω) else (fun q ω => 3*A q ω)
  let C (i : Bool) := if i then 12^(k+1)*Y else 3^(k+1)*X
  have hFm (i : Bool) (_ : i ∈ Finset.univ) : Measurable (Function.uncurry (F i)) := by
    cases i
    · exact measurable_const.mul hAm
    · exact measurable_const.mul hBm
  have hF (i : Bool) (_ : i ∈ Finset.univ) (q : α) (ω : Ω) : F i q ω ∈ Icc 0 48 := by
    cases i
    · change 3*A q ω ∈ Icc (0:ℝ) 48
      constructor <;> linarith only [(hA q ω).1,(hA q ω).2]
    · change 12*B q ω ∈ Icc (0:ℝ) 48
      constructor <;> linarith only [(hB q ω).1,(hB q ω).2]
  have hC (i : Bool) (_ : i ∈ Finset.univ) : (∫ ω, (∫ q, F i q ω ∂Q)^(k+1) ∂P) ≤ C i := by
    cases i
    · change (∫ ω, (∫ q, 3*A q ω ∂Q)^(k+1) ∂P) ≤ 3^(k+1)*X
      simp_rw [integral_const_mul,mul_pow,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (moment_average_le Q P A hAm hA _ hX) (by positivity)
    · change (∫ ω, (∫ q, 12*B q ω ∂Q)^(k+1) ∂P) ≤ 12^(k+1)*Y
      simp_rw [integral_const_mul,mul_pow,integral_const_mul]
      exact mul_le_mul_of_nonneg_left hY (by positivity)
  have hd : ∀ᵐ q ∂Q, ∀ᵐ ω ∂P, T q ω ≤ ∑ i : Bool, F i q ω := by
    simp only [Fintype.sum_bool,F,↓reduceIte,Bool.false_eq_true]
    simpa only [add_comm] using hdom
  have h := moment_average_le_sum Q P Finset.univ F T k (fun _ => 48) C hTm hT hFm hF hd hC
  simpa [Fintype.sum_bool,C,add_comm] using h

end
end SKSharp.Path
