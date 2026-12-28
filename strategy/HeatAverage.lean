module
public import FourPapersCommon.FiniteStateCascadeGrowth
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon

variable {S I : Type*} [Fintype S] [Fintype I]

def average (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (f : FiniteStateField S → ℝ) (H : FiniteStateField S) : ℝ :=
  ∫ z, f (H+L z) ∂stdGaussian (FiniteStateGaussianInput I)

theorem exp_shift_le {U : FiniteStateField S → ℝ} (hU : LipschitzWith 1 U)
    (v : ℝ) {H H' : FiniteStateField S} {R : ℝ} (hclose : ‖H'-H‖ ≤ R) :
    Real.exp (v*U H') ≤ Real.exp (|v| * R)*Real.exp (v*U H) := by
  have h := hU.norm_sub_le H' H
  simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs] at h
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    v*U H' = v*(U H'-U H)+v*U H := by ring
    _ ≤ |v*(U H'-U H)| + v*U H := by linarith only [le_abs_self (v*(U H'-U H))]
    _ ≤ _ := by
      rw [abs_mul]
      linarith only [mul_le_mul_of_nonneg_left (h.trans hclose) (abs_nonneg v)]

variable {U f g : FiniteStateField S → ℝ} {v B A : ℝ}
variable (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)

theorem integrable_average (hU : LipschitzWith 1 U) (hf : Continuous f)
    (hb : ∀ H, |f H| ≤ B*Real.exp (v*U H)) (H : FiniteStateField S) :
    Integrable (fun z => f (H+L z)) (stdGaussian (FiniteStateGaussianInput I)) := by
  apply ((integrable_exp_finiteStateGaussian_lipschitz U hU L H v).const_mul B).mono'
    (hf.comp (by fun_prop)).aestronglyMeasurable
  exact .of_forall fun z => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hb (H+L z)

theorem abs_average_le (hU : LipschitzWith 1 U) (hf : Continuous f)
    (hb : ∀ H, |f H| ≤ B*Real.exp (v*U H)) (H : FiniteStateField S) :
    |average L f H| ≤ B * average L (fun y => Real.exp (v*U y)) H := by
  unfold average
  rw [← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (integrable_average L hU hf hb H).abs
      ((integrable_exp_finiteStateGaussian_lipschitz U hU L H v).const_mul B)
      (fun z => hb (H+L z)))

theorem continuous_average (hU : LipschitzWith 1 U) (hf : Continuous f) (hB : 0 ≤ B)
    (hb : ∀ H, |f H| ≤ B*Real.exp (v*U H)) : Continuous (average L f) := by
  apply continuous_iff_continuousAt.mpr
  intro H
  let P := stdGaussian (FiniteStateGaussianInput I)
  apply continuousAt_of_dominated (μ := P)
    (bound := fun z => (B*Real.exp |v|)*Real.exp (v*U (H+L z)))
  · exact .of_forall fun y => (hf.comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds H (by norm_num : (0:ℝ) < 1)] with y hy
    refine .of_forall fun z => ?_
    have hclose : ‖(y+L z)-(H+L z)‖ ≤ 1 := by
      rw [add_sub_add_right_eq_sub]
      exact (dist_eq_norm y H ▸ Metric.mem_ball.mp hy).le
    rw [Real.norm_eq_abs, mul_assoc]
    apply (hb _).trans (mul_le_mul_of_nonneg_left ?_ hB)
    simpa only [mul_one] using exp_shift_le hU v hclose
  · exact (integrable_exp_finiteStateGaussian_lipschitz U hU L H v).const_mul _
  · exact .of_forall fun z => (hf.comp (by fun_prop)).continuousAt

theorem hasDerivAt_average_shift (hU : LipschitzWith 1 U) (hf : Continuous f)
    (hg : Continuous g) (hA : 0 ≤ A)
    (hfB : ∀ H, |f H| ≤ B*Real.exp (v*U H))
    (hgA : ∀ H, |g H| ≤ A*Real.exp (v*U H)) (K H : FiniteStateField S) (t : ℝ)
    (hd : ∀ y q, HasDerivAt (fun w : ℝ => f (y+w • K)) (g (y+q • K)) q) :
    HasDerivAt (fun q : ℝ => average L f (H+q • K)) (average L g (H+t • K)) t := by
  let P := stdGaussian (FiniteStateGaussianInput I)
  have eq (q : ℝ) (z : FiniteStateGaussianInput I) :
      (H+q • K)+L z = (H+L z)+q • K := add_right_comm _ _ _
  have hHd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (x₀ := t)
    (s := Metric.ball t 1) (F := fun q z => f ((H+q • K)+L z))
    (F' := fun q z => g ((H+q • K)+L z))
    (bound := fun z => (A*Real.exp (|v| * ‖K‖))*Real.exp (v*U ((H+t • K)+L z)))
    (Metric.ball_mem_nhds t (by norm_num))
    (.of_forall fun q => (hf.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_average L hU hf hfB (H+t • K))
    (hg.comp (by fun_prop)).aestronglyMeasurable
    (by
      refine .of_forall fun z q hq => ?_
      have hclose : ‖((H+q • K)+L z)-((H+t • K)+L z)‖ ≤ ‖K‖ := by
        rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have htq : |q-t| ≤ 1 := (Real.dist_eq q t ▸ Metric.mem_ball.mp hq).le
        exact mul_le_of_le_one_left (norm_nonneg K) htq
      rw [Real.norm_eq_abs, mul_assoc]
      exact (hgA _).trans (mul_le_mul_of_nonneg_left (exp_shift_le hU v hclose) hA))
    ((integrable_exp_finiteStateGaussian_lipschitz U hU L (H+t • K) v).const_mul _)
    (.of_forall fun z q _ => by simpa only [eq] using hd (H+L z) q)
  exact hHd.2

end
end SKSharp.Heat
