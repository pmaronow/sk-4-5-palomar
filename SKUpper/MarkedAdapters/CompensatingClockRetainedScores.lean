module
public import SKUpper.MarkedAdapters.RetainedHeatCurves
public import SKUpper.MarkedAdapters.NativeEdgeTower
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper FourPapersCommon
open scoped Topology

namespace SKUpper.Marked

open private admissible_rounded tendsto_edgeLogWeight edgeLogWeight_abs_le rowGrowth rowGrowth_nonneg
  rowNoiseSize integrable_exp_rowNoiseSize measurable_edgeLogWeight from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private integral_freshEdge_density from
  SKUpper.MarkedAdapters.IncidentShiftAnalysis

theorem tendsto_rounded_edgeIntegral {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    {fixed : Set Level} (M : RetainedMesh fixed) (g : Couplings m) {a b : Level} (hab : a ≤ b)
    {x : Fin m → ℝ} {xj : ℕ → Fin m → ℝ} (hx : Tendsto xj atTop (𝓝 x))
    (F : ℕ → VectorBrownianSample m → ℝ) (G : VectorBrownianSample m → ℝ)
    (hM : ∀ j, Measurable (F j)) (hB : ∀ j w, |F j w| ≤ 1)
    (hF : ∀ w, Tendsto (fun j => F j w) atTop (𝓝 (G w))) :
    Tendsto (fun j => ∫ w, F j w ∂freshEdge (M.row R j) g (M.round j a) (M.round j b) (xj j)) atTop
      (𝓝 (∫ w, G w ∂freshEdge R g a b x)) := by
  choose K hK using fun i => (hr.2.2.2 i).2.2
  let C := 3 * rowGrowth R K
  let L := fun j w => edgeLogWeight (M.row R j) g (M.round j a) (M.round j b) (xj j) w
  let L₀ := edgeLogWeight R g a b x
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (rowGrowth_nonneg R K)
  let bound := fun w => Real.exp (C * (1 + ‖g‖ + (‖x‖+1))) * Real.exp (C * rowNoiseSize R w)
  have hbound : Integrable bound (vectorBrownianMeasure m) := (integrable_exp_rowNoiseSize R C).const_mul _
  have hxBound : ∀ᶠ j in atTop, ‖xj j‖ ≤ ‖x‖+1 :=
    (hx.norm.eventually_lt_const (show ‖x‖ < ‖x‖+1 by linarith)).mono fun _ h => h.le
  have hc (j) : ∀ i, Monotone ((M.row R j).clock i) := fun i => (hr.2.2.2 i).2.1
  have heq (j) : (∫ w, F j w ∂freshEdge (M.row R j) g (M.round j a) (M.round j b) (xj j)) =
      ∫ w, Real.exp (L j w) * F j w ∂vectorBrownianMeasure m :=
    integral_freshEdge_density (M.row R j) (hc j) g (M.round j a) (M.round j b) (xj j) (F j)
  rw [show (∫ w, G w ∂freshEdge R g a b x) = ∫ w, Real.exp (L₀ w) * G w ∂vectorBrownianMeasure m from
      integral_freshEdge_density R (fun i => (hr.2.2.2 i).2.1) g a b x G]
  simp_rw [heq]
  apply tendsto_integral_filter_of_dominated_convergence bound
  · refine .of_forall fun j => ?_
    have hm : Measurable (L j) := measurable_edgeLogWeight (M.row R j) (admissible_rounded R hr M j)
      (M.round j a) (M.round j b) measurable_const measurable_const measurable_id
    exact (hm.exp.mul (hM j)).aestronglyMeasurable
  · filter_upwards [hxBound] with j hj
    refine .of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hrow := edgeLogWeight_abs_le (M.row R j) (admissible_rounded R hr M j) K hK
      g (M.round j a) (M.round j b) (xj j) w
    change |L j w| ≤ C * (1 + ‖g‖ + ‖xj j‖ + rowNoiseSize R w) at hrow
    calc
      _ ≤ Real.exp (L j w) * 1 := mul_le_mul_of_nonneg_left (hB j w) (Real.exp_nonneg _)
      _ ≤ Real.exp (C * (1 + ‖g‖ + (‖x‖+1) + rowNoiseSize R w)) := by
        rw [mul_one, Real.exp_le_exp]
        exact (le_abs_self _).trans (hrow.trans (mul_le_mul_of_nonneg_left (by linarith only [hj]) hC))
      _ = bound w := by rw [mul_add, Real.exp_add]
  · exact hbound
  · exact .of_forall fun w => (((Real.continuous_exp.tendsto _).comp
      (tendsto_edgeLogWeight R hr M g hab w hx)).mul (hF w))

end SKUpper.Marked
