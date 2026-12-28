module
public import SKUpper.MarkedAdapters.CompensatingProbeLine
public import SKUpper.MarkedAdapters.NativeEdgeTower
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import Batteries.Tactic.OpenPrivate
import FRSB.ForwardIntegralSmooth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set QuantitativePaper FourPapersCommon

namespace SKUpper.Marked

open private edgeLogWeight edgeAction edgeAction_bounded integral_weighted_derivative
  measurable_edgeLogWeight integrable_freshEdge_density integral_freshEdge_density
  rowPotential_integrable_along_edge from SKUpper.MarkedAdapters.IncidentShiftAnalysis

attribute [local irreducible] rowPotential gridPotential

def probeFieldScore {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (x : Fin m → ℝ) (i : Fin m) (u : ℝ) (w : VectorBrownianSample m) : ℝ :=
  let J := fun q => deriv (fun t => rowPotential R g q
    (rowFieldPerturbation (edgeField R a x w q) i t)) u
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * J b - Paper.parisiCDF R.μ a * J a -
      ∫ q in Ioo a b, J q ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s

set_option maxHeartbeats 750000 in
private theorem probeField_logDerivative {m : ℕ} (R : CascadeRow m)
    (hc : ∀ j, Monotone (R.clock j)) (g : Couplings m) (a b : Level)
    (x : Fin m → ℝ) (i : Fin m) (u : ℝ) (w : VectorBrownianSample m) :
    HasDerivAt (fun t => edgeLogWeight R g a b (rowFieldPerturbation x i t) w)
      (probeFieldScore R g a b x i u w) u := by
  by_cases he : a = b
  · simp [edgeLogWeight, probeFieldScore, he, hasDerivAt_const]
  let U := fun q t => rowPotential R g q (rowFieldPerturbation (edgeField R a x w q) i t)
  let ν := (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b)
  let I := fun t => ∫ q, U q t ∂ν
  let p := Paper.parisiCDF R.μ a
  let l := (R.μ : Measure Level).real (Iio b)
  have hfield : Measurable (fun q => edgeField R a x w q) :=
    (SKUpper.measurable_edgeField R (fun j => (hc j).measurable)).comp
      (f := fun q : Level => (a, x, w, q))
      (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))
  have hU (t : ℝ) : Measurable (fun q => U q t) :=
    (Marked.measurable_rowPotential R (fun j => (hc j).measurable)).comp
      (f := fun q : Level => (g, q, rowFieldPerturbation (edgeField R a x w q) i t))
      (measurable_const.prodMk (measurable_id.prodMk
        ((measurable_rowFieldPerturbation_fixed i t).comp hfield)))
  have hJ : Measurable (fun q => deriv (U q) u) :=
    (measurable_probeField_gradient R hc g i u).comp (measurable_id.prodMk hfield)
  have hi : Integrable (fun q => U q u) ν := by
    simpa only [U, ← edgeField_rowFieldPerturbation] using
      rowPotential_integrable_along_edge R hc g a (rowFieldPerturbation x i u) w ν
  have hj q t := probeField_line_bounds R hc g q (edgeField R a x w q) i t
  have hd q t : HasDerivAt (U q) (deriv (U q) t) t :=
    ((hj q t).1.differentiable (by norm_num) t).hasDerivAt
  have hI : HasDerivAt I (∫ q, deriv (U q) u ∂ν) u :=
    FRSB.hasDerivAt_integral_uniform ν (fun t q => U q t) (fun t q => deriv (U q) t) u 1
      (fun t => (hU t).aestronglyMeasurable) hi hJ.aestronglyMeasurable
      (fun t q => (hj q t).2.1) (fun t q => hd q t)
  have hL : (fun t => edgeLogWeight R g a b (rowFieldPerturbation x i t) w) =
      fun t => l * U b t - p * U a t - I t := by
    funext t
    simp only [edgeLogWeight, ite_eq_right he, U, l, p, I, ν,
      edgeField_rowFieldPerturbation, edgeField_self]
  rw [hL]
  simp only [probeFieldScore, ite_eq_right he]
  exact (((hd b u).const_mul l).sub ((hd a u).const_mul p)).sub hI

private theorem probeField_weighted_integralDerivative {m : ℕ} (R : CascadeRow m)
    (hc : ∀ j, Monotone (R.clock j)) (g : Couplings m) (a b : Level)
    (x : Fin m → ℝ) (i : Fin m) (u : ℝ) (G T : ℝ → VectorBrownianSample m → ℝ)
    (hd : ∀ t w, HasDerivAt (fun s => G s w) (T t w) t) (hm : ∀ t, Measurable (G t))
    (hG : ∀ t w, |G t w| ≤ 1) (hT : ∀ t w, |T t w| ≤ 1) :
    HasDerivAt (fun t => ∫ w, G t w ∂freshEdge R g a b (rowFieldPerturbation x i t))
      (∫ w, probeFieldScore R g a b x i u w * G u w + T u w
        ∂freshEdge R g a b (rowFieldPerturbation x i u)) u := by
  let L := fun t w => edgeLogWeight R g a b (rowFieldPerturbation x i t) w
  let S := fun t w => probeFieldScore R g a b x i t w
  obtain ⟨C, hC⟩ := edgeAction_bounded R a b
  have hS (t w) : |S t w| ≤ C := hC _ (fun q =>
    (probeField_line_bounds R hc g q (edgeField R a x w q) i t).2.1)
  simp_rw [integral_freshEdge_density R hc]
  exact integral_weighted_derivative (vectorBrownianMeasure m) L G S T C
    (fun t w => probeField_logDerivative R hc g a b x i t w) hd hS hG hT
    (fun t => (measurable_edgeLogWeight R hc g a b (rowFieldPerturbation x i t)).exp.mul (hm t))
    u (integrable_freshEdge_density R hc g a b (rowFieldPerturbation x i u))

theorem probeField_edgeMass_score_zero {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (a b : Level) (hab : a ≤ b) (x : Fin m → ℝ) (i : Fin m) (u : ℝ) :
    (∫ w, probeFieldScore R g a b x i u w ∂freshEdge R g a b (rowFieldPerturbation x i u)) = 0 := by
  have h := probeField_weighted_integralDerivative R (fun j => (hr.2.2.2 j).2.1)
    g a b x i u (fun _ _ => 1) (fun _ _ => 0) (fun t _ => hasDerivAt_const t 1)
    (fun _ => measurable_const) (by simp) (by simp)
  have hconst : (fun t => ∫ _w, (1 : ℝ) ∂freshEdge R g a b (rowFieldPerturbation x i t)) =
      fun _ => 1 := by
    funext t
    let := edgeProb R hr g a b (rowFieldPerturbation x i t) hab
    simp
  rw [hconst] at h
  simpa only [mul_one, add_zero] using h.unique (hasDerivAt_const u (1 : ℝ))

set_option maxHeartbeats 750000 in

theorem probeField_conditionalMean_derivative {m : ℕ} (R : CascadeRow m)
    (hc : ∀ j, Monotone (R.clock j)) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) (i : Fin m) (u : ℝ) :
    let U := fun w t => rowPotential R g 1 (rowFieldPerturbation (edgeField R a x w 1) i t)
    HasDerivAt (fun t => sourceConditionalMean R g a (rowFieldPerturbation x i t)
      (fun σ => Paper.spinSign (σ i)))
      (∫ w, probeFieldScore R g a 1 x i u w * deriv (U w) u + deriv (deriv (U w)) u
        ∂freshEdge R g a 1 (rowFieldPerturbation x i u)) u := by
  intro U
  let G := fun t w => deriv (U w) t
  let T := fun t w => deriv (deriv (U w)) t
  have hj w t := probeField_line_bounds R hc g 1 (edgeField R a x w 1) i t
  have hG t : Measurable (G t) :=
    (measurable_probeField_gradient R hc g i t).comp
      (measurable_const.prodMk ((measurable_edgeField_fixed R a 1).comp
        (measurable_const.prodMk measurable_id)))
  have hb (t w) : |T t w| ≤ 1 := by
    obtain ⟨_, hm, hlo, hhi⟩ := hj w t
    have hs : 0 ≤ 1 - (G t w)^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr hm)
    have hp : 0 ≤ Paper.parisiCDF R.μ (1 : Level) := measureReal_nonneg
    rw [abs_of_nonneg ((mul_nonneg hp hs).trans hlo)]
    exact hhi.trans (sub_le_self _ (sq_nonneg _))
  have heq : (fun t => sourceConditionalMean R g a (rowFieldPerturbation x i t)
      (fun σ => Paper.spinSign (σ i))) =
      (fun t => ∫ w, G t w ∂freshEdge R g a 1 (rowFieldPerturbation x i t)) := by
    funext t
    rw [IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral R hc]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun w => ?_
    change sourceConditionalMean R g 1 (edgeField R a (rowFieldPerturbation x i t) w 1)
      (fun σ => Paper.spinSign (σ i)) = G t w
    rw [edgeField_rowFieldPerturbation]
    exact (probeField_terminal_mean R g (edgeField R a x w 1) i t).symm
  rw [heq]
  exact probeField_weighted_integralDerivative R hc g a 1 x i u G T
    (fun t w => ((hj w t).1.differentiable_deriv_two t).hasDerivAt) hG
    (fun t w => (hj w t).2.1) hb

end SKUpper.Marked
