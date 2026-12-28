module
public import SKUpper.MarkedAdapters.CompensatingFieldHeatV3
public import SKUpper.Marked.Potential
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open MeasureTheory Set QuantitativePaper FourPapersCommon
open scoped BigOperators

namespace SKUpper.Marked

open SpinGlass.AT
open private energyPotential energyPotential_derivatives energyPotential_binary_bounds
  rowPotential_eq_energyPotential logPartition_energy terminalMean_eq_differential
  measurable_parameter_deriv from SKUpper.MarkedAdapters.IncidentShiftAnalysis

private theorem rowEnergy_fieldShift {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (i : Fin m) (u : ℝ) (σ : Configuration m) :
    rowEnergy R g (rowFieldPerturbation x i u) σ =
      rowEnergy R g x σ + u * Paper.spinSign (σ i) := by
  classical
  have h (j : Fin m) :
      rowFieldPerturbation x i u j * Paper.spinSign (σ j) =
        x j * Paper.spinSign (σ j) + if j = i then u * Paper.spinSign (σ i) else 0 := by
    by_cases hj : j = i
    · subst j
      simp [rowFieldPerturbation, add_mul]
    · simp [rowFieldPerturbation, hj]
  simp only [rowEnergy, h, Finset.sum_add_distrib]
  simp
  ring

theorem edgeField_rowFieldPerturbation {m : ℕ} (R : CascadeRow m) (a b : Level)
    (x : Fin m → ℝ) (i : Fin m) (u : ℝ) (w : VectorBrownianSample m) :
    edgeField R a (rowFieldPerturbation x i u) w b =
      rowFieldPerturbation (edgeField R a x w b) i u := by
  funext j
  by_cases h : j = i
  · subst j
    simp [edgeField, rowFieldPerturbation]
    ring
  · simp [edgeField, rowFieldPerturbation, h]

theorem measurable_rowFieldPerturbation_fixed {m : ℕ} (i : Fin m) (u : ℝ) :
    Measurable (fun x => rowFieldPerturbation x i u) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i
  · subst j
    simpa [rowFieldPerturbation] using
      (measurable_pi_apply i : Measurable (fun x : Fin m → ℝ => x i)).add_const u
  · simpa [rowFieldPerturbation, h] using
      (measurable_pi_apply j : Measurable (fun x : Fin m → ℝ => x j))

theorem probeField_line_bounds {m : ℕ} (R : CascadeRow m) (hc : ∀ j, Monotone (R.clock j))
    (g : Couplings m) (q : Level) (y : Fin m → ℝ) (i : Fin m) (u : ℝ) :
    let U := fun t => rowPotential R g q (rowFieldPerturbation y i t)
    ContDiff ℝ 2 U ∧ |deriv U u| ≤ 1 ∧
      Paper.parisiCDF R.μ q * (1 - (deriv U u)^2) ≤ deriv (deriv U) u ∧
      deriv (deriv U) u ≤ 1 - (deriv U u)^2 := by
  intro U
  let v := WithLp.toLp 2 (fun σ : Configuration m => Paper.spinSign (σ i))
  let H := WithLp.toLp 2 (rowEnergy R g y)
  let F := energyPotential R q
  have hF := (energyPotential_derivatives R hc q).1
  have hf : U = fun t : ℝ => F (H + t • v) := by
    funext t
    rw [show U t = _ from rowPotential_eq_energyPotential R g q (rowFieldPerturbation y i t)]
    change F _ = F _
    congr 1
    ext σ
    exact rowEnergy_fieldShift R g y i t σ
  have hshift (t : ℝ) : HasDerivAt (fun r : ℝ => H + r • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add H
  have hD (t : ℝ) : HasDerivAt U (fderiv ℝ F (H + t • v) v) t := by
    rw [hf]
    exact (hF.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hshift t)
  have h' := (hF.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have hD₂ : HasDerivAt (deriv U) (fderiv ℝ (fderiv ℝ F) (H + u • v) v v) u := by
    rw [show deriv U = _ from funext fun t => (hD t).deriv]
    simpa only [Function.comp_apply, map_zero, add_zero] using
      (((h' _).hasFDerivAt.comp_hasDerivAt u (hshift u)).clm_apply
      (hasDerivAt_const (x := u) v))
  have hv (σ : Configuration m) : v σ * v σ = 1 := by
    change Paper.spinSign (σ i) * Paper.spinSign (σ i) = 1
    rw [← pow_two, Paper.spinSign_sq]
  obtain ⟨hm, hlo, hhi⟩ := energyPotential_binary_bounds R hc q (H + u • v) v hv
  refine ⟨by rw [hf]; exact hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const)), ?_⟩
  rw [(hD u).deriv, hD₂.deriv]
  exact ⟨hm, hlo, hhi⟩

theorem probeField_terminal_mean {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (y : Fin m → ℝ) (i : Fin m) (u : ℝ) :
    deriv (fun t => rowPotential R g 1 (rowFieldPerturbation y i t)) u =
      sourceConditionalMean R g 1 (rowFieldPerturbation y i u) (fun σ => Paper.spinSign (σ i)) := by
  let G := gtStateLogPartition (fun _ : Configuration m => 0)
  let H := WithLp.toLp 2 (rowEnergy R g y)
  let v := WithLp.toLp 2 (fun σ : Configuration m => Paper.spinSign (σ i))
  have hH (t : ℝ) : WithLp.toLp 2 (rowEnergy R g (rowFieldPerturbation y i t)) = H + t • v := by
    ext σ
    exact rowEnergy_fieldShift R g y i t σ
  have hU : (fun t => rowPotential R g 1 (rowFieldPerturbation y i t)) = fun t => G (H + t • v) :=
    funext fun t => (logPartition_energy R g _).symm.trans (congrArg G (hH t))
  have hline : HasDerivAt (fun t : ℝ => H + t • v) v u := by
    simpa using ((hasDerivAt_id u).smul_const v).const_add H
  rw [hU, terminalMean_eq_differential, hH]
  exact (((contDiff_gtStateLogPartition _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    u hline).deriv

theorem measurable_probeField_gradient {m : ℕ} (R : CascadeRow m)
    (hc : ∀ j, Monotone (R.clock j)) (g : Couplings m) (i : Fin m) (u : ℝ) :
    Measurable (fun z : Level × (Fin m → ℝ) => deriv
      (fun t => rowPotential R g z.1 (rowFieldPerturbation z.2 i t)) u) := by
  let U (t : ℝ) (z : Level × (Fin m → ℝ)) := rowPotential R g z.1 (rowFieldPerturbation z.2 i t)
  have hm (t : ℝ) : Measurable (U t) :=
    (Marked.measurable_rowPotential R (fun j => (hc j).measurable)).comp
      (measurable_const.prodMk (measurable_fst.prodMk
        ((measurable_rowFieldPerturbation_fixed i t).comp measurable_snd)))
  exact measurable_parameter_deriv U hm u (fun z =>
    (probeField_line_bounds R hc g z.1 z.2 i u).1.differentiable (by norm_num) u)

end SKUpper.Marked
