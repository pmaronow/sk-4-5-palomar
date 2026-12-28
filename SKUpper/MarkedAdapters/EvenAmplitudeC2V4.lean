module
public import FourPapersCommon.ClosedSecondOrderUniformLimit
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace SKUpper.Marked

theorem radialC1_of_localEvenC2V4 (f A : ℝ → ℝ) (r : ℝ) (hr : 1 < r)
    (hA : ContDiffOn ℝ 2 A (Ioo (-r) r))
    (he : ∀ u ∈ Ioo (-r) r, A (-u) = A u)
    (hEq : EqOn f (fun u => A (Real.sqrt u)) (Icc 0 1)) :
    ∃ D : ℝ → ℝ, ContinuousOn D (Icc 0 1) ∧
      (∀ x ∈ Icc 0 1, HasDerivWithinAt f (D x) (Icc 0 1) x) ∧
      D 0 = deriv (deriv A) 0 / 2 ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (D x) x := by
  have hsub : Icc (0:ℝ) 1 ⊆ Ioo (-r) r := by
    intro x hx
    exact ⟨by linarith [hx.1],lt_of_le_of_lt hx.2 hr⟩
  have hsqrt (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : Real.sqrt x ∈ Icc (0:ℝ) 1 :=
    ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr hx.2⟩
  have hAz : 0 ∈ Ioo (-r) r := hsub ⟨le_rfl,zero_le_one⟩
  have hAe : (fun x => A (-x)) =ᶠ[𝓝 0] A := by
    filter_upwards [isOpen_Ioo.mem_nhds hAz] with x hx
    exact he x hx
  have hA'z : deriv A 0 = 0 := by
    have hh := hAe.deriv_eq
    rw [deriv_comp_neg,neg_zero] at hh
    linarith
  let Q := Function.update (fun t => deriv A t / t) 0 (deriv (deriv A) 0)
  have hDerivative : ContDiffOn ℝ 1 (deriv A) (Ioo (-r) r) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hA).2.2
  have hQ0 : ContinuousAt Q 0 := by
    have h := ((hDerivative.contDiffAt (isOpen_Ioo.mem_nhds hAz)).differentiableAt
      (by norm_num)).hasDerivAt.continuousAt_div
    simpa only [Q,hA'z,sub_zero] using h
  have hQ : ContinuousOn Q (Icc 0 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    by_cases h : t = 0
    · simpa only [h] using hQ0
    · have hD := (hDerivative.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (hsub ht))).div
        continuousAt_id h
      apply hD.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds h] with x hx
      simp [Q,hx]
  let D := fun x => Q (Real.sqrt x) / 2
  have hD : ContinuousOn D (Icc 0 1) :=
    (hQ.comp Real.continuous_sqrt.continuousOn hsqrt).div_const 2
  have hD0 : D 0 = deriv (deriv A) 0 / 2 := by simp [D,Q]
  have hcont : ContinuousOn f (Icc 0 1) :=
    ((hA.continuousOn.mono hsub).comp Real.continuous_sqrt.continuousOn hsqrt).congr hEq
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (D x) x := by
    have hpos := Real.sqrt_pos_of_pos hx.1
    have hArg := hsub (hsqrt x (Ioo_subset_Icc_self hx))
    have hA' := ((hA.contDiffAt (isOpen_Ioo.mem_nhds hArg)).differentiableAt (by norm_num)).hasDerivAt
    have h := hA'.comp x (Real.hasDerivAt_sqrt hx.1.ne')
    have hEqNear : f =ᶠ[𝓝 x] (fun u => A (Real.sqrt u)) := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
      exact hEq hy
    have hSlope : D x = deriv A (Real.sqrt x) * (1 / (2 * Real.sqrt x)) := by
      simp [D,Q,hpos.ne']
      ring
    rw [hSlope]
    exact h.congr_of_eventuallyEq hEqNear
  exact ⟨D,hD,FourPapersCommon.hasDerivWithinAt_Icc_of_continuous_derivative f D hcont hD hd,hD0,hd⟩

end SKUpper.Marked
