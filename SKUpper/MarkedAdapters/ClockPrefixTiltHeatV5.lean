module
public import SKUpper.MarkedAdapters.ClockPrefixHessianV5
public import SKUpper.MarkedAdapters.CompensatingProbeLine
public import FourPapersCommon.ScalarHeatVarianceZero

@[expose] public section
noncomputable section
open Set MeasureTheory FRSB QuantitativePaper FourPapersCommon
open scoped ContDiff

namespace SKUpper.Marked.ClockRetained

private theorem tilted_derivatives
    (U : ℝ → ℝ) (hu : ContDiff ℝ 2 U) (c t : ℝ) :
    let W := fun u => Real.exp (c * U u)
    HasDerivAt W (W t * (c * deriv U t)) t ∧
    HasDerivAt (deriv W) (W t * ((c * deriv U t)^2 + c * deriv (deriv U) t)) t := by
  let W := fun u => Real.exp (c * U u)
  have hw (u : ℝ) : HasDerivAt W (W u * (c * deriv U u)) u :=
    (((hu.differentiable (by norm_num) u).hasDerivAt).const_mul c).exp
  refine ⟨hw t,?_⟩
  have hu' : ContDiff ℝ 1 (deriv U) := hu.deriv'
  rw [show deriv W = _ from funext fun u => (hw u).deriv]
  convert (hw t).mul (((hu'.differentiable_one t).hasDerivAt).const_mul c) using 1
  ring

theorem nativeProbeTilt_heatC2V5 {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (q : Level) (x : Fin m → ℝ) (i : Fin m) (c : ℝ) :
    HeatC2Datum (fun t => Real.exp (c * rowPotential R g q (rowFieldPerturbation x i t))) := by
  let U := fun t => rowPotential R g q (rowFieldPerturbation x i t)
  let W := fun t => Real.exp (c * U t)
  have h (t : ℝ) := probeField_line_bounds R (fun j => (hr.2.2.2 j).2.1) g q x i t
  have hu : ContDiff ℝ 2 U := (h 0).1
  have h₁ (t : ℝ) : |deriv U t| ≤ 1 := (h t).2.1
  have h₂ (t : ℝ) : |deriv (deriv U) t| ≤ 1 := by
    have hv : 0 ≤ 1 - (deriv U t)^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (h₁ t))
    have hn := (mul_nonneg (Paper.parisiCDF_nonneg R.μ q) hv).trans (h t).2.2.1
    rw [abs_of_nonneg hn]
    exact (h t).2.2.2.trans (sub_le_self _ (sq_nonneg _))
  have hL : LipschitzWith 1 U := by
    apply lipschitzWith_of_nnnorm_deriv_le (hu.differentiable (by norm_num))
    intro t
    exact NNReal.coe_le_coe.mp (by simpa only [coe_nnnorm,Real.norm_eq_abs,NNReal.coe_one] using h₁ t)
  have hval (t : ℝ) : |W t| ≤ W 0 * Real.exp (|c| * |t|) := by
    have hΔ : |U t - U 0| ≤ |t| := by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul,sub_zero] using hL.dist_le_mul t 0
    rw [abs_of_pos (Real.exp_pos _),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      c * U t = c * U 0 + c * (U t-U 0) := by ring
      _ ≤ c * U 0 + |c| * |t| := by
        exact add_le_add le_rfl ((le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg c)))
  refine ⟨(contDiff_const.mul hu).exp,?_⟩
  intro j hj
  rcases j with _ | j
  · exact ⟨W 0,|c|,abs_nonneg _,by simpa only [iteratedDeriv_zero] using hval⟩
  rcases j with _ | j
  · refine ⟨W 0 * |c|,|c|,abs_nonneg _,fun t => ?_⟩
    rw [iteratedDeriv_one, (tilted_derivatives U hu c t).1.deriv, abs_mul, abs_mul]
    have hb := mul_le_mul_of_nonneg_left (h₁ t) (abs_nonneg c)
    calc
      _ ≤ (W 0 * Real.exp (|c| * |t|)) * |c| :=
        mul_le_mul (hval t) (by simpa only [mul_one] using hb) (by positivity) (by positivity)
      _ = _ := by ring
  have hj : j = 0 := by omega
  subst j
  refine ⟨W 0 * (|c|^2+|c|), |c|, abs_nonneg _, fun t => ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, (tilted_derivatives U hu c t).2.deriv, abs_mul]
  have hs : |(c * deriv U t)^2 + c * deriv (deriv U) t| ≤ |c|^2 + |c| := by
    apply (abs_add_le _ _).trans
    rw [abs_pow,abs_mul,abs_mul]
    have hBound : |c| * |deriv U t| ≤ |c| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (h₁ t) (abs_nonneg c)
    exact add_le_add (pow_le_pow_left₀ (by positivity) hBound 2)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (h₂ t) (abs_nonneg c))
  calc
    _ ≤ (W 0 * Real.exp (|c| * |t|)) * (|c|^2+|c|) :=
      mul_le_mul (hval t) hs (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem nativeClockPrefixTilt_variance_zeroV5 (D : Trial) (color : Fin 2)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R) (g : Couplings ((D.N-1)+2))
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (d : ℕ)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (x : Fin ((D.N-1)+2) → ℝ) (c : ℝ) :
    let U := fun t => rowPotential R g (q d) (rowFieldPerturbation x (probeSite D color) t)
    let W := fun t => Real.exp (c * U t)
    let a := fun j => Paper.parisiCDF R.μ (q (j+1))
    let m := nativePrefixProbePairV5 D color R g (q d)
    HasDerivWithinAt (fun v => gaussianHeatFlow W v 0)
      ((1/2:ℝ) * W 0 * c * (1 - (1-a 0) * m (q 0) x -
        ∑ p ∈ Finset.range d, (a p-a (p+1)) * m (q (p+1)) x + (c-a d) * m (q d) x))
      (Ici (0:ℝ)) 0 := by
  intro U W a m
  have hu : ContDiff ℝ 2 U := (probeField_line_bounds R (fun j => (hr.2.2.2 j).2.1)
    g (q d) x (probeSite D color) 0).1
  have hd := hasDerivWithinAt_gaussianHeatFlow_variance_zero
    (nativeProbeTilt_heatC2V5 R hr g (q d) x (probeSite D color) c) 0
  apply hd.congr_deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,(tilted_derivatives U hu c 0).2.deriv]
  have hcurv := finiteClockPrefix_hessianV5 D color R hr g q h0 hq d hMass x c
  change deriv (deriv U) 0 + c * (deriv U 0)^2 = _ at hcurv
  rw [show (c * deriv U 0)^2 + c * deriv (deriv U) 0 =
    c * (deriv (deriv U) 0 + c * (deriv U 0)^2) by ring, hcurv]
  ring

end SKUpper.Marked.ClockRetained
