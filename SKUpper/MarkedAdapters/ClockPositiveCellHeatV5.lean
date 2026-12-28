module
public import SKUpper.MarkedAdapters.ClockPrefixTiltHeatV5
import all SKUpper.MarkedAdapters.ClockPrefixTiltHeatV5
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FRSB QuantitativePaper FourPapersCommon
open scoped ContDiff

namespace SKUpper.Marked.ClockRetained

open private tilted_derivatives from SKUpper.MarkedAdapters.ClockPrefixTiltHeatV5

private theorem probeShift_add {m : ℕ} (x : Fin m → ℝ) (i : Fin m) (t u : ℝ) :
    rowFieldPerturbation (rowFieldPerturbation x i t) i u = rowFieldPerturbation x i (t+u) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [rowFieldPerturbation,add_assoc]
  · simp [rowFieldPerturbation,h]

def clockPrefixPairChargeV5 (D : Trial) (color : Fin 2) (R : CascadeRow ((D.N-1)+2))
    (g : Couplings ((D.N-1)+2)) (q : ℕ → Level) (d : ℕ) (c : ℝ)
    (x : Fin ((D.N-1)+2) → ℝ) : ℝ :=
  let a := fun j => Paper.parisiCDF R.μ (q (j+1))
  let m := nativePrefixProbePairV5 D color R g (q d)
  1 - (1-a 0) * m (q 0) x -
    ∑ p ∈ Finset.range d, (a p-a (p+1)) * m (q (p+1)) x + (c-a d) * m (q d) x

theorem nativeClockPrefixTilt_varianceV5 (D : Trial) (color : Fin 2)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R) (g : Couplings ((D.N-1)+2))
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (d : ℕ)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (x : Fin ((D.N-1)+2) → ℝ) (c v : ℝ) (hv : 0 ≤ v) :
    let y := fun t => rowFieldPerturbation x (probeSite D color) t
    let W := fun t => Real.exp (c * rowPotential R g (q d) (y t))
    let P := fun t => W t * c * clockPrefixPairChargeV5 D color R g q d c (y t)
    HasDerivWithinAt (fun u => gaussianHeatFlow W u 0)
      ((1/2 : ℝ) * gaussianHeatFlow P v 0) (Ici (0:ℝ)) v := by
  intro y W P
  let U := fun t => rowPotential R g (q d) (y t)
  have hu : ContDiff ℝ 2 U := (probeField_line_bounds R (fun j => (hr.2.2.2 j).2.1)
    g (q d) x (probeSite D color) 0).1
  have hheat : HeatC2Datum W := nativeProbeTilt_heatC2V5 R hr g (q d) x (probeSite D color) c
  have hJet : iteratedDeriv 2 W = P := by
    funext t
    let Ut := fun u => rowPotential R g (q d) (rowFieldPerturbation (y t) (probeSite D color) u)
    have hShift : Ut = (fun u => U (t+u)) := funext fun u => by
      change rowPotential R g (q d) (rowFieldPerturbation (y t) (probeSite D color) u) = _
      rw [show rowFieldPerturbation (y t) (probeSite D color) u = y (t+u) from
        probeShift_add x (probeSite D color) t u]
    have hd₁ : deriv Ut 0 = deriv U t := by
      simp only [hShift,deriv_comp_const_add,add_zero]
    have hd₂ : deriv (deriv Ut) 0 = deriv (deriv U) t := by
      have hh := congrFun (iteratedDeriv_comp_const_add (n:=2) (f:=U) (s:=t)) 0
      simpa only [hShift,Function.comp_apply,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero,add_zero] using hh
    have hc := finiteClockPrefix_hessianV5 D color R hr g q h0 hq d hMass (y t) c
    change deriv (deriv Ut) 0 + c * (deriv Ut 0)^2 = clockPrefixPairChargeV5 D color R g q d c (y t) at hc
    rw [hd₁,hd₂] at hc
    rw [iteratedDeriv_succ,iteratedDeriv_one,(tilted_derivatives U hu c t).2.deriv]
    change W t * ((c * deriv U t)^2 + c * deriv (deriv U) t) = P t
    rw [show (c * deriv U t)^2 + c * deriv (deriv U) t =
      c * (deriv (deriv U) t + c * (deriv U t)^2) by ring,hc]
    dsimp [P]
    ring
  rw [← hJet]
  rcases hv.eq_or_lt with hv | hv
  · subst v
    simpa only [gaussianHeatFlow_zero] using hasDerivWithinAt_gaussianHeatFlow_variance_zero hheat 0
  · exact (hasDerivAt_gaussianHeatFlow_variance hheat hv 0).hasDerivWithinAt

end SKUpper.Marked.ClockRetained
