module
public import HeatShift
public import FRSB.BackwardHeatQuotient
public import FourPapersCommon.ScalarHeatVarianceZero

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace SKSharp.Heat.Cascade
noncomputable section

open FourPapersCommon Signed

variable {S I : Type*} {X : Type} [Fintype S] [Fintype I] [Nonempty S]
variable (d : Cascade S I X)

def oneMark (n : ℕ) (u : ℝ) (x : X) (T : Signed.Tree X n) (H : FiniteStateField S) : ℝ :=
  Signed.choose d.mass x n u T (fun U => d.value n u U H)

def twoMarks (n : ℕ) (u : ℝ) (x y : X) (T : Signed.Tree X n) (H : FiniteStateField S) : ℝ :=
  Signed.choose d.mass x n u T (fun U => d.oneMark n u y U H)

private theorem finite_twice {Z : Type} {A : SumFn Z} {B : Z → SumFn Z}
    (hA : FiniteSum A) (hB : ∀ z, FiniteSum (B z)) :
    FiniteSum (fun f => A (fun z => B z f)) := by
  induction hA with
  | point z => exact hB z
  | scale a _ ih => exact .scale a ih
  | plus _ _ ih jk => exact .plus ih jk

theorem oneMark_control (n : ℕ) (u : ℝ) (x : X) (T : Signed.Tree X n) (hu : n=0 → u=1) :
    Continuous (d.oneMark n u x T) ∧
      ∃ B ≥ 0, ∀ H, |d.oneMark n u x T H| ≤ B*Real.exp (u*d.potential n H) :=
  d.sum_control n u hu (finite_choose d.mass x n u T)

theorem twoMarks_control (n : ℕ) (u : ℝ) (x y : X) (T : Signed.Tree X n) (hu : n=0 → u=1) :
    Continuous (d.twoMarks n u x y T) ∧
      ∃ B ≥ 0, ∀ H, |d.twoMarks n u x y T H| ≤ B*Real.exp (u*d.potential n H) :=
  d.sum_control n u hu (finite_twice (finite_choose d.mass x n u T) (finite_choose d.mass y n u))

theorem shift_oneMark (n : ℕ) (u : ℝ) (x y : X) (T : Signed.Tree X n) (hu : n=0 → u=1)
    (H : FiniteStateField S) (t : ℝ) :
    HasDerivAt (fun q : ℝ => d.oneMark n u x T (H+q • d.feature y))
      (d.twoMarks n u x y T (H+t • d.feature y)) t :=
  (finite_choose d.mass x n u T).derivative _ _ t (fun U => d.shift n u U hu y H t)

theorem iteratedDeriv_shift_two (n : ℕ) (u : ℝ) (x y : X) (T : Signed.Tree X n)
    (hu : n=0 → u=1) (hxy : d.feature x = d.feature y) (H : FiniteStateField S) :
    iteratedDeriv 2 (fun q : ℝ => d.value n u T (H+q • d.feature x)) =
      fun q => d.twoMarks n u x y T (H+q • d.feature x) := by
  have h₁ : deriv (fun q : ℝ => d.value n u T (H+q • d.feature x)) =
      fun q => d.oneMark n u x T (H+q • d.feature x) :=
    funext fun q => (d.shift n u T hu x H q).deriv
  rw [show (2:ℕ)=1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h₁]
  funext q
  simpa only [hxy] using (d.shift_oneMark n u x y T hu H q).deriv

private theorem hasExpGrowth_on_line {F : FiniteStateField S → ℝ} {B : ℝ}
    (n : ℕ) (u : ℝ) (H K : FiniteStateField S)
    (h : ∀ y, |F y| ≤ B*Real.exp (u*d.potential n y)) (hB : 0 ≤ B) :
    ColeHopfFoundation.ProbabilityTheory.HasExpGrowth (fun q : ℝ => F (H+q • K)) := by
  refine ⟨B*Real.exp (u*d.potential n H),|u| * ‖K‖,by positivity,fun q => ?_⟩
  refine (h _).trans ((mul_le_mul_of_nonneg_left (exp_shift_le (d.potential_lipschitz n) u
    (H := H) (H' := H+q • K) (R := |q| * ‖K‖) (by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs])) hB).trans_eq ?_)
  rw [show |u| * (|q| * ‖K‖) = (|u| * ‖K‖)*|q| by ring]
  ring

theorem shift_heatC2 (n : ℕ) (u : ℝ) (x : X) (T : Signed.Tree X n) (hu : n=0 → u=1)
    (H : FiniteStateField S) :
    FRSB.HeatC2Datum (fun q : ℝ => d.value n u T (H+q • d.feature x)) := by
  let F := fun q : ℝ => d.value n u T (H+q • d.feature x)
  let F₁ := fun q : ℝ => d.oneMark n u x T (H+q • d.feature x)
  let F₂ := fun q : ℝ => d.twoMarks n u x x T (H+q • d.feature x)
  have h₁ : ∀ q, HasDerivAt F (F₁ q) q := fun q => d.shift n u T hu x H q
  have h₂ : ∀ q, HasDerivAt F₁ (F₂ q) q := fun q => d.shift_oneMark n u x x T hu H q
  have he₁ : deriv F = F₁ := funext fun q => (h₁ q).deriv
  have he₂ : deriv F₁ = F₂ := funext fun q => (h₂ q).deriv
  have hc₂ : Continuous F₂ := (d.twoMarks_control n u x x T hu).1.comp (by fun_prop)
  have hc₁ : ContDiff ℝ 1 F₁ := contDiff_one_iff_deriv.mpr
    ⟨fun q => (h₂ q).differentiableAt,he₂.symm ▸ hc₂⟩
  refine ⟨?_,fun j hj => ?_⟩
  · change ContDiff ℝ 2 F
    rw [show (2 : ℕ∞ω) = 1+1 from rfl,contDiff_succ_iff_deriv]
    exact ⟨fun q => (h₁ q).differentiableAt,by norm_num,he₁.symm ▸ hc₁⟩
  · have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    change ColeHopfFoundation.ProbabilityTheory.HasExpGrowth (iteratedDeriv j F)
    rcases cases with rfl | rfl | rfl
    · rw [iteratedDeriv_zero]
      exact d.hasExpGrowth_on_line n u H _ (d.value_control n u T hu).2 (d.bound_nonneg n T)
    · rw [iteratedDeriv_one,he₁]
      obtain ⟨_,B,hB,h⟩ := d.oneMark_control n u x T hu
      exact d.hasExpGrowth_on_line n u H _ h hB
    · rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,he₁,he₂]
      obtain ⟨_,B,hB,h⟩ := d.twoMarks_control n u x x T hu
      exact d.hasExpGrowth_on_line n u H _ h hB

theorem scalar_heat (n : ℕ) (u : ℝ) (x y : X) (T : Signed.Tree X n) (hu : n=0 → u=1)
    (hxy : d.feature x = d.feature y) (H : FiniteStateField S) {v : ℝ} (hv : 0 < v) :
    HasDerivAt
      (fun w : ℝ => ∫ z, d.value n u T (H+z • d.feature x) ∂gaussianReal 0 w.toNNReal)
      ((1/2:ℝ) * ∫ z, d.twoMarks n u x y T (H+z • d.feature x) ∂gaussianReal 0 v.toNNReal) v := by
  have hd := FRSB.hasDerivAt_gaussianHeatFlow_variance (d.shift_heatC2 n u x T hu H) hv 0
  rw [d.iteratedDeriv_shift_two n u x y T hu hxy H] at hd
  simpa only [FRSB.gaussianHeatFlow, zero_add] using hd

theorem scalar_heat_zero (n : ℕ) (u : ℝ) (x y : X) (T : Signed.Tree X n) (hu : n=0 → u=1)
    (hxy : d.feature x = d.feature y) (H : FiniteStateField S) :
    HasDerivWithinAt
      (fun w : ℝ => ∫ z, d.value n u T (H+z • d.feature x) ∂gaussianReal 0 w.toNNReal)
      ((1/2:ℝ) * d.twoMarks n u x y T H) (Set.Ici 0) 0 := by
  have hd := hasDerivWithinAt_gaussianHeatFlow_variance_zero (d.shift_heatC2 n u x T hu H) 0
  rw [d.iteratedDeriv_shift_two n u x y T hu hxy H] at hd
  simpa only [FRSB.gaussianHeatFlow, zero_add, zero_smul, add_zero] using hd

end
end SKSharp.Heat.Cascade
