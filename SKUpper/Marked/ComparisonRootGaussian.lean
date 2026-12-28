module
public import SKUpper.Definitions.Tree
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SKUpper

open QuantitativePaper

private theorem comparison_spinSign_sq (s : Bool) : Paper.spinSign s ^ 2 = 1 := by
  cases s <;> norm_num [Paper.spinSign]

def rowAnnealedTail {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) : ℝ :=
  Real.log (1 + ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)) +
    (∑ i : Fin m, (R.clock i 1 - R.clock i a))/2

theorem rowAnnealedTail_nonneg {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    0 ≤ rowAnnealedTail R g a x := by
  unfold rowAnnealedTail
  have hsum : 0 ≤ ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hclock : 0 ≤ ∑ i : Fin m, (R.clock i 1 - R.clock i a) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hc i a.property.2)
  exact add_nonneg (Real.log_nonneg (by linarith)) (by positivity)

theorem exp_rowAnnealedTail {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) :
    Real.exp (rowAnnealedTail R g a x) =
      (1 + ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)) *
        Real.exp ((∑ i : Fin m, (R.clock i 1 - R.clock i a))/2) := by
  rw [rowAnnealedTail, Real.exp_add, Real.exp_log]
  have hsum : 0 ≤ ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  linarith

private theorem rowEnergy_edgeField {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) (σ : Configuration m) :
    rowEnergy R g (edgeField R a x w b) σ = rowEnergy R g x σ +
      ∑ i : Fin m, Paper.spinSign (σ i) *
        Paper.canonicalBrownian (R.clock i b - R.clock i a).toNNReal (w i) := by
  rw [rowEnergy, rowEnergy]
  simp only [edgeField, add_mul, Finset.sum_add_distrib]
  simp only [mul_comm (Paper.canonicalBrownian _ _) (Paper.spinSign _)]
  ring

theorem rowAnnealed_brownian_energy {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m) (a b : Level) (hab : a ≤ b)
    (x : Fin m → ℝ) (σ : Configuration m) :
    Integrable (fun w => Real.exp (rowEnergy R g (edgeField R a x w b) σ))
      (vectorBrownianMeasure m) ∧
    (∫ w, Real.exp (rowEnergy R g (edgeField R a x w b) σ) ∂vectorBrownianMeasure m) =
      Real.exp (rowEnergy R g x σ) *
        Real.exp ((∑ i : Fin m, (R.clock i b - R.clock i a))/2) := by
  let v := fun i : Fin m => (R.clock i b - R.clock i a).toNNReal
  let F := fun (i : Fin m) (w : Paper.BrownianSample) =>
    Real.exp (Paper.spinSign (σ i) * Paper.canonicalBrownian (v i) w)
  have hLaw (i : Fin m) :
      HasLaw (Paper.canonicalBrownian (v i)) (gaussianReal 0 (v i)) Paper.canonicalBrownianMeasure :=
    Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval (v i)
  have hF (i : Fin m) : Integrable (F i) Paper.canonicalBrownianMeasure := by
    simpa only [F, Function.comp_def] using (hLaw i).integrable_comp
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v i) (Paper.spinSign (σ i)))
  have hMGF (i : Fin m) : (∫ w, F i w ∂Paper.canonicalBrownianMeasure) =
      Real.exp ((R.clock i b - R.clock i a)/2) := by
    have h := mgf_gaussianReal (hLaw i) (Paper.spinSign (σ i))
    simpa only [F, mgf, zero_mul, zero_add, comparison_spinSign_sq, mul_one, v,
      Real.coe_toNNReal _ (sub_nonneg.mpr (hc i hab))] using h
  have heq (w : VectorBrownianSample m) :
      Real.exp (rowEnergy R g (edgeField R a x w b) σ) =
        Real.exp (rowEnergy R g x σ) * ∏ i, F i (w i) := by
    rw [rowEnergy_edgeField, Real.exp_add, Real.exp_sum]
  refine ⟨?_, ?_⟩
  · simp_rw [heq]
    exact (Integrable.fintype_prod hF).const_mul _
  · simp_rw [heq]
    rw [integral_const_mul, vectorBrownianMeasure, integral_fintype_prod_eq_prod F]
    simp_rw [hMGF, ← Real.exp_sum, Finset.sum_div]

theorem rowAnnealed_brownian_tail {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m) (a b : Level) (hab : a ≤ b)
    (x : Fin m → ℝ) :
    Integrable (fun w => Real.exp (rowAnnealedTail R g b (edgeField R a x w b)))
      (vectorBrownianMeasure m) ∧
    (∫ w, Real.exp (rowAnnealedTail R g b (edgeField R a x w b)) ∂vectorBrownianMeasure m) ≤
      Real.exp (rowAnnealedTail R g a x) := by
  simp_rw [exp_rowAnnealedTail]
  have hsum : Integrable (fun w => ∑ σ : Configuration m,
      Real.exp (rowEnergy R g (edgeField R a x w b) σ)) (vectorBrownianMeasure m) :=
    integrable_finsetSum _ fun σ _ => (rowAnnealed_brownian_energy R hc g a b hab x σ).1
  refine ⟨((integrable_const 1).add hsum).mul_const _, ?_⟩
  rw [integral_mul_const, integral_add (integrable_const 1) hsum, integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_finsetSum]
  · simp_rw [(rowAnnealed_brownian_energy R hc g a b hab x _).2]
    rw [← Finset.sum_mul]
    have hcb : (∑ i : Fin m, (R.clock i b - R.clock i a))/2 +
        (∑ i : Fin m, (R.clock i 1 - R.clock i b))/2 =
        (∑ i : Fin m, (R.clock i 1 - R.clock i a))/2 := by
      simp only [Finset.sum_sub_distrib]
      ring
    have h1 : 1 ≤ Real.exp ((∑ i : Fin m, (R.clock i b - R.clock i a))/2) := by
      apply Real.one_le_exp_iff.mpr
      exact div_nonneg (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hc i hab)) (by norm_num)
    calc
      _ ≤ ((∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)) *
          Real.exp ((∑ i : Fin m, (R.clock i b - R.clock i a))/2) +
          Real.exp ((∑ i : Fin m, (R.clock i b - R.clock i a))/2)) * _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith
      _ = _ := by
        rw [← hcb, Real.exp_add]
        ring
  · exact fun σ _ => (rowAnnealed_brownian_energy R hc g a b hab x σ).1

private theorem rowAnnealed_root_energy_integrable {m : ℕ} (R : CascadeRow m)
    (σ : Configuration m) :
    Integrable (fun g => Real.exp (rowEnergy R g 0 σ)) (couplingLaw m) := by
  let c := fun e : Edge m => Real.sqrt (R.bondVar e) *
    Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)
  let d := ∑ e : Edge m, R.bondShift e * Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)
  have hEq (g : Couplings m) : rowEnergy R g 0 σ = d + ∑ e : Edge m, c e * g e := by
    unfold rowEnergy d c
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_mul,
      Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring
  simp_rw [hEq, Real.exp_add, Real.exp_sum]
  exact (Integrable.fintype_prod (fun e : Edge m =>
    integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (c e))).const_mul _

theorem rowAnnealed_root_integrable {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (hs : R.s ≤ 1) :
    Integrable (fun g => Real.exp (R.s * rowAnnealedTail R g 0 0)) (couplingLaw m) := by
  have hdom : Integrable (fun g => Real.exp (rowAnnealedTail R g 0 0)) (couplingLaw m) := by
    simp_rw [exp_rowAnnealedTail]
    exact ((integrable_const 1).add
      (integrable_finsetSum _ (fun σ _ => rowAnnealed_root_energy_integrable R σ))).mul_const _
  have hm : Measurable (fun g => rowAnnealedTail R g 0 0) := by
    unfold rowAnnealedTail rowEnergy
    fun_prop
  apply hdom.mono' ((measurable_const.mul hm).exp.aestronglyMeasurable)
  refine Filter.Eventually.of_forall ?_
  intro g
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by
    simpa only [Pi.mul_apply, one_mul] using mul_le_mul_of_nonneg_right hs (rowAnnealedTail_nonneg R hc g 0 0))

end SKUpper
