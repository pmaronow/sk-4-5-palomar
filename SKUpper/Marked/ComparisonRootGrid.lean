module
public import SKUpper.Marked.ComparisonRoot
public import SKUpper.Marked.ComparisonRootGaussian
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators

namespace SKUpper

open QuantitativePaper

theorem comparison_annealed_step {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (U V : Ω → ℝ) (m C : ℝ)
    (hm : m ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ C) (hVU : ∀ x, U x ≤ V x)
    (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (hVe : Integrable (fun x => Real.exp (V x)) P)
    (hVE : (∫ x, Real.exp (V x) ∂P) ≤ Real.exp C) :
    (if m = 0 then ∫ x, U x ∂P else
      Real.log (∫ x, Real.exp (m * U x) ∂P) / m) ≤ C := by
  by_cases hz : m = 0
  · simp only [hz, ite_true]
    by_cases hU : Integrable U P
    · have hVi : Integrable V P := hVe.mono' hV.aestronglyMeasurable <|
        Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hV0 x)]
          linarith [Real.add_one_le_exp (V x)]
      refine (integral_mono hU hVi hVU).trans (Real.exp_le_exp.mp ?_)
      exact ((convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall (fun x => Set.mem_univ (V x))) hVi hVe)).trans hVE
    · simpa only [integral_undef hU] using hC
  · have hmpos : 0 < m := lt_of_le_of_ne hm.1 (Ne.symm hz)
    rw [ite_eq_right hz]
    let E := fun x => Real.exp (m * V x)
    have hEi : Integrable E P := hVe.mono'
      ((measurable_const.mul hV).exp.aestronglyMeasurable) <|
        Filter.Eventually.of_forall fun x => by
          rw [show E x = Real.exp (m * V x) from rfl, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (by nlinarith [hm.2, hV0 x])
    let A := ∫ x, Real.exp (m * U x) ∂P
    have hA : 0 ≤ A := integral_nonneg fun _ => (Real.exp_pos _).le
    rcases hA.eq_or_lt with hA | hA
    · change Real.log A / m ≤ C
      rw [← hA, Real.log_zero, zero_div]
      exact hC
    have hAE : A ≤ ∫ x, E x ∂P :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        hEi (Filter.Eventually.of_forall fun x => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hVU x) hm.1))
    have heq : (fun x => Real.exp (V x) ^ m) = E := by
      funext x
      change Real.exp (V x) ^ m = Real.exp (m * V x)
      rw [mul_comm m, Real.exp_mul]
    have hJ := (Real.concaveOn_rpow hm.1 hm.2).le_map_integral
      (Real.continuous_rpow_const hm.1).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun x => (Real.exp_pos (V x)).le) hVe
      (by simpa only [Function.comp_def, heq] using hEi)
    change (∫ x, Real.exp (V x) ^ m ∂P) ≤ (∫ x, Real.exp (V x) ∂P) ^ m at hJ
    rw [heq] at hJ
    have hbound : A ≤ Real.exp (m*C) := by
      rw [mul_comm m C, Real.exp_mul]
      exact hAE.trans (hJ.trans (Real.rpow_le_rpow
        (integral_nonneg fun _ => (Real.exp_pos _).le) hVE hm.1))
    apply (div_le_iff₀ hmpos).mpr
    have hb := Real.log_le_log hA hbound
    rw [Real.log_exp] at hb
    simpa only [mul_comm] using hb

def rowGridLevel (a : Level) (k j : ℕ) : Level :=
  projIcc 0 1 (by norm_num) (1-(1-(a:ℝ))*(j:ℝ)/(k:ℝ))

private theorem rowGridLevel_antitone (a : Level) (k : ℕ) :
    Antitone (rowGridLevel a k) := by
  intro i j hij
  apply monotone_projIcc
  have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have h₁ : 0 ≤ 1-(a:ℝ) := sub_nonneg.mpr a.property.2
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h h₁) (Nat.cast_nonneg _)) _

private theorem rowGridLevel_zero (a : Level) (k : ℕ) : rowGridLevel a k 0 = 1 := by
  unfold rowGridLevel
  simp

private theorem rowGridLevel_self (a : Level) {k : ℕ} (hk : k ≠ 0) :
    rowGridLevel a k k = a := by
  unfold rowGridLevel
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [mul_div_cancel_right₀ _ h, sub_sub_cancel]
  exact projIcc_of_mem _ a.property

theorem gridPotential_le_rowAnnealedTail {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m) (a : Level) (k j : ℕ)
    (x : Fin m → ℝ) :
    gridPotential R g a k j x ≤ rowAnnealedTail R g (rowGridLevel a k j) x := by
  induction j generalizing x with
  | zero =>
    rw [gridPotential, rowGridLevel_zero, rowAnnealedTail]
    simp only [sub_self, Finset.sum_const_zero, zero_div, add_zero]
    have hpos : 0 < ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ) := by
      exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    exact Real.log_le_log hpos (by linarith)
  | succ j IH =>
    let l := rowGridLevel a k (j+1)
    let r := rowGridLevel a k j
    have hlr : l ≤ r := rowGridLevel_antitone a k (Nat.le_succ j)
    let U := fun w => gridPotential R g a k j (edgeField R l x w r)
    let V := fun w => rowAnnealedTail R g r (edgeField R l x w r)
    let mass := Paper.parisiCDF R.μ l
    have hV : Measurable V := by
      unfold V rowAnnealedTail
      apply Measurable.add _ measurable_const
      apply Real.measurable_log.comp
      apply measurable_const.add
      apply Finset.measurable_sum
      intro σ _
      apply Real.measurable_exp.comp
      unfold rowEnergy edgeField
      apply Measurable.add _ measurable_const
      apply Finset.measurable_sum
      intro i _
      exact (measurable_const.add ((Paper.measurable_canonicalBrownian _).comp
        (measurable_pi_apply i))).mul_const _
    have hB := rowAnnealed_brownian_tail R hc g l r hlr x
    have hstep := comparison_annealed_step (P := vectorBrownianMeasure m)
      U V mass (rowAnnealedTail R g l x)
      ⟨Paper.parisiCDF_nonneg R.μ l, Paper.parisiCDF_le_one R.μ l⟩
      (rowAnnealedTail_nonneg R hc g l x) (fun w => IH _) hV
      (fun w => rowAnnealedTail_nonneg R hc g r _) hB.1 hB.2
    simpa only [gridPotential, U, V, mass, l, r, rowGridLevel] using hstep

theorem gridPotential_root_annealed_bound {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m) (j : ℕ) :
    gridPotential R g 0 (2^j) (2^j) 0 ≤ rowAnnealedTail R g 0 0 := by
  simpa only [rowGridLevel_self 0 (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))] using
    gridPotential_le_rowAnnealedTail R hc g 0 (2^j) (2^j) 0

end SKUpper
