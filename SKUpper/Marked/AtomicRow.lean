module
public import SKUpper.Marked.PairedLaw
public import SKUpper.Marked.Clocks

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace SKUpper.Marked
open QuantitativePaper

def annealedLog {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level) (x : Fin m → ℝ) :=
  Real.log (∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)) +
    (∑ i, (R.clock i 1 - R.clock i a)) / 2

private theorem exp_annealedLog {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (x : Fin m → ℝ) : Real.exp (annealedLog R g a x) =
    (∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)) *
    Real.exp ((∑ i, (R.clock i 1 - R.clock i a)) / 2) := by
  rw [annealedLog, Real.exp_add, Real.exp_log]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem annealed_step {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i))
    (g : Couplings m) (a b : Level) (hab : a ≤ b) (x : Fin m → ℝ) :
    Integrable (fun w => Real.exp (annealedLog R g b (edgeField R a x w b))) (vectorBrownianMeasure m) ∧
    (∫ w, Real.exp (annealedLog R g b (edgeField R a x w b)) ∂vectorBrownianMeasure m) =
    Real.exp (annealedLog R g a x) := by
  simp_rw [exp_annealedLog]
  have h := fun σ => rowAnnealed_brownian_energy R hc g a b hab x σ
  refine ⟨(integrable_finsetSum _ (fun σ _ => (h σ).1)).mul_const _, ?_⟩
  rw [integral_mul_const, integral_finsetSum _ (fun σ _ => (h σ).1)]
  simp_rw [(h _).2]
  rw [← Finset.sum_mul, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Finset.sum_sub_distrib]
  ring

private theorem cdf_root {m : ℕ} {R : CascadeRow m} (hd : (R.μ : Measure Level) = Measure.dirac 0)
    (q : Level) : Paper.parisiCDF R.μ q = 1 := by
  rw [Paper.parisiCDF, hd, Measure.dirac_apply_of_mem]
  · rfl
  · exact q.2.1

private theorem grid_order (a : Level) (k : ℕ) : Antitone (rowGridLevel a k) := by
  intro i j hij
  apply monotone_projIcc zero_le_one
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  exact sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (sub_nonneg.mpr a.2.2)) (Nat.cast_nonneg k)) _

theorem gridPotential_rootAtom {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i))
    (hd : (R.μ : Measure Level) = Measure.dirac 0) (g : Couplings m) (a : Level) (k j : ℕ)
    (x : Fin m → ℝ) : gridPotential R g a k j x = annealedLog R g (rowGridLevel a k j) x := by
  induction j generalizing x with
  | zero => simp [gridPotential, annealedLog, rowGridLevel]
  | succ j ih =>
    let l := rowGridLevel a k (j+1)
    let r := rowGridLevel a k j
    have e := (annealed_step R hc g l r (grid_order a k (Nat.le_succ j)) x).2
    change (if Paper.parisiCDF R.μ l = 0 then _ else Real.log (∫ w, Real.exp
      (Paper.parisiCDF R.μ l * gridPotential R g a k j (edgeField R l x w r)) ∂vectorBrownianMeasure m) /
        Paper.parisiCDF R.μ l) = annealedLog R g l x
    simp only [cdf_root hd l, one_ne_zero, ite_false, one_mul, div_one, ih]
    exact (congrArg Real.log e).trans (Real.log_exp _)

theorem rowPotential_rootAtom {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i))
    (hd : (R.μ : Measure Level) = Measure.dirac 0) (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    rowPotential R g a x = annealedLog R g a x := by
  have step (j : ℕ) : gridPotential R g a (2^j) (2^j) x = annealedLog R g a x := by
    rw [gridPotential_rootAtom R hc hd, rowGridLevel]
    have hk : ((2^j : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_right₀ _ hk, sub_sub_cancel, projIcc_of_mem _ a.property]
  unfold rowPotential
  simp_rw [step]
  exact tendsto_const_nhds.limUnder_eq

private theorem free_le {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) :
    QuantitativeFollowup.parisiFreeMeasure R.μ R.s ≤ (R.μ : Measure Level) := by
  rw [← QuantitativeFollowup.root_add_parisiFreeMeasure R.μ R.s ⟨hr.1.1.le,hr.1.2.le⟩ hr.2.1]
  intro S
  rw [Measure.add_apply]
  exact le_add_self

theorem freshEdge_rootAtom {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (hd : (R.μ : Measure Level) = Measure.dirac 0) (g : Couplings m) (a b : Level)
    (x : Fin m → ℝ) (hab : a ≤ b) : IsProbabilityMeasure (freshEdge R g a b x) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [freshEdge_self]; infer_instance
  let P := vectorBrownianMeasure m
  have hc : ∀ i, Monotone (R.clock i) := fun i => (hr.2.2.2 i).2.1
  have e := annealed_step R hc g a b hlt.le x
  have h0 : (0 : Level) ∉ Ioo a b := fun h => (not_lt_of_ge (show (0 : Level) ≤ a from a.2.1)) h.1
  have hfree : QuantitativeFollowup.parisiFreeMeasure R.μ R.s (Ioo a b) = 0 := by
    apply le_zero_iff.mp
    exact (free_le R hr (Ioo a b)).trans (by simp [hd, Measure.dirac_apply' _ measurableSet_Ioo, h0])
  have hleft : (R.μ : Measure Level).real (Iio b) = 1 := by
    have hb : (0 : Level) ∈ Iio b := (show (0 : Level) ≤ a from a.2.1).trans_lt hlt
    rw [measureReal_def,hd,Measure.dirac_apply_of_mem hb]
    rfl
  let F := fun w => Real.exp (annealedLog R g b (edgeField R a x w b)) / Real.exp (annealedLog R g a x)
  have hf : Integrable F P := e.1.div_const _
  have hnorm : (∫ w, F w ∂P) = 1 := by
    rw [show (∫ w, F w ∂P) = _ from integral_div _ _,e.2,div_self (Real.exp_ne_zero _)]
  have hi : (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b) = 0 :=
    Measure.restrict_eq_zero.mpr hfree
  constructor
  rw [freshEdge,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp only [hlt.ne, ite_false, hi, integral_zero_measure, sub_zero, hleft, cdf_root hd a, one_mul,
    rowPotential_rootAtom R hc hd, Real.exp_sub]
  change (∫⁻ w, ENNReal.ofReal (F w) ∂P) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ (fun _ => div_nonneg
    (Real.exp_pos _).le (Real.exp_pos _).le)),hnorm,ENNReal.ofReal_one]

end SKUpper.Marked
