module
public import SKUpper.Marked.ContinuationDensityEnvelope
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public section
noncomputable section

open MeasureTheory Set Filter QuantitativePaper
open scoped BigOperators Topology

namespace SKUpper

private theorem gridPotential_eq_markedGrid {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g a k j x = markedGridPotential R g (rowGridLevel a k) j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
      simp only [gridPotential, markedGridPotential]
      simp_rw [ih]
      rfl

private theorem gridLevel_antitone (a : Level) (k : ℕ) : Antitone (rowGridLevel a k) := by
  intro i j hij
  apply monotone_projIcc
  have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr a.property.2)) (Nat.cast_nonneg _)) _

private theorem gridLevel_zero (a : Level) (k : ℕ) : rowGridLevel a k 0 = 1 := by
  unfold rowGridLevel
  simp

private theorem gridLevel_self (a : Level) {k : ℕ} (hk : k ≠ 0) : rowGridLevel a k k = a := by
  unfold rowGridLevel
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [mul_div_cancel_right₀ _ h, sub_sub_cancel]
  exact projIcc_of_mem _ a.property

private theorem rowPotential_bounds_of_rowLimit (hLimit : RowLimitStatement)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) :
    -rowBondAbsSum R g ≤ rowPotential R g a x ∧ rowPotential R g a x ≤ rowAnnealedTail R g a x := by
  have hU := (hLimit.1 m R hR).1 g a x
  have hclock (i : Fin m) : Monotone (R.clock i) := (hR.2.2.2 i).2.1
  refine ⟨ge_of_tendsto hU (.of_forall (fun k => ?_)), le_of_tendsto hU (.of_forall (fun k => ?_))⟩
  · rw [gridPotential_eq_markedGrid]
    exact markedGridPotential_lower R hR g _ (gridLevel_antitone a (2^k))
      (gridLevel_zero a (2^k)) _ x
  · simpa only [gridLevel_self a (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))] using
      gridPotential_le_rowAnnealedTail R hclock g a (2^k) (2^k) x

theorem integrable_retainedPathPotential_of_rowLimit (hLimit : RowLimitStatement)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m)
    (X : C(Level, Fin m → ℝ)) :
    Integrable (fun r => rowPotential R g r (X r)) (QuantitativeFollowup.parisiFreeMeasure R.μ R.s) := by
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  have hclock (i : Fin m) : Continuous (R.clock i) := (hR.2.2.2 i).2.2.choose_spec.continuous
  have henergy (σ : Configuration m) : Continuous (fun r : Level => rowEnergy R g (X r) σ) := by
    unfold rowEnergy
    exact (continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp X.continuous).mul continuous_const)).add continuous_const
  have hpartition : Continuous (fun r : Level => 1 + ∑ σ : Configuration m,
      Real.exp (rowEnergy R g (X r) σ)) :=
    continuous_const.add (continuous_finsetSum _ (fun σ _ => Real.continuous_exp.comp (henergy σ)))
  have hpartition_pos (r : Level) : 0 < 1 + ∑ σ : Configuration m,
      Real.exp (rowEnergy R g (X r) σ) := by positivity
  have hvariance : Continuous (fun r : Level => (∑ i, (R.clock i 1 - R.clock i r))/2) :=
    (continuous_finsetSum _ (fun i _ => continuous_const.sub (hclock i))).div_const 2
  have hB : Continuous (fun r : Level => rowAnnealedTail R g r (X r) + rowBondAbsSum R g) :=
    ((hpartition.log (fun r => (hpartition_pos r).ne')).add hvariance).add continuous_const
  have hU : Measurable (fun r : Level => rowPotential R g r (X r)) :=
    (hLimit.1 m R hR).2.1.comp
      (measurable_const.prodMk (measurable_id.prodMk X.continuous.measurable))
  have hBi : Integrable (fun r : Level => rowAnnealedTail R g r (X r) + rowBondAbsSum R g) ν :=
    hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hBi.mono' hU.aestronglyMeasurable (.of_forall (fun r => ?_))
  have hlo := (rowPotential_bounds_of_rowLimit hLimit R hR g r (X r)).1
  have hhi := (rowPotential_bounds_of_rowLimit hLimit R hR g r (X r)).2
  have hB0 := rowAnnealedTail_nonneg R (fun i => (hR.2.2.2 i).2.1) g r (X r)
  have hS0 : 0 ≤ rowBondAbsSum R g := by unfold rowBondAbsSum; positivity
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SKUpper
