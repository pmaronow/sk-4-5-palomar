module
public import SKUpper.Marked.ComparisonRootGrid
public import SKUpper.Marked.Potential

@[expose] public section
noncomputable section

open MeasureTheory
namespace SKUpper.Marked

open QuantitativePaper

set_option maxHeartbeats 700000 in

theorem rowRoot_integrable_of_admissible {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    (Integrable (fun g => Real.exp (R.s * rowPotential R g 0 0)) (couplingLaw m) ∧
      0 < rootNormalizer R) ∧
    ∀ j : ℕ,
      let F := fun g => Real.exp (R.s * gridPotential R g 0 (2^j) (2^j) 0)
      Integrable F (couplingLaw m) ∧ 0 < ∫ g, F g ∂couplingLaw m := by
  have hmono : ∀ i, Monotone (R.clock i) := fun i => (hR.2.2.2 i).2.1
  have hmc : ∀ i, Measurable (R.clock i) := fun i => (hmono i).measurable
  have harg : Measurable (fun g : Couplings m => (g, (0 : Level), (0 : Fin m → ℝ))) :=
    measurable_id.prodMk measurable_const
  have hm : Measurable (fun g => rowPotential R g 0 0) :=
    (measurable_rowPotential R hmc).comp harg
  have hgrid := gridPotential_root_annealed_bound R hmono
  have hint := rowAnnealed_root_integrable R hmono hR.1.2.le
  refine ⟨rowRoot_integrable_of_grid_envelope R hR.1.1.le hm _ hint hgrid, ?_⟩
  intro j
  let F := fun g => Real.exp (R.s * gridPotential R g 0 (2^j) (2^j) 0)
  have hF : Measurable F := by
    unfold F
    apply Real.measurable_exp.comp (measurable_const.mul _)
    exact (measurable_gridPotential R hmc _ _).comp harg
  have hi : Integrable F (couplingLaw m) := hint.mono' hF.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun g => by
      rw [show F g = Real.exp (R.s * gridPotential R g 0 (2^j) (2^j) 0) from rfl,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hgrid g j) hR.1.1.le)
  exact ⟨hi, integral_exp_pos hi⟩

end SKUpper.Marked
