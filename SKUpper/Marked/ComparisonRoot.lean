module
public import SKUpper.Definitions.Tree

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace SKUpper

open QuantitativePaper

theorem rowPotential_root_cap {m : ℕ} (R : CascadeRow m) (g : Couplings m) (v : ℝ)
    (hgrid : ∀ j : ℕ, gridPotential R g 0 (2^j) (2^j) 0 ≤ v) :
    rowPotential R g 0 0 ≤ max v (Classical.choice (inferInstance : Nonempty ℝ)) := by
  unfold rowPotential
  let f : ℕ → ℝ := fun j => gridPotential R g 0 (2^j) (2^j) 0
  change limUnder atTop f ≤ _
  by_cases h : ∃ a, Tendsto f atTop (𝓝 a)
  · rcases h with ⟨a, ha⟩
    rw [ha.limUnder_eq]
    exact (le_of_tendsto ha (Filter.Eventually.of_forall hgrid)).trans (le_max_left _ _)
  · rw [limUnder_of_not_tendsto h]
    exact le_max_right _ _

theorem rowRoot_integrable_of_grid_envelope {m : ℕ} (R : CascadeRow m) (hs : 0 ≤ R.s)
    (hm : Measurable (fun g => rowPotential R g 0 0)) (v : Couplings m → ℝ)
    (hv : Integrable (fun g => Real.exp (R.s*v g)) (couplingLaw m))
    (hgrid : ∀ (g : Couplings m) (j : ℕ), gridPotential R g 0 (2^j) (2^j) 0 ≤ v g) :
    Integrable (fun g => Real.exp (R.s*rowPotential R g 0 0)) (couplingLaw m) ∧
      0 < rootNormalizer R := by
  let d : ℝ := Classical.choice (inferInstance : Nonempty ℝ)
  have hint : Integrable (fun g => Real.exp (R.s*rowPotential R g 0 0)) (couplingLaw m) := by
    apply (hv.add (integrable_const (Real.exp (R.s*d)))).mono'
      ((measurable_const.mul hm).exp.aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro g
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      Real.exp (R.s*rowPotential R g 0 0) ≤ Real.exp (R.s*max (v g) d) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (rowPotential_root_cap R g (v g) (hgrid g)) hs)
      _ ≤ _ := by
        rcases le_total (v g) d with h | h
        · rw [max_eq_right h]
          have hpos := (Real.exp_pos (R.s*v g)).le
          simpa only [Pi.add_apply] using le_add_of_nonneg_left
            (a := Real.exp (R.s*d)) hpos
        · rw [max_eq_left h]
          have hpos := (Real.exp_pos (R.s*d)).le
          simpa only [Pi.add_apply] using le_add_of_nonneg_right
            (a := Real.exp (R.s*v g)) hpos
  refine ⟨hint, ?_⟩
  unfold rootNormalizer
  exact integral_exp_pos hint

end SKUpper
