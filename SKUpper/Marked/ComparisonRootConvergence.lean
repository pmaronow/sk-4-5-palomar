module
public import SKUpper.Marked.ComparisonRootNormalization
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology
namespace SKUpper.Marked

open QuantitativePaper

theorem rowRoot_normalized_L1 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (hconv : ∀ g : Couplings m,
      Tendsto (fun j : ℕ => gridPotential R g 0 (2^j) (2^j) 0)
        atTop (𝓝 (rowPotential R g 0 0))) :
    let P := couplingLaw m
    let Fn := fun (j : ℕ) (g : Couplings m) =>
      Real.exp (R.s * gridPotential R g 0 (2^j) (2^j) 0)
    let F := fun g => Real.exp (R.s * rowPotential R g 0 0)
    Tendsto (fun j => ∫ g, |Fn j g / (∫ x, Fn j x ∂P) - F g / (∫ x, F x ∂P)| ∂P)
      atTop (𝓝 0) := by
  intro P Fn F
  obtain ⟨⟨hF, h0⟩, hFn⟩ := rowRoot_integrable_of_admissible R hR
  let H := fun g => Real.exp (R.s * rowAnnealedTail R g 0 0)
  let Zn := fun j => ∫ g, Fn j g ∂P
  let Z := ∫ g, F g ∂P
  have hZ : 0 < Z := h0
  have hmono : ∀ i, Monotone (R.clock i) := fun i => (hR.2.2.2 i).2.1
  have hH : Integrable H P := rowAnnealed_root_integrable R hmono hR.1.2.le
  have hdom (j : ℕ) (g : Couplings m) : Fn j g ≤ H g :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (gridPotential_root_annealed_bound R hmono g j) hR.1.1.le)
  have hExp (g : Couplings m) : Tendsto (fun j => Fn j g) atTop (𝓝 (F g)) :=
    ((hconv g).const_mul R.s).rexp
  have hDom (g : Couplings m) : F g ≤ H g :=
    le_of_tendsto (hExp g) (Filter.Eventually.of_forall (fun j => hdom j g))
  have hZt : Tendsto Zn atTop (𝓝 Z) := by
    apply tendsto_integral_of_dominated_convergence H
    · exact fun j => (hFn j).1.aestronglyMeasurable
    · exact hH
    · intro j
      exact Filter.Eventually.of_forall fun g => by
        rw [Real.norm_of_nonneg ((Real.exp_pos _).le : 0 ≤ Fn j g)]
        exact hdom j g
    · exact Filter.Eventually.of_forall hExp
  have hZn : ∀ᶠ j in atTop, Z/2 < Zn j :=
    hZt.eventually (lt_mem_nhds (half_lt_self hZ))
  change Tendsto (fun j => ∫ g, |Fn j g / Zn j - F g / Z| ∂P) atTop (𝓝 0)
  have hz : (∫ _ : Couplings m, (0 : ℝ) ∂P) = 0 := integral_zero _ _
  rw [← hz]
  apply tendsto_integral_filter_of_dominated_convergence (fun g => H g / (Z/2) + H g / Z)
  · exact Filter.Eventually.of_forall fun j => by
      have hi : Integrable (Fn j) P := (hFn j).1
      have hj : Integrable F P := hF
      simpa only [Pi.sub_apply] using ((hi.div_const (Zn j)).sub (hj.div_const Z)).abs.aestronglyMeasurable
  · filter_upwards [hZn] with j hj
    exact Filter.Eventually.of_forall fun g => by
      have hZjn : 0 < Zn j := (half_pos hZ).trans hj
      have hf : 0 ≤ Fn j g / Zn j := div_nonneg (Real.exp_pos _).le hZjn.le
      have hF0 : 0 ≤ F g / Z := div_nonneg (Real.exp_pos _).le hZ.le
      rw [Real.norm_eq_abs, abs_abs]
      calc
        |Fn j g / Zn j - F g / Z| ≤ Fn j g / Zn j + F g / Z := by
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ ≤ _ := add_le_add
          ((div_le_div_of_nonneg_right (hdom j g) hZjn.le).trans
            (div_le_div_of_nonneg_left (Real.exp_pos _).le (half_pos hZ) hj.le))
          (div_le_div_of_nonneg_right (hDom g) hZ.le)
  · exact (hH.div_const _).add (hH.div_const _)
  · exact Filter.Eventually.of_forall fun g => by
      have ht := ((hExp g).div hZt hZ.ne').sub (tendsto_const_nhds (x := F g / Z))
      simpa using ht.abs

end SKUpper.Marked
