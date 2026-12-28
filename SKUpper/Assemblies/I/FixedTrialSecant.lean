module
public import SKUpper.Statements.I.FixedTrialSecant
public import SKUpper.Statements.I.FixedTrialSecantParts
public import SKUpper.Statements.I.FixedTrialDerivative
public import SKUpper.Statements.I.AffineVarianceConcavity
public import QuantitativePaper.VectorInterpolationLipschitz
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace SKUpper

theorem fixedTrialSecant_of_deps :
    FixedTrialDerivativeStatement → AffineVarianceConcavityStatement →
    FixedTrialFiniteGridRepresentationStatement → FixedTrialSecantStatement := by
  intro hderiv hvariance hgrid D
  let I := Icc (0 : ℝ) 1
  let F (r : ℝ) := fieldFunctional D.N D.β r D.s D.profile.val
  let A (j : ℕ) (r : ℝ) := fieldFunctional D.N D.β r D.s (trialGridProfile D j)
  have hI : Convex ℝ I := convex_Icc _ _
  have hfinite (j : ℕ) : ConcaveOn ℝ I (A j) := by
    obtain ⟨G, e, hl, hr, hm, hcoordinates, hrepr⟩ := hgrid D j
    have hroot := hvariance D.positiveSize G
    rw [hl, hr] at hroot
    refine ⟨hI, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy : a • x + b • y ∈ I := hI hx hy ha hb hab
    change a * A j x + b * A j y ≤ A j (a • x + b • y)
    dsimp only [A]
    rw [hrepr x hx, hrepr y hy, hrepr _ hxy]
    have h := hroot.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    linarith only [h]
  have hlim (r : ℝ) (hr : r ∈ I) : Tendsto (fun j => A j r) atTop (𝓝 (F r)) := by
    have ht : 1 - r ≤ 1 := by dsimp [I] at hr; linarith [hr.1]
    exact QuantitativePaper.tendsto_vectorMeasureFunctional_grid
      D.positiveSize D.profile.val D.β (1 - r) D.s ht
  have hconc : ConcaveOn ℝ I F := by
    refine ⟨hI, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy := hI hx hy ha hb hab
    exact le_of_tendsto_of_tendsto ((hlim x hx).const_mul a |>.add ((hlim y hy).const_mul b))
      (hlim _ hxy) (.of_forall fun j => (hfinite j).2 hx hy ha hb hab)
  refine ⟨hconc, ?_⟩
  intro hρ r hr
  rcases eq_or_lt_of_le hr.1 with h | h
  · subst r
    simp
  · have hρint : D.ρ ∈ Ioo 0 1 := ⟨hρ, h.trans_le hr.2⟩
    have hrmem : r ∈ I := ⟨hρ.le.trans h.le, hr.2⟩
    have hd := (hderiv D).2.2 hρint
    have hs := hconc.neg.le_slope_of_hasDerivAt D.timeRange hrmem h hd.neg
    rw [slope_def_field] at hs
    change -(D.β ^ 2 / 4 * defect D) ≤ (-F r - -F D.ρ) / (r - D.ρ) at hs
    have hscaled := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    change F r - F D.ρ ≤ (r - D.ρ) * (D.β ^ 2 / 4 * defect D)
    linarith

end SKUpper
