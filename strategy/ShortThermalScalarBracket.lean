module
public import ShortThermalStieltjes
public import ShortThermalScalarBalance

@[expose] public section

open MeasureTheory Set Paper FRSB FourPapersCommon QuantitativeFollowup MvPolynomial SKUpper
open SKSharp.Scalar

namespace SKSharp.Thermal
noncomputable section

theorem scalarFutureVariance_between (β : ℝ) (μ : Paper.ParisiMeasure)
    {p u : Paper.Overlap} (hpu : p ≤ u) (x : ℝ) :
    scalarFutureVariance β μ p u x ∈ Icc (0:ℝ) 1 := by
  rw [scalarFutureVariance_eq_transition β μ hpu]
  refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
  have h := norm_scalarTransitionExpectation_le β μ p u hpu
    (fun y => parisiGradient β μ (u,y)^2) 1 (fun y => by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_parisiGradient_le_one β μ _) 2)
        |>.trans_eq (one_pow _)) x
  exact (le_abs_self _).trans h

theorem scalarHessianSquareMoment_between (β : ℝ) (μ : Paper.ParisiMeasure)
    {p u : Paper.Overlap} (hpu : p ≤ u) (x : ℝ) :
    conditionalMoment β μ (X 1^2) p u x ∈ Icc (0:ℝ) 1 := by
  rw [conditionalMoment_eq_transition β μ (X 1^2) p u hpu]
  have he : polynomialJetField β μ (X 1 ^ 2) u = fun y => parisiHessian β μ (u,y)^2 := by
    funext y
    simp only [polynomialJetField, map_pow, eval_X, Nat.reduceAdd, parisiSpatialJet_two]
  rw [he]
  refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
  have h := norm_scalarTransitionExpectation_le β μ p u hpu
    (fun y => parisiHessian β μ (u,y)^2) 1 (fun y => by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_parisiHessian_le_one_all β μ _) 2)
        |>.trans_eq (one_pow _)) x
  exact (le_abs_self _).trans h

theorem scalarFutureVariance_bracket (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p u : Paper.Overlap} (hpu : p ≤ u) (x : ℝ) :
    scalarFutureVariance β μ p u x - parisiGradient β μ (p,x)^2 ∈
      Icc (0 : ℝ) (β^2*((u:ℝ)-p)) := by
  let π := projIcc (0:ℝ) 1 zero_le_one
  let f := fun t : ℝ => β^2*conditionalMoment β μ (X 1^2) p (π t) x
  have h := conditionalMoment_end_increment β hβ μ (X 0^2) p p u le_rfl hpu x
  rw [momentDrift0_M_sq, momentDrift1_M_sq, conditionalMoment_self β hβ μ _ p x] at h
  simp only [polynomialJetField, map_pow, eval_X, zero_add, parisiSpatialJet_one] at h
  have h' : scalarFutureVariance β μ p u x - parisiGradient β μ (p,x)^2 =
      ∫ t in (p:ℝ)..(u:ℝ), f t := by
    refine h.trans ?_
    apply intervalIntegral.integral_congr
    intro t _
    change β^2*(conditionalMoment β μ (X 1^2) p (π t) x +
      parisiCDF μ t * conditionalMoment β μ 0 p (π t) x) = _
    have h0 : conditionalMoment β μ 0 p (π t) x = 0 := by simp [conditionalMoment, polynomialJetField]
    rw [h0, mul_zero, add_zero]
  rw [h']
  have hb (t : ℝ) (ht : t ∈ Icc (p:ℝ) (u:ℝ)) : f t ∈ Icc (0:ℝ) (β^2) := by
    have hp : p ≤ π t := by
      change (p : ℝ) ≤ (π t : ℝ)
      unfold π
      rw [projIcc_of_mem _ ⟨p.property.1.trans ht.1,ht.2.trans u.property.2⟩]
      exact ht.1
    have hb := scalarHessianSquareMoment_between β μ hp x
    exact ⟨mul_nonneg (sq_nonneg _) hb.1,
      mul_le_of_le_one_right (sq_nonneg _) hb.2⟩
  have hpu' : (p:ℝ) ≤ (u:ℝ) := hpu
  refine ⟨intervalIntegral.integral_nonneg hpu' (fun t ht => (hb t ht).1), ?_⟩
  have hnorm : ‖∫ t in (p:ℝ)..(u:ℝ), f t‖ ≤ β^2*|(u:ℝ)-(p:ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
      have hT := hb t (by
        rw [uIoc_of_le hpu'] at ht
        exact ⟨ht.1.le,ht.2⟩)
      rw [Real.norm_of_nonneg hT.1]
      exact hT.2)
  rw [abs_of_nonneg (sub_nonneg.mpr hpu')] at hnorm
  exact (le_abs_self _).trans hnorm

theorem diagonalFutureCoefficient_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p u : Paper.Overlap} (hpu : p ≤ u) (x : ℝ) :
    parisiHessian β μ (p,x)*(scalarFutureVariance β μ p u x-2*parisiGradient β μ (p,x)^2) ≤
      β^2*((u:ℝ)-p) := by
  have h := scalarFutureVariance_bracket β hβ μ hpu x
  have hn := (parisiHessian_pos_all β μ p x p.property).le
  have hle : parisiHessian β μ (p,x) ≤ 1 :=
    (le_abs_self _).trans (norm_parisiHessian_le_one_all β μ _)
  exact (mul_le_mul_of_nonneg_left (by linarith only [h.2, sq_nonneg (parisiGradient β μ (p,x))]) hn)
    |>.trans (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hpu)) hle)

end
end SKSharp.Thermal
