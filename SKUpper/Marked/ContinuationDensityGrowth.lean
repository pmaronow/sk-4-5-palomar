module
public import SKUpper.Marked.ContinuationDensityLimit
public import QuantitativePaper.ScalarFloorContinuity

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace SKUpper

open QuantitativePaper

theorem integrable_exp_abs_coordinateWiener (t : ℝ≥0) (c : ℝ) :
    Integrable (fun w => Real.exp (c * |Paper.canonicalBrownian t w|))
      Paper.canonicalBrownianMeasure := by
  have hg : Paper.canonicalBrownianMeasure.map (Paper.canonicalBrownian t) =
      gaussianReal 0 t := by
    simpa only [one_pow, one_mul, Real.toNNReal_coe] using
      (FRSB.hasLaw_scaledBrownian 1 t).map_eq
  have h : Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 t) := by
    refine ((integrable_exp_mul_gaussianReal c).add
      (integrable_exp_mul_gaussianReal (-c))).mono' (by fun_prop) ?_
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    change Real.exp (c * |x|) ≤ Real.exp (c*x)+Real.exp (-c*x)
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_neg hx, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [← hg] at h
  exact h.comp_measurable (Paper.measurable_canonicalBrownian t)

theorem integrable_exp_abs_vectorWiener {m : ℕ} (t : Fin m → ℝ≥0) (c : ℝ) :
    Integrable (fun w : VectorBrownianSample m => Real.exp
      (c * ∑ i, |Paper.canonicalBrownian (t i) (w i)|)) (vectorBrownianMeasure m) := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod (fun i => integrable_exp_abs_coordinateWiener (t i) c)

private theorem edgeField_abs_sum_le {m : ℕ} (R : CascadeRow m) (a b : Level)
    (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    (∑ i, |edgeField R a x w b i|) ≤ (∑ i, |x i|) +
      ∑ i, |Paper.canonicalBrownian (R.clock i b-R.clock i a).toNNReal (w i)| := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

private theorem integrable_exp_growth_edge {m : ℕ} (R : CascadeRow m) (a b : Level)
    (U : (Fin m → ℝ) → ℝ) (hU : Measurable U) (C : ℝ)
    (hC : ∀ x, U x ≤ C + ∑ i, |x i|) (x : Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun w => Real.exp (c * U (edgeField R a x w b))) (vectorBrownianMeasure m) := by
  let r := fun i => (R.clock i b-R.clock i a).toNNReal
  refine ((integrable_exp_abs_vectorWiener r c).const_mul
    (Real.exp (c*(C+∑ i, |x i|)))).mono'
    ((Real.measurable_exp.comp (measurable_const.mul (hU.comp
      ((measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id))))).aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro w
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  change _ ≤ Real.exp (c*(C+∑ i, |x i|)) *
    Real.exp (c * ∑ i, |Paper.canonicalBrownian (r i) (w i)|)
  rw [← Real.exp_add, ← mul_add, Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hc
  have hb := add_le_add_right (edgeField_abs_sum_le R a b x w) C
  exact (hC _).trans (by simpa only [r, add_assoc] using hb)

private theorem markedGridPotential_terminal_growth {m : ℕ} (R : CascadeRow m)
    (g : Couplings m) (q : ℕ → Level) :
    ∃ C : ℝ, ∀ x, markedGridPotential R g q 0 x ≤ C + ∑ i, |x i| := by
  classical
  let B := ∑ σ : Configuration m, |rowEnergy R g 0 σ|
  let C := (Fintype.card (Configuration m) : ℝ)
  have hC : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨B + Real.log C, fun x => ?_⟩
  have hE (σ : Configuration m) : rowEnergy R g x σ ≤ B + ∑ i, |x i| := by
    have h₁ : (∑ i, x i * Paper.spinSign (σ i)) ≤ ∑ i, |x i| := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ |x i * Paper.spinSign (σ i)| := le_abs_self _
        _ = |x i| := by simp [abs_mul]
    have h₂ : rowEnergy R g 0 σ ≤ B :=
      (le_abs_self _).trans (Finset.single_le_sum (fun τ _ => abs_nonneg (rowEnergy R g 0 τ))
        (Finset.mem_univ σ))
    have h₃ : rowEnergy R g x σ = (∑ i, x i * Paper.spinSign (σ i)) + rowEnergy R g 0 σ := by
      simp [rowEnergy]
    rw [h₃]
    linarith
  have hsum : (∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)) ≤
      C * Real.exp (B + ∑ i, |x i|) := by
    simpa [C, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Configuration m)))
        (fun σ _ => Real.exp_le_exp.mpr (hE σ))
  rw [markedGridPotential]
  calc
    _ ≤ Real.log (C * Real.exp (B + ∑ i, |x i|)) :=
      Real.log_le_log (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty) hsum
    _ = (B + Real.log C) + ∑ i, |x i| := by
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring

theorem markedGridPotential_growth {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (j : ℕ) :
    ∃ C : ℝ, ∀ x, markedGridPotential R g q j x ≤ C + ∑ i, |x i| := by
  induction j with
  | zero => exact markedGridPotential_terminal_growth R g q
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih
    let P := vectorBrownianMeasure m
    let c := Paper.parisiCDF R.μ (q (j+1))
    let r := fun i => (R.clock i (q j)-R.clock i (q (j+1))).toNNReal
    let Z := ∫ w, Real.exp (c*∑ i, |Paper.canonicalBrownian (r i) (w i)|) ∂P
    have hc : 0 < c := lt_of_lt_of_le hR.1.1 (scalarFloor_cdf_lower hR.2.1 (q (j+1)).property.1)
    have hIZ := integrable_exp_abs_vectorWiener r c
    have hZ : 0 < Z := integral_exp_pos hIZ
    refine ⟨C + Real.log Z/c, fun x => ?_⟩
    let u := fun w => markedGridPotential R g q j (edgeField R (q (j+1)) x w (q j))
    have hu := integrable_exp_growth_edge R (q (j+1)) (q j)
      (markedGridPotential R g q j) (measurable_markedGridPotential R g q j) C hC x c hc.le
    have hInt : (∫ w, Real.exp (c * u w) ∂P) ≤
        Real.exp (c * (C+∑ i, |x i|)) * Z := by
      rw [← integral_const_mul]
      apply integral_mono hu (hIZ.const_mul _)
      intro w
      change Real.exp (c * u w) ≤ Real.exp (c * (C+∑ i, |x i|)) *
        Real.exp (c*∑ i, |Paper.canonicalBrownian (r i) (w i)|)
      rw [← Real.exp_add, ← mul_add, Real.exp_le_exp]
      apply mul_le_mul_of_nonneg_left _ hc.le
      have hb := add_le_add_right (edgeField_abs_sum_le R (q (j+1)) (q j) x w) C
      exact (hC _).trans (by simpa only [r, add_assoc] using hb)
    rw [markedGridPotential, ite_eq_right hc.ne']
    change Real.log (∫ w, Real.exp (c * u w) ∂P)/c ≤ _
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ Real.log (Real.exp (c * (C+∑ i, |x i|)) * Z) :=
        Real.log_le_log (integral_exp_pos hu) hInt
      _ = (C+Real.log Z/c+∑ i, |x i|)*c := by
        rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
        field_simp
        ring

theorem markedGridExponentialIntegrability : MarkedGridExponentialIntegrabilityStatement := by
  intro m R hR g q _ _ j x
  obtain ⟨C,hC⟩ := markedGridPotential_growth R hR g q j
  have hc : 0 ≤ Paper.parisiCDF R.μ (q (j+1)) :=
    hR.1.1.le.trans (scalarFloor_cdf_lower hR.2.1 (q (j+1)).property.1)
  exact integrable_exp_growth_edge R _ _ (markedGridPotential R g q j)
    (measurable_markedGridPotential R g q j) C hC x _ hc

theorem freshEdgeNormalization_of_retainedMeshLimit (hlim : FreshEdgeMeshLimitStatement) :
    FreshEdgeNormalizationStatement :=
  freshEdgeNormalization_of_meshLimit markedGridExponentialIntegrability hlim

end SKUpper
