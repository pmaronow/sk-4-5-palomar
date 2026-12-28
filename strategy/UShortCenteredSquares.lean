module
public import UShortSquarePartition
public import UShortTrianglePrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SKSharp.UpperFlank
noncomputable section

def centeredListTest {T Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : T → Ω → ℝ) (z : T) (ω : Ω) : ℝ :=
  F z ω - ∫ u,F z u ∂P

theorem centeredListTest_joint {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {F : T → Ω → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (centeredListTest P F)) :=
  hF.sub (hF.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)

theorem centeredListTest_bound {T Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {F : T → Ω → ℝ} {B : ℝ}
    (hF : ∀ z ω, |F z ω| ≤ B) (z : T) (ω : Ω) :
    |centeredListTest P F z ω| ≤ 2*B := by
  have hB : |∫ u,F z u ∂P| ≤ B := by
    rw [← Real.norm_eq_abs]
    simpa [measureReal_def] using
      norm_integral_le_of_norm_le_const (μ:=P) (f:=F z) (C:=B) (.of_forall fun u =>
        by simpa only [Real.norm_eq_abs] using hF z u)
  exact (abs_sub _ _).trans ((add_le_add (hF z ω) hB).trans_eq (by ring))

theorem centered_list_average_variance {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (χ : Measure T) (P : Measure Ω) [IsFiniteMeasure χ] [IsProbabilityMeasure P]
    {F : T → Ω → ℝ} (hF : Measurable (Function.uncurry F))
    {w : T → ℝ} (hw : Measurable w) (hW : ∀ z, |w z| ≤ 1)
    {B : ℝ} (hF' : ∀ z ω, |F z ω| ≤ B) :
    (∫ ω,(∫ z,w z*centeredListTest P F z ω ∂χ)^2 ∂P) =
      variance (fun ω => ∫ z,w z*F z ω ∂χ) P := by
  let H (z : T) (ω : Ω) := w z*F z ω
  let g (ω : Ω) := ∫ z,H z ω ∂χ
  have hH : Measurable (Function.uncurry H) := (hw.comp measurable_fst).mul hF
  have hg : Measurable g := hH.stronglyMeasurable.integral_prod_left'.measurable
  have hH' (z : T) (ω : Ω) : |H z ω| ≤ B :=
    (abs_mul _ _).trans_le ((mul_le_mul (hW _) (hF' _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hHi : Integrable (Function.uncurry H) (χ.prod P) :=
    Integrable.of_bound hH.aestronglyMeasurable B (.of_forall fun p => hH' p.1 p.2)
  have hHg (ω : Ω) : Integrable (fun z => H z ω) χ :=
    Integrable.of_bound (hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (.of_forall fun z => hH' z ω)
  have hMean : (∫ z,w z*(∫ u,F z u ∂P) ∂χ) = ∫ ω,g ω ∂P := by
    have h := integral_integral_swap hHi
    simp_rw [H,integral_const_mul] at h
    exact h
  have hU : Integrable (fun z => w z*(∫ u,F z u ∂P)) χ := by
    have h := hHi.integral_prod_left
    simpa only [H,Function.uncurry,integral_const_mul] using h
  have hEq (ω : Ω) : (∫ z,w z*centeredListTest P F z ω ∂χ) = g ω-∫ u,g u ∂P := by
    unfold centeredListTest
    simp_rw [mul_sub]
    rw [integral_sub (hHg ω) hU,hMean]
  change _ = variance g P
  rw [variance_eq_integral hg.aemeasurable]
  simp_rw [hEq]

theorem cutCovKernel_second_moment {T R Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {F : T → Ω → ℝ} {G : R → Ω → ℝ}
    (hF : ∀ z, MemLp (F z) 2 P) (hG : ∀ y, MemLp (G y) 2 P)
    {B : ℝ} (hB : ∀ z, (∫ ω,(F z ω)^2 ∂P) ≤ B^2) (hB₀ : 0 ≤ B) (p : T×R) :
    |cutCovKernel P F G p| ≤ B*Real.sqrt (∫ ω,(G p.2 ω)^2 ∂P) := by
  have h := SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb.cs_bound P _ _ (hF p.1) (hG p.2)
  exact h.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (hB p.1)).trans_eq (Real.sqrt_sq hB₀))
    (Real.sqrt_nonneg _))

end
end SKSharp.UpperFlank
