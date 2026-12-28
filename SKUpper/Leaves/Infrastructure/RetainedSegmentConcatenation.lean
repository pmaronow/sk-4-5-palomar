module
public import SKUpper.Statements.Infrastructure.RetainedSegmentConcatenation
public import SKUpper.Leaves.Infrastructure.RetainedPotentialIntegrability

public section
noncomputable section

open MeasureTheory Set QuantitativePaper
open scoped ENNReal

namespace SKUpper

private theorem freeAtom_eq_cdf_sub_leftMass {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {b : Level} (hb : 0 < b) :
    (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).real {b} =
      Paper.parisiCDF R.μ b - (R.μ : Measure Level).real (Iio b) := by
  let P : Measure Level := R.μ
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  have hroot := QuantitativeFollowup.root_add_parisiFreeMeasure R.μ R.s
    ⟨hR.1.1.le, hR.1.2.le⟩ hR.2.1
  have hzero : (zeroOverlap : Level) ≠ b := ne_of_lt hb
  have hfree : P {b} = ν {b} := by
    change (R.μ : Measure Level) {b} = ν {b}
    rw [← hroot, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton b)]
    simp [hzero, ν]
  have hdisj : Disjoint (Iio b) ({b} : Set Level) := disjoint_singleton_right.mpr (by simp)
  change ν.real {b} = P.real (Iic b) - P.real (Iio b)
  rw [← Iio_union_right, measureReal_union hdisj (measurableSet_singleton b)]
  simp only [Measure.real, hfree, add_sub_cancel_left]

private theorem retainedPathLogDensity_add {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a b c : Level) (X : C(Level, Fin m → ℝ))
    (hab : a ≤ b) (hbc : b ≤ c)
    (hX : IntegrableOn (fun r => rowPotential R g r (X r)) (Ioo a c)
      (QuantitativeFollowup.parisiFreeMeasure R.μ R.s)) :
    retainedPathLogDensity R g a c X =
      retainedPathLogDensity R g a b X + retainedPathLogDensity R g b c X := by
  by_cases h₁ : a = b
  · subst b
    simp [retainedPathLogDensity]
  by_cases h₂ : b = c
  · subst c
    simp [retainedPathLogDensity]
  have hab' : a < b := lt_of_le_of_ne hab h₁
  have hbc' : b < c := lt_of_le_of_ne hbc h₂
  have hb : (0 : Level) < b := (show (0 : Level) ≤ a from a.property.1).trans_lt hab'
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  let f := fun r => rowPotential R g r (X r)
  have hl : IntegrableOn f (Ioo a b) ν := hX.mono_set (Ioo_subset_Ioo_right hbc)
  have hm : IntegrableOn f {b} ν := hX.mono_set (singleton_subset_iff.mpr ⟨hab', hbc'⟩)
  have hr : IntegrableOn f (Ioo b c) ν := hX.mono_set (Ioo_subset_Ioo_left hab)
  have hlm : IntegrableOn f (Ioc a b) ν := hX.mono_set (fun _ h => ⟨h.1, h.2.trans_lt hbc'⟩)
  have hdisj : Disjoint (Ioc a b) (Ioo b c) :=
    Set.disjoint_left.mpr (fun _ hy hz => (not_lt_of_ge hy.2) hz.1)
  have hdisj' : Disjoint (Ioo a b) ({b} : Set Level) := disjoint_singleton_right.mpr (by simp)
  have hi : (∫ r in Ioo a c, f r ∂ν) =
      (∫ r in Ioo a b, f r ∂ν) + ν.real {b} * f b + ∫ r in Ioo b c, f r ∂ν := by
    rw [← Ioc_union_Ioo_eq_Ioo hab hbc', setIntegral_union hdisj measurableSet_Ioo hlm hr,
      ← Ioo_union_right hab', setIntegral_union hdisj' (measurableSet_singleton b) hl hm,
      integral_singleton, smul_eq_mul]
  have hatom := freeAtom_eq_cdf_sub_leftMass R hR hb
  simp only [retainedPathLogDensity, ite_eq_right h₁, ite_eq_right h₂,
    ite_eq_right (hab'.trans hbc').ne]
  change (R.μ : Measure Level).real (Iio c) * f c - Paper.parisiCDF R.μ a * f a -
    (∫ r in Ioo a c, f r ∂ν) = _
  rw [hi]
  change ν.real {b} = _ at hatom
  rw [hatom]
  ring

theorem retainedPathDensity_mul {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a b c : Level) (X : C(Level, Fin m → ℝ))
    (hab : a ≤ b) (hbc : b ≤ c)
    (hX : IntegrableOn (fun r => rowPotential R g r (X r)) (Ioo a c)
      (QuantitativeFollowup.parisiFreeMeasure R.μ R.s)) :
    retainedPathDensity R g a c X = retainedPathDensity R g a b X * retainedPathDensity R g b c X := by
  simp only [retainedPathDensity, retainedPathLogDensity_add R hR g a b c X hab hbc hX, Real.exp_add]
  exact ENNReal.ofReal_mul (Real.exp_nonneg _)

theorem retainedSegmentConcatenation_of_deps (hLimit : RowLimitStatement) :
    RetainedSegmentConcatenationStatement := by
  intro m R hR g
  refine ⟨fun a b => measurable_retainedPathDensity R g a b (hLimit.1 m R hR).2.1, ?_⟩
  intro a b c x hab hbc u v
  let y := edgeField R a x u b
  let X := gluedRowPath R hR a b c hab hbc x (u, v)
  have hu : EqOn X (observedRowPath R hR a b x u) (Icc a b) :=
    gluedRowPath_eqOn_left R hR a b c hab hbc x (u, v)
  have hv : EqOn X (observedRowPath R hR b c y v) (Icc b c) :=
    gluedRowPath_eqOn_right R hR a b c hab hbc x (u, v)
  have hi := (integrable_retainedPathPotential_of_rowLimit hLimit R hR g X).integrableOn (s := Ioo a c)
  change retainedPathDensity R g a c X = _
  rw [retainedPathDensity_mul R hR g a b c X hab hbc hi,
    retainedPathDensity_congr R g a b X (observedRowPath R hR a b x u) hab hu,
    retainedPathDensity_congr R g b c X (observedRowPath R hR b c y v) hbc hv]

end SKUpper
