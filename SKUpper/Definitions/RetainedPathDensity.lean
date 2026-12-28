module
public import SKUpper.Definitions.RetainedRowPath

@[expose] public section
noncomputable section

open MeasureTheory Set QuantitativePaper
open scoped ENNReal

namespace SKUpper

def retainedPathLogDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (X : RetainedRowPath m) : ℝ :=
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R g b (X b) -
    Paper.parisiCDF R.μ a * rowPotential R g a (X a) -
    ∫ r in Ioo a b, rowPotential R g r (X r) ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s

def retainedPathDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (X : RetainedRowPath m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (retainedPathLogDensity R g a b X))

private theorem observedSegment_eq_edgeField_on {m : ℕ} (R : CascadeRow m)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m)
    {r : Level} (hr : r ∈ Icc a b) : observedSegment R a b x w r = edgeField R a x w r := by
  simp only [observedSegment, min_eq_right hr.2, max_eq_right hr.1]

theorem retainedPathDensity_congr {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a b : Level) (X Y : RetainedRowPath m) (hab : a ≤ b)
    (h : EqOn X Y (Icc a b)) : retainedPathDensity R g a b X = retainedPathDensity R g a b Y := by
  have hi : (∫ r in Ioo a b, rowPotential R g r (X r)
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
      ∫ r in Ioo a b, rowPotential R g r (Y r)
        ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s :=
    setIntegral_congr_fun measurableSet_Ioo (fun r hr => congrArg (rowPotential R g r)
      (h (Ioo_subset_Icc_self hr)))
  simp only [retainedPathDensity, retainedPathLogDensity, h ⟨le_rfl, hab⟩, h ⟨hab, le_rfl⟩, hi]

theorem freshEdge_eq_retainedPathDensity {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) (hab : a ≤ b) :
    freshEdge R g a b x = (vectorBrownianMeasure m).withDensity
      (fun w => retainedPathDensity R g a b (observedRowPath R hR a b x w)) := by
  unfold freshEdge
  apply congrArg ((vectorBrownianMeasure m).withDensity)
  funext w
  let X := observedRowPath R hR a b x w
  have hfield (r : Level) (hr : r ∈ Icc a b) : X r = edgeField R a x w r :=
    observedSegment_eq_edgeField_on R a b x w hr
  have hself : edgeField R a x w a = x := by
    ext i
    simp [edgeField]
  have ha : X a = x := (hfield a ⟨le_rfl, hab⟩).trans hself
  have hb : X b = edgeField R a x w b := hfield b ⟨hab, le_rfl⟩
  have hi : (∫ r in Ioo a b, rowPotential R g r (X r)
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
      ∫ r in Ioo a b, rowPotential R g r (edgeField R a x w r)
        ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s :=
    setIntegral_congr_fun measurableSet_Ioo (fun r hr => congrArg (rowPotential R g r)
      (hfield r (Ioo_subset_Icc_self hr)))
  change _ = retainedPathDensity R g a b X
  simp only [retainedPathDensity, retainedPathLogDensity, ha, hb, hi]

theorem measurable_retainedPathDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (hU : Measurable (fun z : Couplings m × Level × (Fin m → ℝ) => rowPotential R z.1 z.2.1 z.2.2)) :
    Measurable (retainedPathDensity R g a b) := by
  let P := RetainedRowPath m
  have he : Measurable (fun (z : P × Level) => z.1 z.2) := continuous_eval.measurable
  let f := fun (z : P × Level) => rowPotential R g z.2 (z.1 z.2)
  have hf : Measurable f := hU.comp (measurable_const.prodMk (measurable_snd.prodMk he))
  have ha : Measurable (fun X : P => f (X, a)) := hf.comp (measurable_id.prodMk measurable_const)
  have hb : Measurable (fun X : P => f (X, b)) := hf.comp (measurable_id.prodMk measurable_const)
  have hi : Measurable (fun X : P => ∫ r in Ioo a b, f (X, r)
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν :=
      (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b))).measurable
  unfold retainedPathDensity retainedPathLogDensity
  apply Measurable.ennreal_ofReal
  apply Real.measurable_exp.comp
  by_cases hab : a = b
  · simp only [ite_eq_left hab]
    exact measurable_const
  · simp only [ite_eq_right hab]
    exact ((hb.const_mul _).sub (ha.const_mul _)).sub hi

end SKUpper
