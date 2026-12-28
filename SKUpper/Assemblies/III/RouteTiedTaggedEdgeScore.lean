module
public import SKUpper.Assemblies.VI.ReservedScalarResponseRestartV5
public import SKUpper.Definitions.Local.III.ScalarColumnFlow
import FRSB.ForwardIntegralSmooth

public section
noncomputable section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup
open scoped ENNReal

namespace SKUpper.Route

private def scalarFieldAlongEdge (D : Trial) (a : Level) (w : VectorBrownianSample 1)
    (x : ℝ) (q : Level) : ℝ :=
  edgeField (responseScalarRow D) a (fun _ => x) w q 0

private theorem scalarFieldAlongEdge_continuous (D : Trial) (a : Level)
    (w : VectorBrownianSample 1) (x : ℝ) : Continuous (scalarFieldAlongEdge D a w x) := by
  change Continuous (fun q : Level => x +
    Paper.canonicalBrownian ((scalarSpeed D * (q : ℝ) - scalarSpeed D * (a : ℝ)).toNNReal) (w 0))
  exact continuous_const.add ((Paper.continuous_canonicalBrownian (w 0)).comp
    (continuous_real_toNNReal.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)))

@[expose] def scalarResponseEdgeExponent (D : Trial) (a b : Level) (w : VectorBrownianSample 1)
    (x : ℝ) : ℝ :=
  let R := responseScalarRow D
  let U := rowPotential R 0
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * U b (edgeField R a (fun _ => x) w b) -
      Paper.parisiCDF R.μ a * U a (fun _ => x) -
      ∫ q in Ioo a b, U q (edgeField R a (fun _ => x) w q) ∂parisiFreeMeasure R.μ R.s

theorem scalarResponseEdgeDensity_eq_freshEdge (D : Trial) (a b : Level) (x : ℝ) :
    freshEdge (responseScalarRow D) 0 a b (fun _ => x) =
      (vectorBrownianMeasure 1).withDensity
        (fun w => ENNReal.ofReal (Real.exp (scalarResponseEdgeExponent D a b w x))) := rfl

@[expose] def scalarResponseEdgeInputScore (D : Trial) (a b : Level) (w : VectorBrownianSample 1)
    (x : ℝ) : ℝ :=
  let R := responseScalarRow D
  let m := Paper.parisiCDF R.μ a
  let u := scalarColumnGradient D
  let field := fun q : Level => edgeField R a (fun _ => x) w q 0
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * u b (field b) - m * u a x -
      ∫ q in Ioo a b, u q (field q) ∂parisiFreeMeasure R.μ R.s

theorem scalarResponseEdgeExponent_hasDerivAt (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (a b : Level) (w : VectorBrownianSample 1) (x : ℝ) :
    HasDerivAt (scalarResponseEdgeExponent D a b w)
      (scalarResponseEdgeInputScore D a b w x) x := by
  by_cases eq : a = b
  · subst b
    have h : scalarResponseEdgeExponent D a a w = fun _ : ℝ => 0 := by
      funext y
      simp [scalarResponseEdgeExponent]
    rw [h, show scalarResponseEdgeInputScore D a a w x = 0 by simp [scalarResponseEdgeInputScore]]
    exact hasDerivAt_const x 0
  let R := responseScalarRow D
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let ν := (parisiFreeMeasure R.μ R.s).restrict (Ioo a b)
  let f := scalarFieldAlongEdge D a w
  let W := fun y (q : Level) => Real.log 2 + Paper.parisiPotential β μ (q,f y q)
  let J := fun y (q : Level) => Paper.parisiGradient β μ (q,f y q)
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hβ : β ≠ 0 := (Real.sqrt_pos.2 clock.2.2.1).ne'
  have hW (y : ℝ) : Continuous (W y) :=
    continuous_const.add ((Paper.continuous_parisiPotential β μ).comp
      (continuous_subtype_val.prodMk (scalarFieldAlongEdge_continuous D a w y)))
  have hJ (y : ℝ) : Continuous (J y) :=
    (Paper.continuous_parisiGradient β μ).comp
      (continuous_subtype_val.prodMk (scalarFieldAlongEdge_continuous D a w y))
  have dw (y : ℝ) (q : Level) : HasDerivAt (fun z => W z q) (J y q) y := by
    let δ := Paper.canonicalBrownian ((R.clock 0 q - R.clock 0 a).toNNReal) (w 0)
    have df : HasDerivAt (fun z => f z q) 1 y := by
      change HasDerivAt (fun z => z + δ) 1 y
      exact (hasDerivAt_id y).add_const δ
    have h := (((Paper.hasDerivAt_parisiPotential_spatial β hβ μ q (f y q) q.property).comp y df).const_add
      (Real.log 2))
    simpa only [W,J,mul_one,Function.comp_def] using h
  have dν : HasDerivAt (fun y => ∫ q, W y q ∂ν) (∫ q, J x q ∂ν) x :=
    FRSB.hasDerivAt_integral_uniform ν W J x 1 (fun y => (hW y).aestronglyMeasurable)
      ((hW x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hJ x).aestronglyMeasurable (fun y q => Paper.norm_parisiGradient_le_one β μ (q,f y q)) dw
  let start := fun y => Real.log 2 + Paper.parisiPotential β μ (a,y)
  have ds : HasDerivAt start (Paper.parisiGradient β μ (a,x)) x :=
    (Paper.hasDerivAt_parisiPotential_spatial β hβ μ a x a.property).const_add (Real.log 2)
  have he : scalarResponseEdgeExponent D a b w = fun y =>
      (R.μ : Measure Level).real (Iio b) * W y b - Paper.parisiCDF R.μ a * start y -
        ∫ q, W y q ∂ν := by
    funext y
    unfold scalarResponseEdgeExponent
    rw [ite_eq_right eq]
    simp only [responseScalarRowPotential_eq_nativeV5 D clock mass, W, start, f, ν, scalarFieldAlongEdge]
    rfl
  rw [he, scalarResponseEdgeInputScore, ite_eq_right eq]
  exact (((dw x b).const_mul _).sub (ds.const_mul _)).sub dν

theorem scalarResponseEdgeDensity_hasDerivAt (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (a b : Level) (w : VectorBrownianSample 1) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (scalarResponseEdgeExponent D a b w y))
      (Real.exp (scalarResponseEdgeExponent D a b w x) *
        scalarResponseEdgeInputScore D a b w x) x :=
  (scalarResponseEdgeExponent_hasDerivAt D clock mass a b w x).exp

end SKUpper.Route
