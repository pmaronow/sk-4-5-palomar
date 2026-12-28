module
public import SKUpper.Assemblies.II.FiniteSchemeRestartEventCross
public import QuantitativeFollowup.ParisiFreeMeasure

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets
open scoped ENNReal NNReal
namespace SKUpper

private theorem schemeEndpointSpinCovariance_mul_left {n k : ℕ} (s : RSBScheme k)
    (β t : ℝ) (ht : t ≤ 1) (q : Paper.Overlap) (v w : QuantitativePaper.Configuration n → ℝ)
    (c : ℝ) (x : VectorState n) :
    schemeEndpointSpinCovariance s β t ht q (fun σ => c*v σ) w x =
      c * schemeEndpointSpinCovariance s β t ht q v w x := by
  dsimp only [schemeEndpointSpinCovariance]
  simp_rw [mul_assoc, integral_const_mul]
  ring

private theorem finiteSchemeRestartFreshCovariance_mul_left {n k : ℕ} (s : RSBScheme k)
    (β t : ℝ) (ht : t ≤ 1) (q : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n)
    (v w : QuantitativePaper.Configuration n → ℝ) (c : ℝ) (r : Paper.Overlap) :
    finiteSchemeRestartFreshCovariance s β t ht q p x (fun σ => c*v σ) w r =
      c * finiteSchemeRestartFreshCovariance s β t ht q p x v w r := by
  unfold finiteSchemeRestartFreshCovariance
  simp_rw [schemeEndpointSpinCovariance_mul_left, integral_const_mul]

theorem parisiFreeMeasure_restrict_Ioi_eq_profile (μ : Paper.ParisiMeasure) (floor : ℝ)
    (hf : floor ∈ Icc (0:ℝ) 1) (hμ : μ ∈ scalarFloor floor) (q : Paper.Overlap) :
    (parisiFreeMeasure μ floor).restrict (Ioi q) = (μ : Measure Paper.Overlap).restrict (Ioi q) := by
  classical
  have h := congrArg (fun m : Measure Paper.Overlap => m.restrict (Ioi q))
    (root_add_parisiFreeMeasure μ floor hf hμ)
  rw [Measure.restrict_add,Measure.restrict_smul,restrict_dirac' measurableSet_Ioi,
    ite_eq_right (show zeroOverlap ∉ Ioi q from not_lt_of_ge q.property.1),smul_zero,zero_add] at h
  exact h

theorem finiteSchemeRestart_mixedScore_scale {n k : ℕ} (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (ht : t ≤ 1) (q : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n)
    (v w : QuantitativePaper.Configuration n → ℝ) (floor : ℝ) (hf : floor ∈ Icc (0:ℝ) 1)
    (hμ : Paper.parisiSchemeMeasure s ∈ scalarFloor floor) :
    let μ := Paper.parisiSchemeMeasure s
    let C := Paper.parisiCDF μ q
    let u := fun σ => v σ / Real.sqrt (n:ℝ)
    Real.sqrt ((1-t)*β^2) * (C * schemeEndpointSpinCovariance s β t ht q v w (p,x) +
      ∫ r in Ioi q, finiteSchemeRestartFreshCovariance s β t ht q p x v w r ∂(μ : Measure Paper.Overlap)) =
    Real.sqrt ((n:ℝ)*((1-t)*β^2)) * (C * schemeEndpointSpinCovariance s β t ht q u w (p,x) +
      ∫ r in Ioi q, finiteSchemeRestartFreshCovariance s β t ht q p x u w r ∂parisiFreeMeasure μ floor) := by
  let μ := Paper.parisiSchemeMeasure s
  let C := Paper.parisiCDF μ q
  let a := (Real.sqrt (n:ℝ))⁻¹
  let c : ℝ := (1-t)*β^2
  let u := fun σ => v σ / Real.sqrt (n:ℝ)
  have hx : u = fun σ => a*v σ := funext fun σ => by simp [u,a,div_eq_mul_inv,mul_comm]
  have hμq := parisiFreeMeasure_restrict_Ioi_eq_profile μ floor hf hμ q
  dsimp only
  change Real.sqrt c * (C * schemeEndpointSpinCovariance s β t ht q v w (p,x) +
    ∫ r in Ioi q, finiteSchemeRestartFreshCovariance s β t ht q p x v w r ∂(μ : Measure Paper.Overlap)) =
    Real.sqrt ((n:ℝ)*c) *
    (C * schemeEndpointSpinCovariance s β t ht q u w (p,x) +
      ∫ r in Ioi q, finiteSchemeRestartFreshCovariance s β t ht q p x u w r ∂parisiFreeMeasure μ floor)
  rw [hx,hμq,schemeEndpointSpinCovariance_mul_left,Real.sqrt_mul (Nat.cast_nonneg n)]
  simp_rw [finiteSchemeRestartFreshCovariance_mul_left,integral_const_mul]
  have hsqrt : Real.sqrt (n:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  dsimp only [a]
  field_simp [hsqrt]

end SKUpper
