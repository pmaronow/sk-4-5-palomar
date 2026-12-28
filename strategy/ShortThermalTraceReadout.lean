module
public import ShortThermalMatrixReadout

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper

namespace SKSharp.Thermal
noncomputable section

theorem armCovariance_matrix (D : Trial) (q : Level) (U : Option Level) (z : Sample D) :
    Matrix.of (armCovariance D q U z) =
      spinCovariance D q z.1 - (match U with
        | none => 0
        | some u => Matrix.of (expectedFutureCovariance D q u z)) := by
  ext i j
  cases U
  · rfl
  · rfl

theorem armTraceRead_signedSecond (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (U : Option Level) :
    ∀ᵐ z ∂physicalLaw D,
      armTraceRead D q U none z - (∫ u in Ioi q, armTraceRead D q U (some u) z ∂freeMeasure D) =
        (1/(D.N:ℝ))^2 * Matrix.trace (spinHessian D q z.1 * Matrix.of (armCovariance D q U z)) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  filter_upwards [hessian_covarianceDifference D hN ht q] with z hz
  let A := Matrix.of (armCovariance D q U z)
  let K := spinCovariance D q z.1
  let F := fun u => Matrix.of (armCovariance D q (some u) z)
  let J := (freeMeasure D).restrict (Ioi q)
  have he : K - Matrix.of (fun i j => ∫ u, F u i j ∂J) = spinHessian D q z.1 := by
    ext i j
    exact (hz i j).symm
  have hFi (i j) : Integrable (fun u => F u i j) J :=
    (integrable_const (K i j)).sub (expectedFutureCovariance_integrableOn D q z i j)
  have hSymm : (spinHessian D q z.1).IsSymm := by
    ext i j
    exact vectorMeasureHessianMatrix_symmetric D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1 j i
  unfold armTraceRead
  rw [integral_const_mul, ← mul_sub]
  change (1/(D.N:ℝ))^2 *
    (entryProductSum A (Matrix.of (armCovariance D q none z)) - ∫ u, entryProductSum A (F u) ∂J) = _
  rw [armCovariance_matrix,sub_zero, ← entryProductSum_sub_integral J A K F hFi,he,
    entryProductSum_eq_trace _ _ hSymm, Matrix.trace_mul_comm]

theorem armTraceRead_signedOld (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    (∫ z, armTraceRead D q none none z -
      (∫ u in Ioi q, armTraceRead D q none (some u) z ∂freeMeasure D) ∂physicalLaw D) =
      meanHessianCovariance D q := by
  calc
    _ = ∫ z : Sample D, (1/(D.N:ℝ))^2 *
        Matrix.trace (spinHessian D q z.1 * spinCovariance D q z.1) ∂physicalLaw D := by
      apply integral_congr_ae
      filter_upwards [armTraceRead_signedSecond D hN ht q none] with z hz
      rwa [armCovariance_matrix,sub_zero] at hz
    _ = _ := by
      rw [integral_const_mul]
      unfold meanHessianCovariance
      ring

theorem armTraceRead_signedFresh (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q u : Level) :
    (∫ z, armTraceRead D q (some u) none z -
      (∫ r in Ioi q, armTraceRead D q (some u) (some r) z ∂freeMeasure D) ∂physicalLaw D) =
      branchHessianCovariance D q u := by
  calc
    _ = ∫ z : Sample D, (1/(D.N:ℝ))^2 *
        Matrix.trace (spinHessian D q z.1 * (spinCovariance D q z.1 -
          Matrix.of (expectedFutureCovariance D q u z))) ∂physicalLaw D := by
      apply integral_congr_ae
      filter_upwards [armTraceRead_signedSecond D hN ht q (some u)] with z hz
      rwa [armCovariance_matrix] at hz
    _ = _ := by
      rw [integral_const_mul]
      unfold branchHessianCovariance
      ring

end
end SKSharp.Thermal
