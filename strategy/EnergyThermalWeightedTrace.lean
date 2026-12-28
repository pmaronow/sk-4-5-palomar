module
public import WeakClock
public import EnergyThermalWeightedNative
public import EnergyThermalWeight
public import ShortThermalRetainedUnit

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem weightedRetainedTrace_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : WeakClock D) (p : Level) {H : Sample D → ℝ} (hH : Measurable H)
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ᵐ ω ∂physicalLaw D, ‖H ω‖ ≤ B)
    (hH₀ : ∀ᵐ ω : Sample D ∂physicalLaw D, 0 ≤ H ω) :
    weightedRetainedTrace D p H ≤
      scalarFieldSquareConstant (thermalBeta D)*(∫ ω : Path.Point D, H ω*V D p ω ∂Path.law D) := by
  let β := thermalBeta D
  let P := physicalLaw D
  have hβ := (thermalBeta_pos D clock).ne'
  have hφ := clock.2.2.2.2.1.monotone
  let W := fun ω : Sample D => H ω*V D p ω
  have hW : Measurable W := by
    simp only [W, V_eq_sum]
    refine hH.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
    simpa only [armCovariance,sub_zero,covarianceMatrix,Matrix.smul_apply,smul_eq_mul] using
      (((armCovariance_old_measurable D p i j).const_mul (D.N:ℝ)⁻¹).pow_const 2)
  have _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hV : ∀ᵐ ω : Sample D ∂P, V D p ω ≤ 1 := V_ae_le_one D hN ht p
  have hWi : Integrable W P := by
    refine Integrable.of_bound hW.aestronglyMeasurable B ?_
    filter_upwards [hBound,hH₀,hV] with ω hb h₀ hVω
    rw [show W ω = H ω*V D p ω from rfl, norm_mul,Real.norm_of_nonneg (V_nonneg D p ω)]
    exact (mul_le_mul hb hVω (V_nonneg D p ω) hB).trans_eq (mul_one _)
  have hW₀ : 0 ≤ ∫ ω, W ω ∂P :=
    integral_nonneg_of_ae (hH₀.mono fun ω hz => mul_nonneg hz (V_nonneg D p ω))
  let ν := (freeMeasure D).restrict (Ioi p)
  let T := fun U => signedArm ν (retainedTrace D p H U)
  have hT : ∀ U : Option Level, T U = ∫ z, H z*((1/(D.N:ℝ))^2 *
    Matrix.trace (spinHessian D p z.1 * Matrix.of (armCovariance D p (retainedClip p U) z))) ∂P :=
      fun U => retainedTrace_signed D hN ht p U hH hB hBound
  have hFuture (u : Level) (hu : p < u) : 0 ≤ T (some u) := by
    rw [hT,retainedClip_eq p (some u) (by intro x hx; exact (Option.some.inj hx : u=x) ▸ hu.le)]
    simp_rw [armCovariance_matrix]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hH₀, futureTrace_order_ae D hN ht hu.le] with ω hω hR
    exact mul_nonneg hω (mul_nonneg (sq_nonneg _) hR.1)
  have hOld : T none ≤ ∫ ω, W ω ∂P := by
    rw [hT,retainedClip_eq p none (by simp)]
    simp_rw [armCovariance_matrix,sub_zero]
    have hOrder := (native.spin.2.1 D hN ht).2.2.2
    have hpoint : ∀ᵐ ω ∂P, let C := spinCovariance D p ω.1; let K := spinHessian D p ω.1
        0 ≤ Matrix.trace (K*C) ∧ Matrix.trace (K*C) ≤ Matrix.trace (C*C) := by
      filter_upwards [hOrder] with ω hω
      dsimp only
      obtain ⟨hC,_,hKC,_⟩ := hω p
      have hK := vectorMeasureHessianMatrix_posSemidef D.profile.val D.β (oldTime D) (oldTimeBound D) p ω.1
      have hs := matrix_trace_mul_nonneg _ _ hKC hC
      rw [Matrix.sub_mul, Matrix.trace_sub] at hs
      exact ⟨matrix_trace_mul_nonneg _ _ hK hC,sub_nonneg.mp hs⟩
    refine integral_mono_of_nonneg ?_ hWi ?_
    · filter_upwards [hH₀,hpoint] with ω hω hh
      exact mul_nonneg hω (mul_nonneg (sq_nonneg _) hh.1)
    · filter_upwards [hH₀,hpoint] with ω hω hh
      unfold W
      simp only [V_eq,div_eq_mul_inv,one_mul,inv_pow]
      rw [mul_comm _ ((D.N:ℝ)^2)⁻¹]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh.2 (by positivity)) hω
  have hScalar₀ := scalarTraceCoefficient_bounds β hβ (imageProfile D) (varianceMap D p)
  have hConst : 0 ≤ scalarFieldSquareConstant β := by unfold scalarFieldSquareConstant; positivity
  have hScalar : scalarTraceCoefficient β (imageProfile D) (varianceMap D p) ≤ scalarFieldSquareConstant β :=
    hScalar₀.2.trans (mul_le_of_le_one_right hConst (varianceMap D p).property.2)
  have hFuture₀ : 0 ≤ ∫ u in Ioi p, (retainedC₁ D p (some u)-retainedC₀ D p)*T (some u) ∂freeMeasure D := by
    refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
    rw [retainedTraceCoeff_read D clock]
    exact mul_nonneg (scalarBranchTraceCoefficient_bounds β hβ (imageProfile D) (hφ hu.le)).1 (hFuture u hu)
  rw [show weightedRetainedTrace D p H =
    (retainedC₁ D p none-retainedC₀ D p)*T none -
      ∫ u in Ioi p, (retainedC₁ D p (some u)-retainedC₀ D p)*T (some u) ∂freeMeasure D from rfl]
  rw [retainedTraceCoeff_read D clock]
  refine (sub_le_self _ hFuture₀).trans ?_
  calc
    _ ≤ scalarTraceCoefficient β (imageProfile D) (varianceMap D p)*(∫ ω, W ω ∂P) :=
      mul_le_mul_of_nonneg_left hOld hScalar₀.1
    _ ≤ scalarFieldSquareConstant β*(∫ ω, W ω ∂P) := mul_le_mul_of_nonneg_right hScalar hW₀
    _ = _ := congrArg _ (Thermal.integralCompletion P hW).symm

end
end SKSharp.Energy
