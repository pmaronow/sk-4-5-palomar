module
public import EnergyThermalGeometry
public import ShortThermalDiagonal
public import ShortThermalActualScalar
public import ShortThermalActualReassembly

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology

namespace SKSharp.Thermal
noncomputable section

theorem cutoff_clock_prices (D : Trial) (hφ : Monotone (varianceMap D))
    (hβ : thermalBeta D ≠ 0) {K ε : ℝ}
    (hSpan : ∀ p u : Level, p ≤ u → (varianceMap D u:ℝ)-(varianceMap D p:ℝ) ≤ K*((u:ℝ)-(p:ℝ)+ε)) :
    (∀ p u : Level, p ≤ u →
      coefficientSameFuture (thermalBeta D) (imageProfile D) (varianceMap D p) (varianceMap D u) ≤
        (thermalBeta D)^2*K*((u:ℝ)-(p:ℝ)+ε)) ∧
    ∀ p q u : Level, p ≤ q → q ≤ u →
      |thermalC D (thermalBeta D) p q u+thermalE D (thermalBeta D) p q u| ≤
        4*(thermalBeta D)^2*K*((u:ℝ)-(p:ℝ)+ε) := by
  constructor
  · intro p u hpu
    exact (coefficientSameFuture_le _ hβ _ (hφ hpu)).trans
      ((mul_le_mul_of_nonneg_left (hSpan p u hpu) (sq_nonneg _)).trans_eq (by ring))
  · intro p q u hpq hqu
    exact (thermalCommon_abs_le D (thermalBeta D) hβ hφ hpq hqu).trans
      ((mul_le_mul_of_nonneg_left (hSpan p u (hpq.trans hqu)) (by positivity)).trans_eq (by ring))

theorem cutoff_clockSpan (D : Trial) (h : VarianceClockGeometry D) {p u : Level} (hpu : p ≤ u) :
    (varianceMap D u:ℝ)-(varianceMap D p:ℝ) ≤ 4*((u:ℝ)-(p:ℝ)) := by
  obtain ⟨_,_,_,_,_,_,_,hΔ,_,_,_,_⟩ := h
  rcases eq_or_lt_of_le hpu with rfl|hpu
  · simp
  · exact (hΔ p u hpu).2

theorem weightedSameLevelTrace_of_pointwiseSlope (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hφ : Monotone (varianceMap D)) (β : ℝ) (hβ : β ≠ 0)
    {v A G C T : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hA : 0 < A) (hG : 0 ≤ G)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hm : CutoffMassBound (freeMeasure D) v C)
    (hCDF : ∀ p ∈ cutoffBand v, A*(p:ℝ) ≤ cdf D p)
    (hSize : ∀ p ∈ cutoffBand v, (varianceMap D p:ℝ) ≤ G*(p:ℝ))
    (hSlope : ∀ᵐ p ∂(freeMeasure D).restrict (cutoffBand v), meanHessianSquare D p ≤ T) :
    (∫ p in cutoffBand v, weight v p * sameLevelTrace D β p ∂freeMeasure D) ≤
      scalarFieldSquareConstant β * (G/A * T * (2*C/v)) := by
  let K := scalarFieldSquareConstant β
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hSize' : ∀ p ∈ cutoffBand v, 0 ≤ K*(varianceMap D p:ℝ) ∧
      K*(varianceMap D p:ℝ) ≤ (K*G)*(p:ℝ) := by
    intro p hp
    exact ⟨mul_nonneg hK (varianceMap D p).property.1,
      (mul_le_mul_of_nonneg_left (hSize p hp) hK).trans_eq (mul_assoc _ _ _).symm⟩
  have hI (p : Level) := sameLevelTrace_bounds D hN ht hφ β hβ p
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let B := (K*G)/A*T
  have hB : 0 ≤ B := by positivity
  have hi : IntegrableOn (fun p : Level => B*((p:ℝ)^2)⁻¹) (cutoffBand v) ν := by
    apply (((cutoffInvSquareMemLp (ν := ν) hv 1).integrable le_rfl).const_mul B)
      |>.integrableOn.congr_fun _ (cutoffBand_measurable _)
    intro p hp
    simp only [max_eq_left (show v ≤ (p:ℝ) from hp)]
  have h0 : ∀ᵐ (p : Level) ∂ν.restrict (cutoffBand v), 0 ≤ weight v p*sameLevelTrace D β p :=
    .of_forall fun p => mul_nonneg (thermalWeight_bound hv p).1 (hI p).1
  calc
    _ ≤ ∫ p in cutoffBand v, B*((p:ℝ)^2)⁻¹ ∂ν := by
      apply integral_mono_of_nonneg h0 hi
      filter_upwards [hSlope, ae_restrict_mem (μ:=ν) (cutoffBand_measurable v)] with p hp hband
      have hQ := mul_le_mul_of_nonneg_left (hI p).2 (thermalWeight_bound hv p).1
      rw [← mul_assoc] at hQ
      refine hQ.trans ((scalarWeightedTrace_pointwise D hN ht hv hband hA
        (hSize' p hband).1 (hSize' p hband).2 (hCDF p hband)).trans ?_)
      exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (K*G/A)*((p:ℝ)^2)⁻¹)).trans_eq (by
        unfold B
        ring)
    _ = B * (∫ p in cutoffBand v, ((p:ℝ)^2)⁻¹ ∂ν) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left (cutoffBand_invSquare hv hv1 hC hm) hB).trans_eq (by unfold B; ring)

theorem cutoff_laterField_abs_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (h : VarianceClockGeometry D) (hβ : thermalBeta D ≠ 0) {v : ℝ}
    (p : Level) (hp : p ∈ cutoffBand v) :
    |thermalLaterField D (thermalBeta D) p| ≤
      (8*(laterScalarConstant (thermalBeta D)+signedTripleConstant (thermalBeta D))*
        √(bandScoreEnergy D v))*max (p:ℝ) v*√(longitudinal D p) := by
  have hφ := h.2.2.2.2.1.monotone
  have hB := thermalLaterField_abs_le D hN ht (thermalBeta D) hβ hφ hp
  have hb := SKSharp.Energy.thermalClock_upper D h p
  have hK : 0 ≤ laterScalarConstant (thermalBeta D)+signedTripleConstant (thermalBeta D) :=
    add_nonneg (laterScalarConstant_nonneg _) (signedTripleConstant_nonneg _)
  rw [max_eq_left (show v ≤ (p:ℝ) from hp)]
  have hφB := mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hK)
  have hQB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hφB
    (Real.sqrt_nonneg (longitudinal D p))) (Real.sqrt_nonneg (bandScoreEnergy D v))
  exact hB.trans (hQB.trans_eq (by ring))

end
end SKSharp.Thermal
