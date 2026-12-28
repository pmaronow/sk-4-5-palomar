module

public import SKUpper.Assemblies.VI.ReservedClassSevenRawThermalV4
public import SKUpper.Assemblies.II.SpinCovarianceProcess
public import SKUpper.W.K_S_SpinCovarianceProcessStatement_1_fe0c2b5bdc95.Main
public import QuantitativeFollowup.FreeMeasureContact
public import QuantitativeFollowup.VectorSelfOverlapMoments
public import QuantitativePaper.VectorConditionalReplicaMoments
public import QuantitativePaper.VectorReplicaDefectMeasurability
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory QuantitativeFollowup QuantitativePaper
open scoped ENNReal BigOperators

namespace SKUpper

private theorem reciprocal_integral (δ s : ℝ) (hδ : 0 < δ) (hs : 0 ≤ s) :
    Integrable (fun w : ℝ => (δ+w)⁻¹) (freeRanks s) ∧
    (∫ w : ℝ, (δ+w)⁻¹ ∂freeRanks s) ≤ Real.log ((δ+1)/δ) := by
  have hcont : ContinuousOn (fun w : ℝ => (δ+w)⁻¹) (Icc 0 1) :=
    (continuous_const.add continuous_id).continuousOn.inv₀
      (fun w hw => (add_pos_of_pos_of_nonneg hδ hw.1).ne')
  have hi := (hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one).1
  have hsub : Ioo (0 : ℝ) (1-s) ⊆ Ioc 0 1 :=
    fun w hw => ⟨hw.1, hw.2.le.trans (sub_le_self _ hs)⟩
  refine ⟨hi.mono_set hsub, ?_⟩
  change (∫ w in Ioo (0 : ℝ) (1-s), (δ+w)⁻¹) ≤ _
  calc
    _ ≤ ∫ w in Ioc (0 : ℝ) 1, (δ+w)⁻¹ := by
      apply setIntegral_mono_set hi
      · exact (ae_restrict_mem measurableSet_Ioc).mono (fun w hw => inv_nonneg.mpr
          (add_nonneg hδ.le hw.1.le))
      · exact Filter.Eventually.of_forall hsub
    _ = _ := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_left (f := fun x : ℝ => x⁻¹), add_zero]
      exact integral_inv_of_pos hδ (by positivity)

private theorem thermalIntegrand_le (D : Trial) (q : Level) (z : Sample D)
    (σ τ : Configuration D.N) : |(overlap D.N σ τ - selfOverlap D q z)^2| ≤ 4 := by
  have ho := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize σ τ)
  have hs : 0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1 :=
    vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith

private theorem thermal_replicas_eq (D : Trial) (q : Level) : physicalThermalSquare D q =
    ∫ z, ∑ σ, ∑ τ, jointSpinWeight D q z σ * jointSpinWeight D q z τ *
      (overlap D.N σ τ - selfOverlap D q z)^2 ∂physicalLaw D := by
  let _ := vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)
  have hEndpoint := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  unfold physicalThermalSquare replicaLaw vectorConditionalReplicaLaw
  rw [Measure.integral_compProd]
  · refine integral_congr_ae ?_
    filter_upwards [hEndpoint] with z hz
    rw [Kernel.prod_apply, hz, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, smul_eq_mul]
    rfl
  · apply Integrable.of_bound (C := 4)
    · exact (((measurable_of_finite (fun p : Configuration D.N × Configuration D.N =>
          overlap D.N p.1 p.2)).comp measurable_snd).sub
        ((measurable_vectorSelfOverlap _ _ _ _ q).comp measurable_fst)).pow_const 2
        |>.aestronglyMeasurable
    · exact .of_forall fun x => by
        simpa only [Real.norm_eq_abs] using thermalIntegrand_le D q x.1 x.2.1 x.2.2

theorem reservedPhysicalThermalSquare_measurableV4 (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (physicalThermalSquare D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hSelf : Measurable (fun z : Level × Sample D => selfOverlap D z.1 z.2) :=
    ((measurable_vectorMeasureSpinMean_joint (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D)).norm.pow_const 2).div_const _
  have hSpin := (jointSpinVersion_of_shiftedRestart shiftedRestartSpinContinuity_of_deps D hρ).1
  have hMeas : Measurable (fun z : Level × Sample D => ∑ σ, ∑ τ,
      jointSpinWeight D z.1 z.2 σ * jointSpinWeight D z.1 z.2 τ *
        (overlap D.N σ τ - selfOverlap D z.1 z.2)^2) :=
    Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun τ _ =>
      ((hSpin σ).mul (hSpin τ)).mul ((measurable_const.sub hSelf).pow_const 2)
  rw [funext (thermal_replicas_eq D)]
  exact hMeas.stronglyMeasurable.integral_prod_right'.measurable

theorem reservedFreeThermalNorm_integral_leV4 (D : Trial) (hρ : 0 < D.ρ) {A : ℝ}
    (hA : 0 ≤ A)
    (trace : ∀ q ∈ freeSupport D, longitudinal D q + physicalThermalSquare D q ≤
      A * logSize D.N^2 / (signedMass D * cdf D q^2)) :
    Integrable (fun q => Real.sqrt (physicalThermalSquare D q)) (freeMeasure D) ∧
    (∫ q, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D) ≤
      (4 * D.β + 2 * Real.sqrt A) * logSize D.N^2 / Real.sqrt (signedMass D) := by
  let M := signedMass D
  let L := logSize D.N
  let N : ℝ := D.N
  let δ := (1+N)⁻¹
  let F := fun q => Real.sqrt (physicalThermalSquare D q)
  let Q := freeQuantile D
  let ν := freeRanks D.s
  let B := (4 * D.β + 2 * Real.sqrt A * L) / Real.sqrt M
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hβ := D.positiveBeta
  have hM : 0 < M := by
    have hNpos : (0 : ℝ) < D.N := Nat.cast_pos.mpr D.positiveSize
    dsimp [M, signedMass, clockMass, fieldSpeed]
    positivity
  have hL : 1 ≤ L := by
    unfold L logSize
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by exact_mod_cast (show 1 ≤ 2 + D.N by omega))]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF : Measurable F := (reservedPhysicalThermalSquare_measurableV4 D hρ).sqrt
  have hBound (q : Level) : F q ≤ 2 := by
    let _ : IsProbabilityMeasure (replicaLaw D q) :=
      vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    have h := norm_integral_le_of_norm_le_const (μ := replicaLaw D q) (C := 4)
      (f := fun x => (overlap D.N x.2.1 x.2.2 - selfOverlap D q x.1)^2)
      (.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using thermalIntegrand_le D q x.1 x.2.1 x.2.2)
    have ht : physicalThermalSquare D q ≤ 4 :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, physicalThermalSquare, probReal_univ, mul_one] using h)
    exact (Real.sqrt_le_sqrt ht).trans_eq (by norm_num)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hFi : Integrable F (freeMeasure D) := Integrable.of_bound hF.aestronglyMeasurable 2
    (.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F q from Real.sqrt_nonneg _)]
      exact hBound q)
  refine ⟨hFi, ?_⟩
  have hQ : Measurable Q := parisiFreeQuantile_measurable D.profile.val D.s
  have hMap : ν.map Q = freeMeasure D := parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hsupp : ∀ᵐ w ∂ν, Q w ∈ freeSupport D := by
    have hm := (Measure.isClosed_support (μ := freeMeasure D)).measurableSet
    apply (ae_map_iff hQ.aemeasurable hm).mp
    rw [hMap]
    exact (freeMeasure D).support_mem_ae
  have hrank : ∀ᵐ w ∂ν, w ∈ Ioo 0 (1-D.s) :=
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo
  have hSqrt : Real.sqrt M ≤ D.β * (1+N) := by
    rw [← Real.sqrt_sq (show 0 ≤ D.β * (1+N) by positivity)]
    apply Real.sqrt_le_sqrt
    have hMass : M ≤ N * D.β^2 := by
      dsimp [M, N, signedMass, clockMass, fieldSpeed]
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) D.timeRange.2
    exact hMass.trans (by
      nlinarith only [sq_nonneg D.β, sq_nonneg (D.β * N), mul_nonneg (sq_nonneg D.β) hN])
  have hδMul : (1+N) * δ = 1 := mul_inv_cancel₀ (by positivity)
  have hp : ∀ᵐ w ∂ν, F (Q w) ≤ B * (δ+w)⁻¹ := by
    filter_upwards [hsupp, hrank] with w hq hw
    have hw' : 0 < δ+w := add_pos hδ hw.1
    have hDen : 0 < Real.sqrt M * (δ+w) := mul_pos (Real.sqrt_pos.2 hM) hw'
    change F (Q w) ≤ ((4 * D.β + 2 * Real.sqrt A * L) / Real.sqrt M) * (δ+w)⁻¹
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hDen]
    by_cases hsmall : w ≤ δ
    · have hs : Real.sqrt M * (δ+w) ≤ 2 * D.β := calc
        _ ≤ (D.β * (1+N)) * (δ+δ) :=
          mul_le_mul hSqrt (add_le_add_right hsmall δ) (by linarith) (by positivity)
        _ = 2 * D.β := by
          calc
            _ = D.β * ((1+N)*δ + (1+N)*δ) := by ring
            _ = _ := by rw [hδMul]; ring
      calc
        _ ≤ 2 * (2 * D.β) := mul_le_mul (hBound _) hs hDen.le (by norm_num)
        _ ≤ _ := by nlinarith only [mul_nonneg (Real.sqrt_nonneg A) (by linarith : 0 ≤ L)]
    · have hc : D.s + w ≤ cdf D (Q w) :=
        parisiFreeQuantile_printed_cumulative D.profile.val D.s
          ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num : (1/2 : ℝ) ≤ 1)⟩ hw
      have hc0 : 0 < cdf D (Q w) := (add_pos D.floorRange.1 hw.1).trans_le hc
      have hl : 0 ≤ longitudinal D (Q w) := integral_nonneg (fun _ => sq_nonneg _)
      have ht := Real.sqrt_le_sqrt ((le_add_of_nonneg_left
        (a := physicalThermalSquare D (Q w)) hl).trans (trace _ hq))
      change F (Q w) ≤ Real.sqrt (A * L^2 / (M * cdf D (Q w)^2)) at ht
      rw [Real.sqrt_div (mul_nonneg hA (sq_nonneg _)), Real.sqrt_mul hA, Real.sqrt_sq (by linarith : 0 ≤ L),
        Real.sqrt_mul hM.le, Real.sqrt_sq hc0.le] at ht
      have hfc := (le_div_iff₀ (mul_pos (Real.sqrt_pos.2 hM) hc0)).mp ht
      have hcut : δ+w ≤ 2 * cdf D (Q w) := by linarith [not_le.mp hsmall, D.floorRange.1]
      calc
        _ ≤ F (Q w) * (Real.sqrt M * (2 * cdf D (Q w))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcut (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        _ = 2 * (F (Q w) * (Real.sqrt M * cdf D (Q w))) := by ring
        _ ≤ 2 * (Real.sqrt A * L) := mul_le_mul_of_nonneg_left hfc (by norm_num)
        _ ≤ _ := by linarith
  obtain ⟨hi, hiPrice⟩ := reciprocal_integral δ D.s hδ D.floorRange.1.le
  have hδRatio : (δ+1)/δ = 2+N := by
    apply (div_eq_iff hδ.ne').2
    calc
      δ+1 = δ + (1+N)*δ := by rw [hδMul]
      _ = (2+N)*δ := by ring
  calc
    _ = ∫ w, F (Q w) ∂ν := by rw [← hMap, integral_map hQ.aemeasurable hF.aestronglyMeasurable]
    _ ≤ ∫ w, B * (δ+w)⁻¹ ∂ν :=
      integral_mono_ae ((hMap.symm ▸ hFi).comp_measurable hQ) (hi.const_mul B) hp
    _ = B * (∫ w, (δ+w)⁻¹ ∂ν) := integral_const_mul _ _
    _ ≤ B * Real.log ((δ+1)/δ) := mul_le_mul_of_nonneg_left hiPrice hB
    _ ≤ B * L := by rw [hδRatio]; exact mul_le_mul_of_nonneg_left (by dsimp [L, logSize]; linarith) hB
    _ ≤ _ := by
      change ((4 * D.β + 2 * Real.sqrt A * L) / Real.sqrt M) * L ≤
        (4 * D.β + 2 * Real.sqrt A) * L^2 / Real.sqrt M
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have he : 4 * D.β * L ≤ 4 * D.β * L^2 := by
        exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (by linarith) hL).trans_eq (by ring)) (by positivity)
      nlinarith only [he]

end SKUpper
