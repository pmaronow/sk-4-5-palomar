module
public import ShortThermalLater
public import ShortThermalTrace

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper
open scoped ENNReal

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
  {ν : Measure Level} [IsFiniteMeasure ν] {v C A G : ℝ}

private theorem weight_nonneg (v p : ℝ) : 0 ≤ weight v p := by
  unfold weight
  positivity

private theorem resolutionPrice_nonneg (hG : 0 ≤ G) :
    0 ≤ resolutionPrice D A G := by
  have hM : 0 ≤ clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  unfold resolutionPrice
  positivity

include hN ht

theorem integratedDifferenceKernel (hv : 0 < v) (hv1 : v ≤ 1) (hC : 0 ≤ C)
    (hν : CutoffMassBound ν v C) (hA : 0 < A) (hG : 0 ≤ G)
    (hMean : ∀ p : Level, expectedSelfOverlap D p ≤ G*max (p : ℝ) v)
    (hCDF : ∀ z ∈ Icc (v/2) 1, A*z ≤ cdf D z) :
    (∫ q in cutoffBand v, ∫ p in Iio q,
      |weight v p - weight v q| * max (p : ℝ) v *
        (|residualCovariance D p q q| + ∫ u in Ioi q, |residualCovariance D p q u| ∂ν) ∂ν ∂ν) ≤
      (4*C*(1+C)*√(resolutionPrice D A G)) * √(cutoffEnergy D ν v) * √(2*C/v) := by
  let K := √(resolutionPrice D A G)
  let W := fun p q : Level => |weight v p - weight v q| * max (p : ℝ) v *
        (|residualCovariance D p q q| + ∫ u in Ioi q, |residualCovariance D p q u| ∂ν)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have h0 (p q : Level) : 0 ≤ W p q := mul_nonneg
    (mul_nonneg (abs_nonneg _) (hv.le.trans (le_max_right _ _)))
    (add_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))
  have hW (q : Level) (hq : q ∈ cutoffBand v) (p : Level) (hp : p < q) :
      W p q ≤ (2*(1+C)*K) * cutoffAmplitude D v q /
        (√(max (p : ℝ) v) * (q : ℝ) * √(q : ℝ)) := by
    let B := 2*K * (cutoffAmplitude D v q / (√(max (p : ℝ) v)*(q : ℝ)*√(q : ℝ)))
    let m := |weight v p - weight v q| * max (p : ℝ) v
    have hB : 0 ≤ B := by
      have hq0 : 0 ≤ (q : ℝ) := q.property.1
      have hA0 := cutoffAmplitude_nonneg D hv q
      unfold B
      positivity
    have hpoint (u : Level) (hu : q ≤ u) :
        m * |residualCovariance D p q u| ≤ B :=
      weightDifference_physical hN ht hv hp hu hq hA hG (hMean p) hCDF
    have hmo : 0 ≤ m := mul_nonneg (abs_nonneg _) (hv.le.trans (le_max_right _ _))
    have hmass : ν.real (Ioi q) ≤ C :=
      (measureReal_mono (subset_univ _)).trans (cutoffMass_total hν hv1)
    have hi : (∫ u in Ioi q, m * |residualCovariance D p q u| ∂ν) ≤ B*C := by
      calc
        _ ≤ ∫ _ in Ioi q, B ∂ν :=
          setIntegral_mono_of_nonneg (fun _ _ => mul_nonneg hmo (abs_nonneg _))
            (fun u hu => hpoint u hu.le) (integrable_const _)
        _ = B*ν.real (Ioi q) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hmass hB
    calc
      W p q = m * |residualCovariance D p q q| +
          ∫ u in Ioi q, m * |residualCovariance D p q u| ∂ν := by
        unfold W m
        rw [mul_add, integral_const_mul]
      _ ≤ B+B*C := add_le_add (hpoint q le_rfl) hi
      _ = _ := by unfold B; ring
  have h := integrateDifferenceEnvelope hv hv1 hC hν
    (K := 2*(1+C)*K) (by positivity) (cutoffAmplitudeMemLp D hN ht hv 2)
    (cutoffAmplitude_nonneg D hv) W h0 hW
  rw [← cutoffEnergy_eq_band D ν hv] at h
  exact h.trans_eq (by unfold K; ring)

theorem integratedCommonKernel (hv : 0 < v) (hv1 : v ≤ 1) (hC : 0 ≤ C)
    (hν : CutoffMassBound ν v C) (hA : 0 < A) (hG : 0 ≤ G)
    (hMean : ∀ p : Level, expectedSelfOverlap D p ≤ G*max (p : ℝ) v)
    (hCDF : ∀ z ∈ Icc (v/2) 1, A*z ≤ cdf D z) :
    (∫ q in cutoffBand v, ∫ u in Ioi q, ∫ p in Iio q,
      weight v p * ((u : ℝ)-p) * |residualCovariance D p q u| ∂ν ∂ν ∂ν) ≤
      (6*C^2*√(resolutionPrice D A G)/√v) * √(cutoffEnergy D ν v) * √C := by
  let W := fun p q u : Level =>
    weight v p * max ((u : ℝ)-p) 0 * |residualCovariance D p q u|
  have h0 (p q u : Level) : 0 ≤ W p q u :=
    mul_nonneg (mul_nonneg (weight_nonneg _ _) (le_max_right _ _)) (abs_nonneg _)
  have hW (q : Level) (hq : q ∈ cutoffBand v) (u : Level) (hu : q < u) (p : Level) (hp : p < q) :
      W p q u ≤ √(resolutionPrice D A G) * cutoffAmplitude D v q /
        (max (p : ℝ) v * √(max (p : ℝ) v) * √(u : ℝ)) := by
    have hpu := hp.trans hu
    unfold W cutoffAmplitude
    rw [max_eq_left (sub_nonneg.mpr (show (p : ℝ) ≤ (u : ℝ) from hpu.le))]
    exact (commonWeight_physical hN ht hv hp.le hu.le hpu (hq.trans hu.le) hA hG (hMean p) hCDF)
      |>.trans_eq (by ring)
  have h := integrateCommonEnvelope hv hv1 hC hν (Real.sqrt_nonneg _) (cutoffAmplitudeMemLp D hN ht hv 2)
    (cutoffAmplitude_nonneg D hv) W h0 hW
  rw [← cutoffEnergy_eq_band D ν hv] at h
  refine (le_of_eq ?_).trans h
  apply setIntegral_congr_fun (cutoffBand_measurable v)
  intro q _
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  apply setIntegral_congr_fun measurableSet_Iio
  intro p hp
  have hpu : (p : ℝ) ≤ (u : ℝ) := ((show p < q from hp).trans hu).le
  simp only [W, max_eq_left (sub_nonneg.mpr hpu)]

theorem integratedLaterEnvelope (hv : 0 < v) (hv1 : v ≤ 1) (hC : 0 ≤ C)
    (hν : CutoffMassBound ν v C) {K : ℝ} (hK : 0 ≤ K)
    (W : Level → ℝ) (h0 : ∀ p ∈ cutoffBand v, 0 ≤ W p)
    (hW : ∀ p ∈ cutoffBand v, W p ≤ K*max (p : ℝ) v*√(longitudinal D p)) :
    (∫ p in cutoffBand v, weight v p * W p ∂ν) ≤
      K * √(cutoffEnergy D ν v) * √(2*C/v) := by
  let f := cutoffAmplitude D v
  have hf := cutoffAmplitudeMemLp D hN ht hv 2 (ν := ν)
  have hi : IntegrableOn (fun p => K*(f p/(p : ℝ))) (cutoffBand v) ν := by
    have h := ((hf.integrable_mul (cutoffInvMemLp hv 2)).const_mul K)
      |>.integrableOn (s := cutoffBand v)
    apply h.congr_fun _ (cutoffBand_measurable _)
    intro p hp
    simp only [f, Pi.mul_apply, max_eq_left (show v ≤ (p : ℝ) from hp), div_eq_mul_inv]
  have hPoint (p : Level) (hp : p ∈ cutoffBand v) : weight v p * W p ≤ K*(f p/(p : ℝ)) := by
    have hP : 0 < (p : ℝ) := hv.trans_le hp
    have hθ := taperBounds hv (le_refl (p : ℝ))
    have hsq : (taper v p)^2 ≤ taper v p := pow_le_of_le_one hθ.1 hθ.2.2 (by decide)
    refine (mul_le_mul_of_nonneg_left (hW p hp) (weight_nonneg _ _)).trans ?_
    calc
      _ = K*((taper v p)^2 * √(longitudinal D p)/(p : ℝ)) := by
        unfold weight
        rw [max_eq_left (show v ≤ (p : ℝ) from hp)]
        field_simp [hP.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)) hP.le) hK
  calc
    _ ≤ ∫ p in cutoffBand v, K*(f p/(p : ℝ)) ∂ν :=
      setIntegral_mono_of_nonneg (fun p hp => mul_nonneg (weight_nonneg _ _) (h0 p hp)) hPoint hi
    _ = K*(∫ p in cutoffBand v, f p/(p : ℝ) ∂ν) := integral_const_mul _ _
    _ ≤ _ := by
      have h := inv_weighted_integral hv hv1 hC hν hf (cutoffAmplitude_nonneg D hv)
      rw [← cutoffEnergy_eq_band D ν hv] at h
      exact (mul_le_mul_of_nonneg_left h hK).trans_eq (mul_assoc _ _ _).symm

theorem diagonalFuturePrice (hv : 0 < v) {p u : Level} (hvp : v ≤ (p : ℝ)) (hpu : p < u)
    (hA : 0 < A) (hG : 0 ≤ G)
    (hMean : expectedSelfOverlap D p ≤ G*max (p : ℝ) v)
    (hCDF : ∀ z ∈ Icc (v/2) 1, A*z ≤ cdf D z) :
    weight v p * ((u : ℝ)-p) * residualVariance D p u ≤
      resolutionPrice D A G / ((p : ℝ)*(u : ℝ)^2) := by
  let P := (p : ℝ)
  let U := (u : ℝ)
  let δ := U - P
  let M := clockMass D.N D.β D.ρ
  let K := resolutionPrice D A G
  have hM : 0 < M := by
    unfold M clockMass fieldSpeed
    exact mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) ht)
  have hP : 0 < P := hv.trans_le hvp
  have hU : 0 < U := hP.trans hpu
  have hδ : 0 < δ := sub_pos.mpr hpu
  have he : max (p : ℝ) v = P := max_eq_left hvp
  have ha : 0 < M*(A*U)^2*δ := mul_pos (mul_pos hM (sq_pos_of_pos (mul_pos hA hU))) hδ
  have hV := (residualVariance_clock hN ht hpu hA (fun z hz hz' =>
    hCDF z ⟨(show v/2 ≤ U/2 by linarith [hvp.trans hpu.le]).trans hz,hz'.trans u.property.2⟩)).trans
      (mul_le_mul_of_nonneg_left hMean (div_nonneg (by norm_num) ha.le))
  have hR : residualVariance D p u ≤ K*P/(U^2*δ) := hV.trans_eq (by
    rw [he]
    change 34560/(M*(A*U)^2*δ)*(G*P) = (34560*G/(M*A^2))*P/(U^2*δ)
    field_simp [hM.ne', hA.ne', hU.ne', hδ.ne'])
  have hθ := taperBounds hv (le_refl P)
  have hθsq : (taper v P)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hθ.1 hθ.2.2 2
  have hK : 0 ≤ K := resolutionPrice_nonneg D hG
  refine (mul_le_mul_of_nonneg_left hR (mul_nonneg (weight_nonneg _ _) hδ.le)).trans ?_
  calc
    _ = (taper v P)^2 * (K/(P*U^2)) := by
      rw [weight, he]
      change (taper v P)^2/P^2*δ*(K*P/(U^2*δ)) = _
      field_simp [hP.ne', hU.ne', hδ.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_right hθsq (by positivity : 0 ≤ K/(P*U^2))).trans_eq (one_mul _)

theorem integratedDiagonalFuture (hv : 0 < v) (hv1 : v ≤ 1) (hC : 0 ≤ C)
    (hν : CutoffMassBound ν v C) (hA : 0 < A) (hG : 0 ≤ G)
    (hMean : ∀ p : Level, expectedSelfOverlap D p ≤ G*max (p : ℝ) v)
    (hCDF : ∀ z ∈ Icc (v/2) 1, A*z ≤ cdf D z) :
    (∫ p in cutoffBand v, ∫ u in Ioi p, weight v p * ((u : ℝ)-p) *
      residualVariance D p u ∂ν ∂ν) ≤ 4*C^2 * resolutionPrice D A G / v := by
  let K := resolutionPrice D A G
  let f := fun p u : Level => weight v p * ((u : ℝ)-p) * residualVariance D p u
  have hK : 0 ≤ K := resolutionPrice_nonneg D hG
  have h0 (p u : Level) (hpu : p < u) : 0 ≤ f p u :=
    mul_nonneg (mul_nonneg (weight_nonneg _ _) (sub_nonneg.mpr (show (p:ℝ) ≤ u from hpu.le)))
      (residualVariance_nonneg D p u)
  have hP (p : Level) (hp : p ∈ cutoffBand v) :
      (∫ u in Ioi p, f p u ∂ν) ≤ 2*C*K*((p : ℝ)^2)⁻¹ := by
    let B := K/(p : ℝ)
    have hp0 : 0 < (p : ℝ) := hv.trans_le hp
    have hB : 0 ≤ B := div_nonneg hK hp0.le
    have hi : IntegrableOn (fun u : Level => B*((u : ℝ)^2)⁻¹) (Ioi p) ν := by
      apply (((cutoffInvSquareMemLp (ν := ν) hp0 1).integrable le_rfl).const_mul B)
        |>.integrableOn.congr_fun _ measurableSet_Ioi
      intro u hu
      simp only [max_eq_left (show (p : ℝ) ≤ (u : ℝ) from hu.le)]
    calc
      _ ≤ ∫ u in Ioi p, B*((u : ℝ)^2)⁻¹ ∂ν := by
        apply setIntegral_mono_of_nonneg (fun u hu => h0 p u hu) _ hi
        intro u hu
        exact (diagonalFuturePrice D hN ht hv hp hu hA hG (hMean p) hCDF).trans_eq (by
          unfold B K
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring)
      _ = B * (∫ u in Ioi p, ((u : ℝ)^2)⁻¹ ∂ν) := integral_const_mul _ _
      _ ≤ B*(2*C/(p : ℝ)) :=
        mul_le_mul_of_nonneg_left (after_invSquare hv hp hC hν) hB
      _ = _ := by unfold B; ring
  have hi : IntegrableOn (fun p : Level => 2*C*K*((p : ℝ)^2)⁻¹) (cutoffBand v) ν := by
    apply (((cutoffInvSquareMemLp (ν := ν) hv 1).integrable le_rfl).const_mul (2*C*K))
      |>.integrableOn.congr_fun _ (cutoffBand_measurable _)
    intro p hp
    simp only [max_eq_left (show v ≤ (p : ℝ) from hp)]
  calc
    _ ≤ ∫ p in cutoffBand v, 2*C*K*((p : ℝ)^2)⁻¹ ∂ν :=
      setIntegral_mono_of_nonneg
        (fun p _ => setIntegral_nonneg measurableSet_Ioi (h0 p)) hP hi
    _ = (2*C*K) * (∫ p in cutoffBand v, ((p : ℝ)^2)⁻¹ ∂ν) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left (cutoffBand_invSquare hv hv1 hC hν)
      (by positivity : 0 ≤ 2*C*K)).trans_eq (by unfold K; ring)

theorem integratedDiagonalMissing (hv : 0 < v) (hv1 : v ≤ 1)
    (hν : CutoffMassBound ν v C) :
    (∫ p in cutoffBand v, ∫ u in Ioi p, weight v p * residualVariance D p u ∂ν ∂ν) ≤
      C/v^2 * cutoffEnergy D ν v := by
  let B := (v^2)⁻¹
  let f := cutoffAmplitude D v
  have hB : 0 ≤ B := inv_nonneg.mpr (sq_nonneg _)
  have hJ (p : Level) : 0 ≤ longitudinal D p := native_longitudinal_nonneg D p
  have hP (p : Level) (_hp : p ∈ cutoffBand v) :
      (∫ u in Ioi p, weight v p * residualVariance D p u ∂ν) ≤ C*B*(f p)^2 := by
    have hω : weight v p ≤ B * (taper v p)^2 := by
      change (taper v p)^2/(max (p:ℝ) v)^2 ≤ _
      rw [div_eq_mul_inv, mul_comm B]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (sq_pos_of_pos hv) (pow_le_pow_left₀ hv.le (le_max_right _ _) 2)) (sq_nonneg _)
    have hs : weight v p * longitudinal D p ≤ B*(f p)^2 := by
      refine (mul_le_mul_of_nonneg_right hω (hJ p)).trans_eq ?_
      dsimp only [f, cutoffAmplitude]
      rw [mul_pow, Real.sq_sqrt (hJ p)]
      ring
    calc
      _ ≤ ∫ _ in Ioi p, B*(f p)^2 ∂ν := by
        apply setIntegral_mono_of_nonneg
          (fun u _ => mul_nonneg (weight_nonneg _ _) (residualVariance_nonneg D p u)) _
          (integrable_const _)
        intro u hu
        refine (mul_le_mul_of_nonneg_left (residualVariance_le hN ht hu.le)
          (weight_nonneg _ _)).trans ?_
        rwa [longitudinal_eq_native]
      _ = ν.real (Ioi p) * (B * (f p)^2) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        ((measureReal_mono (subset_univ _)).trans (cutoffMass_total hν hv1))
        (mul_nonneg hB (sq_nonneg _))).trans_eq (by ring)
  have hi := (cutoffAmplitudeMemLp D hN ht hv 2 (ν := ν)).integrable_sq.const_mul (C*B)
  calc
    _ ≤ ∫ p in cutoffBand v, C*B*(f p)^2 ∂ν :=
      setIntegral_mono_of_nonneg (fun p _ => setIntegral_nonneg measurableSet_Ioi fun u _ =>
        mul_nonneg (weight_nonneg _ _) (residualVariance_nonneg D p u)) hP hi.integrableOn
    _ = _ := by rw [integral_const_mul, ← cutoffEnergy_eq_band D ν hv]; unfold B; ring

theorem integratedCommonMissing (hv : 0 < v) (hv1 : v ≤ 1) (hC : 0 ≤ C)
    (hν : CutoffMassBound ν v C) :
    (∫ q in cutoffBand v, ∫ u in Ioi q, ∫ p in Iio q,
      weight v p * |residualCovariance D p q u| ∂ν ∂ν ∂ν) ≤ C^2/v^2 * cutoffEnergy D ν v := by
  let B := (v^2)⁻¹
  let f := cutoffAmplitude D v
  let F := ∫ p, f p ∂ν
  let W := fun p q u : Level => weight v p * |residualCovariance D p q u|
  have hB : 0 ≤ B := inv_nonneg.mpr (sq_nonneg _)
  have hf := cutoffAmplitudeMemLp D hN ht hv 2 (ν := ν)
  have hfi := hf.integrable (by norm_num)
  have hf0 (q : Level) : 0 ≤ f q := cutoffAmplitude_nonneg D hv q
  have hF0 : 0 ≤ F := integral_nonneg hf0
  have h0 (p q u : Level) : 0 ≤ W p q u := mul_nonneg (weight_nonneg _ _) (abs_nonneg _)
  have hF : F = ∫ p in cutoffBand v, f p ∂ν := by
    rw [← integral_indicator (cutoffBand_measurable _)]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ cutoffBand v
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp]
      exact cutoffAmplitude_zero D hv (le_of_not_ge hp)
  have hFs : F ≤ √(cutoffEnergy D ν v)*√C := by
    rw [hF, cutoffEnergy_eq_band D ν hv]
    exact band_weighted_integral hv1 hν hf hf0
  have hP (q u : Level) (hu : q < u) :
      (∫ p in Iio q, W p q u ∂ν) ≤ B*f q*F := by
    have hbq : 0 ≤ B*f q := mul_nonneg hB (hf0 _)
    calc
      _ ≤ ∫ p in Iio q, (B*f q)*f p ∂ν := by
        apply setIntegral_mono_of_nonneg (fun p _ => h0 _ _ _) _
          (hfi.const_mul _).integrableOn
        intro p hp
        exact (missingClock_physical hN ht hv hp.le hu.le).trans_eq (by unfold B f cutoffAmplitude; ring)
      _ = B*f q * (∫ p in Iio q, f p ∂ν) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hfi (.of_forall hf0)) hbq
  have hU (q : Level) : (∫ u in Ioi q, ∫ p in Iio q, W p q u ∂ν ∂ν) ≤ (C*B*F)*f q := by
    calc
      _ ≤ ∫ _ in Ioi q, B*f q*F ∂ν :=
        setIntegral_mono_of_nonneg
          (fun u _ => setIntegral_nonneg measurableSet_Iio fun p _ => h0 _ _ _)
          (hP q) (integrable_const _)
      _ = ν.real (Ioi q)*(B*f q*F) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        ((measureReal_mono (subset_univ _)).trans (cutoffMass_total hν hv1))
        (mul_nonneg (mul_nonneg hB (hf0 q)) hF0)).trans_eq (by ring)
  have hI : 0 ≤ cutoffEnergy D ν v := integral_nonneg fun _ => sq_nonneg _
  calc
    _ ≤ ∫ q in cutoffBand v, (C*B*F)*f q ∂ν :=
      setIntegral_mono_of_nonneg (fun q _ => setIntegral_nonneg measurableSet_Ioi fun u _ =>
        setIntegral_nonneg measurableSet_Iio fun p _ => h0 _ _ _) (fun q _ => hU q)
        (hfi.const_mul _).integrableOn
    _ = C*B*(F*F) := by rw [integral_const_mul, ← hF]; ring
    _ ≤ C*B*(√(cutoffEnergy D ν v)*√C)*(√(cutoffEnergy D ν v)*√C) := by
      rw [mul_assoc (C*B)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hFs hFs hF0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (mul_nonneg hC hB)
    _ = _ := by
      rw [mul_assoc (C*B), ← pow_two, mul_pow, Real.sq_sqrt hI, Real.sq_sqrt hC]
      unfold B
      ring

def laterPlantedCost (ν : Measure Level) (p : Level) (f : Level → ℝ)
    (F : Level → Level → ℝ) : ℝ :=
  |∫ ω, longitudinalResidual D p ω * weightedPlantedScore D f ω ∂Path.law D| +
    ∫ t in Ioi p, |∫ ω, ((Path.law D)[longitudinalResidual D p | Path.past D t] ω) *
      weightedPlantedScore D (F t) ω ∂Path.law D| ∂ν

omit hN ht in
theorem laterPlantedCost_nonneg (ν : Measure Level) (p : Level) (f : Level → ℝ)
    (F : Level → Level → ℝ) : 0 ≤ laterPlantedCost D ν p f F :=
  add_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)

theorem laterPlantedCost_bound (hv : 0 < v) (hv1 : v ≤ 1) (hν : CutoffMassBound ν v C)
    (hG : 0 ≤ G) (p : Level) {f : Level → ℝ} {F : Level → Level → ℝ}
    (hf : Measurable f) (hF : ∀ t > p, Measurable (F t))
    (hfb : ∀ q, |f q| ≤ G*max (p : ℝ) v)
    (hFb : ∀ t > p, ∀ q, |F t q| ≤ G*max (p : ℝ) v)
    (hf0 : ∀ q ∉ cutoffBand v, f q = 0)
    (hF0 : ∀ t > p, ∀ q ∉ cutoffBand v, F t q = 0) :
    laterPlantedCost D ν p f F ≤ (2*G*(1+C)*√(bandScoreEnergy D v)) *
      max (p : ℝ) v * √(longitudinal D p) := by
  let K := G*max (p : ℝ) v
  let B := 2*K * √(longitudinal D p) * √(bandScoreEnergy D v)
  have hK : 0 ≤ K := mul_nonneg hG (hv.le.trans (le_max_right _ _))
  have hB : 0 ≤ B := by positivity
  have hA := plantedPairing_longitudinal_bound D hN ht hf hK hfb hf0 p
  have hP (t : Level) (hpt : p < t) :
      |∫ ω, ((Path.law D)[longitudinalResidual D p | Path.past D t] ω) *
        weightedPlantedScore D (F t) ω ∂Path.law D| ≤ B :=
    plantedPairing_projection_bound D hN ht (hF t hpt) hK (hFb t hpt) (hF0 t hpt) hpt.le
  have hi : (∫ t in Ioi p, |∫ ω, ((Path.law D)[longitudinalResidual D p | Path.past D t] ω) *
        weightedPlantedScore D (F t) ω ∂Path.law D| ∂ν) ≤ C*B := by
    calc
      _ ≤ ∫ _ in Ioi p, B ∂ν :=
        setIntegral_mono_of_nonneg (fun _ _ => abs_nonneg _) hP (integrable_const _)
      _ = ν.real (Ioi p)*B := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((measureReal_mono (subset_univ _)).trans (cutoffMass_total hν hv1)) hB
  unfold laterPlantedCost
  exact (add_le_add hA hi).trans_eq (by unfold B K; ring)

end
end SKSharp.Thermal
