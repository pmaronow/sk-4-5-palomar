module
public import ULongBand
public import UNativeNearRetained
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical

namespace SKSharp.UpperFlank
noncomputable section

open private bandBorel from LowBands
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c (P_prob)

def nativeLongKeep (D : Trial) (i : ℕ) (far : ℝ) : Set Level :=
  (nativeNearRetained D i far ∩ freeSupport D) ∩
    {q : Level | (q:ℝ) ≤ (3*far+1)*bandValue D.s i}

def nativeLongDiscard (D : Trial) (i : ℕ) (far : ℝ) : Set Level :=
  (nativeNearRetained D i far ∩ freeSupport D) ∩
    {q : Level | (3*far+1)*bandValue D.s i < (q:ℝ)}

theorem hardNear_measurable {D : Trial} (clock : VarianceClockGeometry D) (i : ℕ) (far : ℝ) :
    MeasurableSet (hardNear D i far) :=
  (bandBorel D i).inter (measurableSet_le
    (measurable_subtype_coe.comp clock.2.2.2.2.1.monotone.measurable) measurable_const)

theorem nativeLongKeep_measurable {D : Trial} (clock : VarianceClockGeometry D) {i : ℕ} {far : ℝ}
    (hDel : MeasurableSet (nativeNearDeleted D i far)) :
    MeasurableSet (nativeLongKeep D i far) ∧ MeasurableSet (nativeLongDiscard D i far) := by
  have hp : MeasurableSet (physicalInterior : Set Level) := measurable_subtype_coe measurableSet_Ioo
  have hs : MeasurableSet (freeSupport D) := Measure.isClosed_support.measurableSet
  have hN := (((hardNear_measurable clock i far).inter hp).diff hDel).inter hs
  exact ⟨hN.inter (measurableSet_le measurable_subtype_coe measurable_const),
    hN.inter (measurableSet_lt measurable_const measurable_subtype_coe)⟩

theorem responseFactor_abs_le_one {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D) :
    |responseFactor D| ≤ 1 := by
  have hN₀ : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hN₁ : 1 ≤ (D.N:ℝ) := by exact_mod_cast (show 1 ≤ D.N by omega)
  have hm₀ : 0 ≤ ((D.N:ℝ)-1)/D.N := div_nonneg (sub_nonneg.mpr hN₁) hN₀.le
  have hm₁ : ((D.N:ℝ)-1)/D.N ≤ 1 := (div_le_one₀ hN₀).2 (sub_le_self _ zero_le_one)
  have hi : 0 ≤ incidentVariance D := clock.2.1.le
  have hs := clock.2.2.1
  have hd : incidentVariance D ≤ scalarSpeed D :=
    le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (clock.1.1.le) : 0 ≤ fieldSpeed D.β D.ρ)
  have ha₀ : 0 ≤ incidentVariance D/scalarSpeed D := div_nonneg hi hs.le
  have ha₁ : incidentVariance D/scalarSpeed D ≤ 1 := (div_le_one₀ hs).2 hd
  rw [responseFactor,mul_div_assoc,abs_of_nonneg (mul_nonneg hm₀ ha₀)]
  exact (mul_le_of_le_one_right hm₀ ha₁).trans hm₁

theorem eventual_near_inverseSize :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → (n:ℝ)⁻¹ ≤ ρ/4 := by
  obtain ⟨N,hN⟩ := native.decay 0 (3/5) (1/4) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  intro ρ hρ
  have hn₀ : 0 < n := by omega
  have hN₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have h := (hN n (by omega)).2
  simp only [Real.rpow_zero,one_mul] at h
  have hPow : (n:ℝ)⁻¹ = hardStart n*(n:ℝ)^(-(3/5:ℝ)) := by
    unfold hardStart endpointWidth
    rw [← Real.rpow_natCast,← Real.rpow_mul hN₀.le,← Real.rpow_add hN₀,← Real.rpow_neg_one]
    norm_num
  rw [hPow]
  have hS : 0 ≤ hardStart n := sq_nonneg _
  exact ((mul_le_mul_of_nonneg_left h hS).trans_eq (by ring)).trans
    (div_le_div_of_nonneg_right hρ (by norm_num))

theorem integratedVariance_le_measureReal (D : Trial) (η : Measure Level) [IsFiniteMeasure η] :
    integratedVariance D η ≤ η.real univ := by
  let _ := P_prob D
  have hV (q : Level) : varianceIntegrand D q ≤ 1 := by
    have hP (z : Sample D) : centeredSelf D q z^2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (actualCenteredSelf_abs_le D q z)
    have hInt := integral_mono_of_nonneg (μ:=physicalLaw D)
      (.of_forall fun z => sq_nonneg (centeredSelf D q z)) (integrable_const (1:ℝ)) (.of_forall hP)
    change (∫ z, centeredSelf D q z^2 ∂physicalLaw D) ≤ 1
    simpa only [integral_const,probReal_univ,one_smul] using hInt
  exact (integral_mono_of_nonneg (.of_forall fun q => integral_nonneg fun _ => sq_nonneg _)
    (integrable_const (1:ℝ)) (.of_forall hV)).trans_eq (by simp only [integral_const,smul_eq_mul,mul_one])

theorem nativeLongDiscard_price {D : Trial} (hN : 2 ≤ D.N) (hβ : 1 < D.β)
    (hρ : hardStart D.N ≤ D.ρ) (ht : D.ρ ≤ 1/2) (hs : D.s = scheduledFloor D.N D.β)
    (i : ℕ) (far : ℝ) (hMeas : MeasurableSet (nativeLongDiscard D i far))
    (hMismatch : ∀ η : Measure Level, η ≤ freeMeasure D →
      D.ρ*(∫ q : Level, |expectedSelfOverlap D q-(q:ℝ)| ∂η) ≤
        D.ρ*rampWeight D.N*Real.sqrt (η.real univ)) :
    let A := D.ρ/hardStart D.N
    D.ρ*integratedVariance D ((freeMeasure D).restrict (nativeLongDiscard D i far)) ≤
      D.β*(pressureBudget D.N*A^(-(1/500:ℝ))) := by
  intro A
  let η := (freeMeasure D).restrict (nativeLongDiscard D i far)
  let v := bandValue D.s i
  let f := fun q : Level => |expectedSelfOverlap D q-(q:ℝ)|
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := by unfold η; infer_instance
  have hη : η ≤ freeMeasure D := Measure.restrict_le_self
  have hF : Measurable f := ((QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)).measurable.sub measurable_subtype_coe).abs
  have hρ₀ := (sq_pos_of_pos (radius_pos D.positiveSize)).trans_le hρ
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hV : ∀ᵐ q ∂η, v ≤ f q := (ae_restrict_mem hMeas).mono fun q hq => by
    obtain ⟨⟨⟨⟨hqN,_⟩,_⟩,hqS⟩,hqCut⟩ := hq
    have hm := (mean_le_three_varianceMap D hN ht hqS).trans (mul_le_mul_of_nonneg_left hqN.2
      (by norm_num : (0:ℝ) ≤ 3))
    change (3*far+1)*v < (q:ℝ) at hqCut
    change expectedSelfOverlap D q ≤ 3*(far*v) at hm
    exact (show v ≤ - (expectedSelfOverlap D q-(q:ℝ)) by nlinarith only [hm,hqCut])
      |>.trans (neg_le_abs _)
  have hInt : Integrable f η := Integrable.of_bound hF.aestronglyMeasurable 1 (.of_forall fun q => by
    have hm := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n:=D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at hm
    change ‖(|expectedSelfOverlap D q-(q:ℝ)| : ℝ)‖ ≤ 1
    rw [Real.norm_of_nonneg (abs_nonneg _),abs_le]
    exact ⟨by linarith only [hm.1,q.property.2],by linarith only [hm.2,q.property.1]⟩)
  have hMass : v*η.real univ ≤ ∫ q, f q ∂η := by
    have h := integral_mono_ae (integrable_const v) hInt hV
    simpa only [integral_const,smul_eq_mul,mul_comm] using h
  have hηmass : η.real univ ≤ 1 := by
    have hU := hη univ
    rw [freeMeasure,QuantitativeFollowup.parisiFreeMeasure_univ] at hU
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hU).trans ?_
    rw [ENNReal.toReal_ofReal (show 0 ≤ 1-D.s by linarith only [D.floorRange.2])]
    linarith only [D.floorRange.1]
  have hSqrt : Real.sqrt (η.real univ) ≤ 1 := (Real.sqrt_le_sqrt hηmass).trans_eq Real.sqrt_one
  have hDisc : D.ρ*η.real univ ≤ rampWeight D.N/v := by
    apply (le_div_iff₀ hv).2
    calc
      _ = D.ρ*(v*η.real univ) := by ring
      _ ≤ D.ρ*(∫ q, f q ∂η) := mul_le_mul_of_nonneg_left hMass hρ₀.le
      _ ≤ _ := (hMismatch η hη).trans ((mul_le_of_le_one_right
        (mul_nonneg hρ₀.le (by unfold rampWeight; positivity)) hSqrt).trans
        (mul_le_of_le_one_left (by unfold rampWeight; positivity) (ht.trans (by norm_num))))
  have hvf : scheduledFloor D.N D.β ≤ v := hs ▸ long_clock_band_floor D i
  have hN₀ : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hN₁ : 1 ≤ (D.N:ℝ) := by exact_mod_cast D.positiveSize
  have hSF : 0 < scheduledFloor D.N D.β := div_pos (Real.rpow_pos_of_pos hN₀ _) D.positiveBeta
  have hR : 0 ≤ rampWeight D.N := by unfold rampWeight; positivity
  have hA := centerScales D hρ
  refine (mul_le_mul_of_nonneg_left (integratedVariance_le_measureReal D η) hρ₀.le).trans
    (hDisc.trans ((div_le_div_of_nonneg_left hR hSF hvf).trans ?_))
  calc
    rampWeight D.N/scheduledFloor D.N D.β = D.β*(D.N:ℝ)^(-(71/25:ℝ)) := by
      unfold rampWeight scheduledFloor scheduledTilt
      rw [div_div_eq_mul_div,mul_comm _ D.β,mul_div_assoc,← Real.rpow_sub hN₀]
      norm_num
    _ ≤ D.β*((D.N:ℝ)^(-(4/5:ℝ)+ -(1/500))) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)) (zero_le_one.trans hβ.le)
    _ ≤ _ := by
      rw [Real.rpow_add hN₀,← radius_four,show (radius D.N)^4=pressureBudget D.N from rfl]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hA.1) hA.2.1 (by norm_num))
        (show 0 ≤ (radius D.N)^4 from pow_nonneg (radius_pos D.positiveSize).le _))
        (zero_le_one.trans hβ.le)

end
end SKSharp.UpperFlank
