module
public import UActualClock
public import SKUpper.W.K_5_1b_position_4f2b54154564.Main
import all SKUpper.W.K_5_1b_budget_301713265583.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Filter MeasureTheory Set SKUpper QuantitativePaper
open scoped ENNReal

namespace SKSharp
noncomputable section

open private core_bounds from SKUpper.W.K_5_1b_budget_301713265583.Main

private theorem scalarTransportForUpper : ScalarTransportUpperStatement := by
  have hInv := observedPastIdentificationObservationInversion_of_deps
  have hTransfer := observedPastIdentificationUsualPastTransfer_of_deps
  have hConditional := SKUpper.W.K_I_6_3_1f87a26231da.main hInv
  have hContinuous := profileContinuity_of_deps
    (observedPastIdentification_of_deps hInv hTransfer hConditional)
  exact scalarTransportUpper_of_deps (quantileTangent_of_deps native.tangent
    (quantileTangentUnrestrictedScalarEndpoint_of_deps native.tangent hContinuous))

private theorem scalarCDFForUpper : ScalarReferenceComparisonRootInterpolationStatement := by
  have support := scalarReferenceComparisonReferenceSupport
  have control := SKUpper.W.K_I_3_2a_d9451d3442cc.main support
  have fourth := scalarReferenceShiftFourthMoment_of_deps control
    SKUpper.W.K_I_3_2c_8133e3dcb42a.main SKUpper.W.K_I_3_2d_cab38d6f4023.main
  have primitive := scalarReferenceComparisonPrimitiveCoercivity_of_deps control
    SKUpper.W.K_I_3_2b_d69f912b5134.main fourth scalarReferenceMultiplierLower
  exact scalarReferenceComparisonRootInterpolation_of_deps
    (scalarReferenceGrowth_of_deps support) primitive

private theorem scalarExcess_nonnegative (β : ℝ) (μ : Paper.ParisiMeasure) : 0 ≤ scalarExcess β μ := by
  rw [scalarExcess, ← FRSB.parisiMinimizer_value]
  exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal _ _ _)

theorem scalarSecantGeneral {β : ℝ} (hβ : 1 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Trial) (b : ℝ), D.β = β → 2 ≤ D.N →
      0 < D.ρ → ObjectiveAllowance D b →
      scalarExcess D.β D.profile.val ≤
        C * D.s^5 + D.β^2/4 * (D.ρ*b^2 + (1-D.ρ)*defect D) := by
  obtain ⟨C,hC,hclip⟩ := scalarFloor_sub_le_fifth β hβ
  refine ⟨C,hC,?_⟩
  intro D b hTemp hn hρ hallow
  subst β
  have hs : D.s ≤ 1 := by linarith [D.floorRange.2]
  let μ : Profile D.s := ⟨constrainedParisiMinimizer D.β D.s hs,
    constrainedParisiMinimizer_mem D.β D.s hs⟩
  let O := atProfile D μ
  have hle := (fieldMinimum_le_trial O).trans
    ((native.derivative O).2.1 D.timeRange (by norm_num) D.timeRange.2)
  change fieldMinimum O.N O.β O.ρ O.s ≤ fieldFunctional O.N O.β 1 O.s O.profile.val at hle
  rw [(native.endpoints O hn hβ).2] at hle
  have hfloor : fieldMinimum D.N D.β D.ρ D.s ≤ constrainedParisiValue D.β D.s := by
    rw [constrainedParisiValue_eq_minimum D.β D.s hs]
    exact hle
  have hfloorExcess := hclip D.s D.floorRange
  change constrainedParisiValue D.β D.s - constrainedParisiValue D.β 0 ≤ C * D.s^5
    at hfloorExcess
  rw [constrainedParisiValue_zero] at hfloorExcess
  have htangent := (native.secant D).2 hρ 1 ⟨D.timeRange.2,le_rfl⟩
  rw [(native.endpoints D hn hβ).2] at htangent
  have htrial := hallow.2
  unfold trialObjectiveExcess trialValue fieldSpeed at htrial
  unfold scalarExcess
  nlinarith only [hfloor,hfloorExcess,htangent,htrial]

theorem trialCenterAllowance (O : Trial) (μ : Profile O.s) (ho : Ordinary O)
    (hp : Penalized (atProfile O μ) (trialCenter O)) :
    ObjectiveAllowance (atProfile O μ)
      (Real.sqrt (rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O))) := by
  let D := atProfile O μ
  have hB : 0 ≤ rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) :=
    integral_nonneg fun _ => sq_nonneg _
  refine ⟨Real.sqrt_nonneg _,?_⟩
  rw [Real.sq_sqrt hB]
  have h := trialCenterCost O μ ho hp
  have hn : 0 ≤ fieldSpeed D.β D.ρ / 4 *
      (∫ q : Level, (expectedSelfOverlap D q - (q:ℝ))^2 ∂freeMeasure D) :=
    mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1) (by norm_num))
      (integral_nonneg fun _ => sq_nonneg _)
  exact le_trans (le_add_of_nonneg_right hn) h

theorem trialCenterImageExcess (O : Trial) (μ : Profile O.s) (ho : Ordinary O)
    (hp : Penalized (atProfile O μ) (trialCenter O)) (hρ : hardStart O.N ≤ O.ρ)
    (hn : 2 ≤ O.N) (ht : O.ρ ≤ 1/2) :
    let D := atProfile O μ
    scalarExcess O.β (imageProfile D) ≤
      2 * scalarExcess O.β D.profile.val +
        O.β^2 / 2 * rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) := by
  let D := atProfile O μ
  let b := Real.sqrt (rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O))
  have hb2 : b^2 = rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨G,M⟩ := trialCenterClock O D hρ hn ht hp
  have hM := trialCenterMismatch O μ ho hp
  rw [← hb2] at hM
  have hCore := (core_bounds scalarTransportForUpper
    (SKUpper.W.K_5_1b_position_4f2b54154564.main scalarTransportForUpper)
    D G M O.positiveBeta (Real.sqrt_nonneg _) hM).2.2
  have hE := scalarExcess_nonnegative O.β D.profile.val
  change scalarExcess O.β (imageProfile D) ≤ 2 * scalarExcess O.β D.profile.val +
    O.β^2 / 2 * rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O)
  rw [← hb2]
  nlinarith only [hCore,sq_nonneg (Real.sqrt (scalarExcess O.β D.profile.val) - O.β*b/2),
    Real.sq_sqrt hE]

theorem trialCenterBothExcesses {β : ℝ} (hβ : 1 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      scalarExcess β D.profile.val ≤ C * (pressureBudget n / ρ + defect D) ∧
      scalarExcess β (imageProfile D) ≤ C * (pressureBudget n / ρ + defect D) := by
  obtain ⟨C,hC,hsec⟩ := scalarSecantGeneral hβ
  have hβ0 := zero_lt_one.trans hβ
  let Q := C + β^2/4*(1018+1)
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨2*Q+β^2/2*1018,by positivity,?_⟩
  intro n hn ρ hρ hρ' O hnO hOrd μ hPen
  obtain ⟨hN,hB,hT,hF⟩ := hnO
  let D := atProfile O μ
  let b := Real.sqrt (rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O))
  have hb2 : b^2 = rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hDN : D.N = n := hN
  have hDB : D.β = β := hB
  have hDT : D.ρ = ρ := hT
  have hDF : D.s = scheduledFloor n β := hF
  have hN0 : 0 < n := by omega
  have hTime := (pow_pos (radius_pos hN0) 2).trans_le hρ
  have hρO : hardStart O.N ≤ O.ρ := by rwa [hN,hT]
  have hA := (centerScales O hρO).1
  have hA' : 1 ≤ ρ / hardStart n := by simpa [hN,hT] using hA
  have hP : 0 < pressureBudget n := pow_pos (radius_pos hN0) _
  have hDef : 0 ≤ defect D := vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hb : b^2 ≤ 1018 * (pressureBudget n / ρ) := by
    have hh := centerPaid O hρO
    rw [hN,hT,← hb2] at hh
    have hP' : (ρ/hardStart n)^(-(1/10000:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hA' (by norm_num)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hTime).2
    exact (mul_comm _ _).le.trans (hh.trans
      (by simpa only [mul_one,mul_assoc] using
        mul_le_mul_of_nonneg_left hP' (show 0 ≤ 1018*pressureBudget n by positivity)))
  have hFloor : D.s^5 ≤ pressureBudget n / ρ := by
    rw [hDF,scheduledFloor,div_pow]
    have he : (scheduledTilt n)^5 = pressureBudget n := tilt_five n
    rw [he]
    exact (div_le_self hP.le (one_le_pow₀ hβ.le)).trans
      ((le_div_iff₀ hTime).2 (mul_le_of_le_one_right hP.le (by linarith)))
  have hD : scalarExcess β D.profile.val ≤ Q * (pressureBudget n / ρ + defect D) := by
    have h := hsec D b hDB (hDN ▸ hn) (hDT.symm ▸ hTime) (trialCenterAllowance O μ hOrd hPen)
    rw [hDB,hDT] at h
    have hb0 := sq_nonneg b
    have hρ1 : ρ ≤ 1 := by linarith
    have hp0 : 0 ≤ pressureBudget n / ρ := div_nonneg hP.le hTime.le
    unfold Q
    nlinarith only [h,mul_le_mul_of_nonneg_left hFloor hC.le,
      mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hb0 hρ1).trans hb) (sq_nonneg β),
      mul_le_of_le_one_left hDef (by linarith : 1-ρ ≤ 1),
      mul_nonneg (sq_nonneg β) hDef, mul_nonneg hC.le hDef,
      mul_nonneg (sq_nonneg β) hp0,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hDef (by linarith : 1-ρ ≤ 1)) (sq_nonneg β)]
  have hI := trialCenterImageExcess O μ hOrd hPen hρO (hN ▸ hn) (hT ▸ hρ')
  rw [hB,← hb2] at hI
  change scalarExcess β D.profile.val ≤ _ ∧ scalarExcess β (imageProfile D) ≤ _
  have hTotal : 0 ≤ pressureBudget n / ρ + defect D := add_nonneg (div_nonneg hP.le hTime.le) hDef
  refine ⟨hD.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg β]) hTotal),?_⟩
  nlinarith only [hI,hD,mul_le_mul_of_nonneg_left hb (sq_nonneg β),mul_nonneg (sq_nonneg β) hDef]

def pressureWidth (D : Trial) : ℝ :=
  (pressureBudget D.N / D.ρ + defect D)^(1/5:ℝ)

theorem trialCenterCDFEnvelope {β : ℝ} (hβ : 1 < β) :
    ∃ Cwidth Ccdf : ℝ, 1 ≤ Cwidth ∧ 1 ≤ Ccdf ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let Δ := Cwidth * pressureWidth D
      (n:ℝ)⁻¹ ≤ Δ ∧ RootWidthComparison D Δ Ccdf := by
  obtain ⟨B,hB,hExcess⟩ := trialCenterBothExcesses hβ
  obtain ⟨C,hC,hCDF⟩ := scalarCDFForUpper β hβ
  let B' := max 1 (B^(1/5:ℝ))
  refine ⟨B',max 1 C,le_max_left _ _,le_max_left _ _,?_⟩
  intro n hn ρ hρ hρ₁ O hnO hOrd μ hPen
  let D := atProfile O μ
  let Δ := B' * pressureWidth D
  obtain ⟨hN,hβO,hTime,hFloor⟩ := hnO
  have hρO : hardStart O.N ≤ O.ρ := by rwa [hN,hTime]
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hρ0 := (pow_pos (radius_pos hn0) 2).trans_le hρ
  have hP : 0 < pressureBudget n := pow_pos (radius_pos hn0) _
  have hDef : 0 ≤ defect D := vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hbudget : 0 ≤ pressureBudget n / ρ + defect D := add_nonneg (div_nonneg hP.le hρ0.le) hDef
  have hWidth : pressureWidth D = (pressureBudget n / ρ + defect D)^(1/5:ℝ) := by
    unfold pressureWidth
    rw [show D.N = n from hN,show D.ρ = ρ from hTime]
  have hΔ (μ : Paper.ParisiMeasure) (he : scalarExcess β μ ≤ B * (pressureBudget n / ρ + defect D)) :
      rootWidthTerm β μ ≤ Δ := by
    refine (min_le_right _ _).trans ?_
    have he' := Real.rpow_le_rpow (scalarExcess_nonnegative β μ) he
      (show 0 ≤ (1/5:ℝ) by norm_num)
    rw [Real.mul_rpow hB.le hbudget] at he'
    unfold Δ
    rw [hWidth]
    exact he'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hbudget _))
  obtain ⟨hp,hi⟩ := hExcess n hn ρ hρ hρ₁ O ⟨hN,hβO,hTime,hFloor⟩ hOrd μ hPen
  have hPΔ := hΔ D.profile.val hp
  have hIΔ := hΔ (imageProfile D) hi
  have hWidthN : (n:ℝ)⁻¹ ≤ Δ := by
    have hNormalize : (pressureBudget n)^(1/5:ℝ) = scheduledTilt n := by
      unfold pressureBudget endpointWidth scheduledTilt
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    have hA : pressureBudget n ≤ pressureBudget n / ρ + defect D :=
      ((le_div_iff₀ hρ0).2 (mul_le_of_le_one_right hP.le (by linarith))).trans
        (le_add_of_nonneg_right hDef)
    calc
      _ ≤ scheduledTilt n := by
        unfold scheduledTilt
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = _ := hNormalize.symm
      _ ≤ pressureWidth D := by
        rw [hWidth]
        exact Real.rpow_le_rpow hP.le hA (by norm_num)
      _ ≤ Δ := le_mul_of_one_le_left (by rw [hWidth]; positivity) (le_max_left _ _)
  have hEnv (μ : Paper.ParisiMeasure) (hμ : rootWidthTerm β μ ≤ Δ) :
      RightCDFComparisonOn (Paper.parisiCDF μ) Δ (max 1 C) := by
    intro p hp
    obtain ⟨hlo,hhi⟩ := hCDF μ p hp
    have hm : 0 ≤ Paper.parisiCDF μ p := Paper.parisiCDF_nonneg μ p
    have hΔ0 : 0 ≤ Δ := by unfold Δ; rw [hWidth]; positivity
    refine ⟨hlo.trans ?_,hhi.trans ?_⟩
    · exact (mul_le_mul_of_nonneg_left (add_le_add_right hμ _) hC.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hp.1 hΔ0))
    · exact (mul_le_mul_of_nonneg_left (add_le_add_right hμ _) hC.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hm hΔ0))
  have hPhysical := hEnv D.profile.val hPΔ
  have hImage := hEnv (imageProfile D) hIΔ
  refine ⟨hWidthN,hPhysical,hImage,?_⟩
  intro q hq
  have hSup := penalizedClockSupport D (trialCenter O) (hN ▸ hn) (hTime ▸ hρ₁) hPen
  change expectedSelfOverlap D q ≤ 4 * max 1 C * (Paper.parisiCDF D.profile.val q + Δ)
  exact ((hSup.2.2.2.2.1 q hq).2.2.1).trans
    ((mul_le_mul_of_nonneg_left (hPhysical q q.property).2 (by norm_num)).trans_eq (by ring))

theorem pressureWidth_sq_over_floor {β : ℝ} (hβ : 1 < β) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
    ∀ ρ : ℝ, hardStart n ≤ ρ → ρ < 1 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      (pressureWidth D)^2 / D.s ≤ B := by
  obtain ⟨K,hK,hCoarse⟩ := middleCoarseDefect hβ
  have hβ0 := zero_lt_one.trans hβ
  refine ⟨β*(1+K)^(2/5:ℝ),by positivity,?_⟩
  filter_upwards [hCoarse,eventually_gt_atTop (0:ℕ)] with n hn hn0
  intro ρ hρ hρ₁ O hnO hOrd μ hPen
  let D := atProfile O μ
  let A := ρ / hardStart n
  have hT : D.ρ = ρ := hnO.2.2.1
  have hSize : D.N = n := hnO.1
  have hs : D.s = scheduledFloor n β := hnO.2.2.2
  have hStart : 0 < hardStart n := pow_pos (radius_pos hn0) 2
  have hTime := hStart.trans_le hρ
  have hA : 1 ≤ A := (one_le_div hStart).mpr hρ
  have hA' : A^(1/3:ℝ) ≤ A :=
    (Real.rpow_le_rpow_of_exponent_le hA (show (1/3:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hP : 0 < pressureBudget n := pow_pos (radius_pos hn0) _
  have hPA : pressureBudget n * A = ρ * hardStart n := by
    unfold A pressureBudget hardStart
    field_simp
  have hPρ : pressureBudget n / ρ ≤ hardStart n := by
    apply (div_le_iff₀ hTime).2
    have h := le_mul_of_one_le_right hP.le hA
    rwa [hPA,mul_comm] at h
  have hDef : defect D ≤ K * hardStart n := by
    apply (mul_le_mul_iff_right₀ hTime).mp
    have h := (hn ρ hρ hρ₁ O hnO hOrd μ hPen).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA' hP.le) hK.le)
    rw [hPA] at h
    linarith only [h]
  have hDef0 : 0 ≤ defect D := vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hPDef : 0 ≤ pressureBudget n / ρ + defect D :=
    add_nonneg (div_nonneg hP.le hTime.le) hDef0
  have hSum : pressureBudget n / ρ + defect D ≤ (1+K)*hardStart n := by
    linarith only [hPρ,hDef]
  have hNormalize : (hardStart n)^(2/5:ℝ) = scheduledTilt n := by
    unfold hardStart endpointWidth scheduledTilt
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  change (pressureWidth D)^2 / D.s ≤ _
  unfold pressureWidth
  rw [hSize,hT,hs,← Real.rpow_mul_natCast hPDef]
  norm_num
  calc
    _ ≤ ((1+K)*hardStart n)^(2/5:ℝ) / scheduledFloor n β :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow hPDef hSum (by norm_num)) (hs ▸ D.floorRange.1.le)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) hStart.le,hNormalize,scheduledFloor]
      have htilt : 0 < scheduledTilt n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) _
      field_simp

end
end SKSharp
