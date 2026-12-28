module
public import Upper

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section

private theorem ordinaryShellForUpper : OrdinaryShellStatement := by
  have support := scalarReferenceComparisonReferenceSupport
  have control := SKUpper.W.K_I_3_2a_d9451d3442cc.main support
  have fourth := scalarReferenceShiftFourthMoment_of_deps control
    SKUpper.W.K_I_3_2c_8133e3dcb42a.main SKUpper.W.K_I_3_2d_cab38d6f4023.main
  have primitive := scalarReferenceComparisonPrimitiveCoercivity_of_deps control
    SKUpper.W.K_I_3_2b_d69f912b5134.main fourth scalarReferenceMultiplierLower
  have root := scalarReferenceComparisonRootInterpolation_of_deps
    (scalarReferenceGrowth_of_deps support) primitive
  have rank := ordinaryShellRankSum_of_deps
    (SKUpper.W.K_2_2_1_446142faf83e.main root ordinaryShellRankVarianceNative)
    SKUpper.W.K_2_2_2_a720817f5bb7.main
  have excess := ordinaryScalarExcess_of_deps native.endpoints native.derivative native.secant
    native.attainment native.tilt
  have young := SKUpper.W.K_2_2_3_688a16908952.main rank excess
  exact ordinaryShell_of_deps young (SKUpper.W.K_2_2_4_d6abb1e96de8.main young excess)

private theorem variance_le_defect (D : Trial) (hρ : 0 < D.ρ) :
    integratedVariance D (freeMeasure D) ≤ defect D := by
  rw [(physicalTraceDecompositionV3 D hρ).defect_eq]
  have hthermal : 0 ≤ ∫ q, thermalSquare D q ∂freeMeasure D :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hmismatch : 0 ≤ ∫ q : Level, (expectedSelfOverlap D q - (q:ℝ))^2 ∂freeMeasure D :=
    integral_nonneg fun _ => sq_nonneg _
  linarith only [hthermal, hmismatch]

private theorem halfTimeTrial_eq (D B : Trial)
    (hN : B.N = D.N) (hβ : B.β = D.β) (hρ : B.ρ = D.ρ/2) (hs : B.s = D.s)
    (htime : D.ρ/2 ∈ Icc (0:ℝ) 1) :
    atProfile (atFieldTime D (D.ρ/2) htime) (hs ▸ B.profile) = B := by
  cases D
  cases B
  dsimp only at hN hβ hρ hs
  subst_vars
  rfl

theorem halfBaseDefect {n : ℕ} {β ρ : ℝ} (hn : 0 < n) (hβ : 1 < β)
    (hρ : hardStart n ≤ ρ) :
    baseDefect n β (ρ/2) ≤ 2 * (hardStart n * (ρ / hardStart n)^(-(2/3:ℝ))) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hstart : 0 < hardStart n := pow_pos (radius_pos hn) _
  have hρ0 := hstart.trans_le hρ
  have hA : 0 < ρ / hardStart n := div_pos hρ0 hstart
  have hclock : (n:ℝ)*ρ/2 ≤ clockMass n β (ρ/2) := by
    unfold clockMass fieldSpeed
    have hsq : 1 ≤ β^2 := one_le_pow₀ hβ.le
    nlinarith only [mul_le_mul_of_nonneg_right hsq (mul_nonneg hn0.le hρ0.le)]
  unfold baseDefect
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hclock (by norm_num)).trans ?_
  have he : (n:ℝ) * ρ / 2 = ((n:ℝ) * hardStart n) * (ρ / hardStart n) / 2 := by
    field_simp
  rw [he,Real.div_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 2),
    Real.mul_rpow (by positivity) hA.le,div_eq_mul_inv]
  have hr : ((n:ℝ) * hardStart n)^(-(2/3:ℝ)) = hardStart n := by
    unfold hardStart endpointWidth
    rw [← Real.rpow_mul_natCast hn0.le,
      show (n:ℝ) * (n:ℝ)^(-(1/5:ℝ) * (2:ℕ)) =
        (n:ℝ)^(1:ℝ) * (n:ℝ)^(-(1/5:ℝ) * (2:ℕ)) by rw [Real.rpow_one],
      ← Real.rpow_add hn0, ← Real.rpow_mul hn0.le]
    norm_num
  rw [hr, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),mul_comm (hardStart n * (ρ / hardStart n)^(-(2/3:ℝ)))]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : -(-(2/3:ℝ)) ≤ 1))

theorem middleCoarseDefect {β : ℝ} (hβ : 1 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, hardStart n ≤ ρ → ρ < 1 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
        ρ * defect (atProfile O μ) ≤
          C * (pressureBudget n * (ρ / hardStart n)^(1/3:ℝ)) := by
  obtain ⟨C,hC,N,_,hShell⟩ := ordinaryShellForUpper β hβ
  refine ⟨2*C+2036,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  intro ρ hρ hρ1 O hO hOrd μ hPen
  obtain ⟨hN,hb,ht,hs⟩ := hO
  have hnpos : 0 < n := by omega
  have ha : 0 < hardStart n := pow_pos (radius_pos hnpos) _
  have ht0 := ha.trans_le hρ
  have hρO : hardStart O.N ≤ O.ρ := by rwa [hN,ht]
  let A := ρ / hardStart n
  have hA : 1 ≤ A := (one_le_div ha).mpr hρ
  have hA0 := zero_lt_one.trans_le hA
  let D := atProfile O μ
  let b := Real.sqrt (rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O))
  have hdist : 0 ≤ rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) :=
    integral_nonneg fun _ => sq_nonneg _
  have hb2 : b^2 = rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) :=
    Real.sq_sqrt hdist
  have hCap := centerPrice O hρO
  rw [hN,ht] at hCap
  have hB : b^2 ≤ 1018 * (hardStart n * A^(-(2/3:ℝ))) := by
    refine (hb2.trans_le hCap).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) ha.le) (by norm_num)
  have hallow : ObjectiveAllowance D b := by
    refine ⟨Real.sqrt_nonneg _,?_⟩
    have hMin := ordinary_fieldMinimum_eq O hOrd
    have hPenalty := hPen.2.2 O.profile
    change trialValue D + fieldSpeed O.β O.ρ / 4 *
        rankDistanceSq O.s (canonicalFreeRank D) (trialCenter O) ≤
      trialValue O + fieldSpeed O.β O.ρ / 4 *
        rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) at hPenalty
    change trialValue D - fieldMinimum O.N O.β O.ρ O.s ≤
      fieldSpeed O.β O.ρ / 4 * b^2
    rw [hMin,hb2]
    change trialValue D - trialValue O ≤ _
    have hPos : 0 ≤ fieldSpeed O.β O.ρ / 4 *
        rankDistanceSq O.s (canonicalFreeRank D) (trialCenter O) :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) O.timeRange.1) (by norm_num))
        (integral_nonneg fun _ => sq_nonneg _)
    linarith only [hPenalty,hPos]
  have hHalf : ρ/2 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  obtain ⟨B,hBN,hBB,hBt,hBs,hOrdB⟩ :=
    native.attainment n β (ρ/2) O.s (by omega) hβ hHalf
      ⟨O.floorRange.1, O.floorRange.2⟩
  have hHalfD : D.ρ / 2 ∈ Icc (0:ℝ) 1 := by change O.ρ / 2 ∈ Icc (0:ℝ) 1; rwa [ht]
  let profileB : Profile D.s := hBs ▸ B.profile
  let Dhalf := atProfile (atFieldTime D (D.ρ/2) hHalfD) profileB
  have hData : Dhalf = B := by
    have htime : B.ρ = D.ρ / 2 := by change B.ρ = O.ρ / 2; rw [ht,hBt]
    exact halfTimeTrial_eq D B (hBN.trans hN.symm) (hBB.trans hb.symm) htime hBs hHalfD
  have hSec := halfTimeSecant_of_deps native.derivative native.secant D b hHalfD profileB
    (show D.ρ ∈ Ioo (0:ℝ) 1 by change O.ρ ∈ Ioo (0:ℝ) 1; rw [ht]; exact ⟨ht0,hρ1⟩)
    hallow (show Ordinary Dhalf from hData ▸ hOrdB)
  change defect D ≤ defect Dhalf + 2*b^2 at hSec
  rw [hData] at hSec
  have hwin : hardStart B.N / 2 ≤ B.ρ := by rw [hBN,hBt]; linarith
  have hShellB := (hShell B hBB (by omega) (hBs.trans (hs.trans (congrArg (fun j => scheduledFloor j β) hBN).symm))).2.2 hwin hOrdB
  have hPad : defect B ≤ paddedDefect B := le_add_of_nonneg_right (sq_nonneg _)
  have hBase := halfBaseDefect hnpos hβ hρ
  have hBound := hPad.trans hShellB.2
  rw [hBN,hBt] at hBound
  have hBound := hBound.trans (mul_le_mul_of_nonneg_left hBase hC.le)
  have hDef : defect D ≤ (2*C+2036) * (hardStart n * A^(-(2/3:ℝ))) := by
    linarith only [hSec,hBound,hB]
  refine (mul_le_mul_of_nonneg_left hDef ht0.le).trans_eq ?_
  have htime : ρ = hardStart n * A := (mul_div_cancel₀ _ ha.ne').symm
  have hPow : A * A^(-(2/3:ℝ)) = A^(1/3:ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one A]
    rw [← Real.rpow_add hA0]
    norm_num
  calc
    ρ * ((2*C+2036) * (hardStart n * A^(-(2/3:ℝ)))) =
        (2*C+2036) * ((hardStart n)^2 * (A * A^(-(2/3:ℝ)))) := by rw [htime]; ring
    _ = (2*C+2036) * (pressureBudget n * A^(1/3:ℝ)) := by
      rw [hPow]; unfold pressureBudget hardStart; ring

theorem boundedRelativeMiddleVariance {β L : ℝ} (hβ : 1 < β) (hL : 1 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, hardStart n ≤ ρ → ρ < 1 → ρ / hardStart n ≤ L →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
        ρ * integratedVariance (atProfile O μ) (freeMeasure (atProfile O μ)) ≤
          K * (pressureBudget n * (ρ / hardStart n)^(-(1/10000:ℝ))) := by
  obtain ⟨C,hC,hCoarse⟩ := middleCoarseDefect hβ
  let e : ℝ := 1/3 + 1/10000
  refine ⟨C*L^e,by positivity,?_⟩
  filter_upwards [hCoarse,eventually_gt_atTop (0:ℕ)] with n hN hn
  intro ρ hρ hρ1 hA O hO hOrd μ hPen
  have ht0 := (pow_pos (radius_pos hn) 2).trans_le hρ
  have hTime : 0 < (atProfile O μ).ρ := by change 0 < O.ρ; rwa [hO.2.2.1]
  have hAbs : ρ * integratedVariance (atProfile O μ) (freeMeasure (atProfile O μ)) ≤
        ρ * defect (atProfile O μ) :=
    mul_le_mul_of_nonneg_left (variance_le_defect _ hTime) ht0.le
  refine (hAbs.trans (hN ρ hρ hρ1 O hO hOrd μ hPen)).trans ?_
  let A := ρ / hardStart n
  have hA0 : 0 < A := div_pos ht0 (pow_pos (radius_pos hn) _)
  change C * (pressureBudget n * A^(1/3:ℝ)) ≤ C*L^e * (pressureBudget n * A^(-(1/10000:ℝ)))
  rw [show (1/3:ℝ) = e + -(1/10000:ℝ) by unfold e; ring,Real.rpow_add hA0]
  have hPow : A^e ≤ L^e := Real.rpow_le_rpow hA0.le hA (show 0 ≤ e by unfold e; norm_num)
  calc
    _ = A^e * (C * (pressureBudget n * A^(-(1/10000:ℝ)))) := by ring
    _ ≤ L^e * (C * (pressureBudget n * A^(-(1/10000:ℝ)))) :=
      mul_le_mul_of_nonneg_right hPow (by unfold pressureBudget; positivity)
    _ = _ := by ring

def LargeRelativeMiddleVariance (β α : ℝ) : Prop :=
  ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ ρ : ℝ, hardStart n ≤ ρ → ρ < scheduledTilt n → L < ρ / hardStart n →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      ρ * integratedVariance D (freeMeasure D) ≤ C * pressureBudget n *
        ((ρ / hardStart n)^(-(1/5000:ℝ)) +
          (endpointWidth n)^(1/200:ℝ) * (defectRatio D)^α)

private theorem endpointSaving (n : ℕ) :
    (endpointWidth n)^(1/200:ℝ) = (n:ℝ)^(-(1/1000:ℝ)) := by
  unfold endpointWidth
  rw [← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

theorem middleVariance_of_largeRelative {β α : ℝ} (hβ : 1 < β) (hα : α ≤ 1)
    (h : LargeRelativeMiddleVariance β α) : MiddleVariance β := by
  obtain ⟨L,C,hL,hC,hLarge⟩ := h
  obtain ⟨B,hB,hSmall⟩ := boundedRelativeMiddleVariance hβ hL
  have hDecay : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/1000:ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/1000:ℝ))).comp tendsto_natCast_atTop_atTop
  refine ⟨B+2*C,by positivity,?_⟩
  filter_upwards [hLarge,hSmall,eventually_gt_atTop (0:ℕ),
    hDecay.eventually_lt_const (show 0 < 1/(2*C) by positivity)] with n hLarge hSmall hn hDecayN
  intro ρ hρ htilt O hNode hOrd μ hPen
  let D := atProfile O μ
  let A := ρ / hardStart n
  let P := pressureBudget n
  have hN1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hP : 0 < P := pow_pos (radius_pos hn) _
  have hA : 1 ≤ A := (one_le_div (pow_pos (radius_pos hn) 2)).mpr hρ
  have hA0 := zero_lt_one.trans_le hA
  have hDN : D.N = n := hNode.1
  have hDρ : D.ρ = ρ := hNode.2.2.1
  have hρ1 : ρ < 1 := htilt.trans_le (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num))
  have hD : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hρ0 := (pow_pos (radius_pos hn) 2).trans_le hρ
  have hW : 0 ≤ ρ * defect D := mul_nonneg hρ0.le hD
  have hGate : 0 ≤ P * A^(-(1/10000:ℝ)) := by positivity
  change ρ * integratedVariance D (freeMeasure D) ≤
    (B+2*C) * (P * A^(-(1/10000:ℝ))) + ρ * defect D / 2
  by_cases hAL : A ≤ L
  · have hBound := (hSmall ρ hρ hρ1 hAL O hNode hOrd μ hPen).trans
      (mul_le_mul_of_nonneg_right (by linarith : B ≤ B+2*C) hGate)
    exact hBound.trans (le_add_of_nonneg_right (div_nonneg hW (by norm_num)))
  have hAmax : A ≤ n := by
    have hh : hardStart O.N ≤ O.ρ := by rwa [hNode.1,hNode.2.2.1]
    have h := (centerScales O hh).2.1
    rwa [hNode.1,hNode.2.2.1] at h
  have hE : (endpointWidth n)^(1/200:ℝ) ≤ A^(-(1/10000:ℝ)) := by
    rw [endpointSaving]
    refine (Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num : -(1/1000:ℝ) ≤ -(1/10000:ℝ))).trans ?_
    exact Real.rpow_le_rpow_of_nonpos hA0 hAmax (by norm_num)
  have hCut : C * (endpointWidth n)^(1/200:ℝ) ≤ 1/2 := by
    rw [endpointSaving]
    exact (mul_le_mul_of_nonneg_left hDecayN.le hC.le).trans_eq (by field_simp)
  have hX : 1 ≤ defectRatio D := by
    unfold defectRatio
    rw [hDN,hDρ]
    exact le_add_of_nonneg_right (div_nonneg hW hP.le)
  have hXpow : (defectRatio D)^α ≤ defectRatio D := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hX hα)
  have hFeed : C * P * ((endpointWidth n)^(1/200:ℝ) * (defectRatio D)^α) ≤
      C * (P * A^(-(1/10000:ℝ))) + ρ * defect D / 2 := by
    calc
      _ ≤ C * P * ((endpointWidth n)^(1/200:ℝ) * defectRatio D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXpow (by unfold endpointWidth; positivity))
          (mul_nonneg hC.le hP.le)
      _ = C * (P * (endpointWidth n)^(1/200:ℝ)) +
          C * (endpointWidth n)^(1/200:ℝ) * (ρ * defect D) := by
        unfold defectRatio
        rw [hDN,hDρ]
        change C * P * ((endpointWidth n)^(1/200:ℝ) * (1 + ρ * defect D / P)) = _
        field_simp [hP.ne']
      _ ≤ _ := by
        apply add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hP.le) hC.le)
        exact (mul_le_mul_of_nonneg_right hCut hW).trans_eq (by ring)
  have hFirst : C * P * A^(-(1/5000:ℝ)) ≤ C * (P * A^(-(1/10000:ℝ))) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hP.le) hC.le
  have hLarge := hLarge ρ hρ htilt (lt_of_not_ge hAL) O hNode hOrd μ hPen
  change ρ * integratedVariance D (freeMeasure D) ≤ C * P *
    (A^(-(1/5000:ℝ)) + (endpointWidth n)^(1/200:ℝ) * (defectRatio D)^α) at hLarge
  rw [mul_add] at hLarge
  linarith only [hLarge,hFirst,hFeed,mul_nonneg hB.le hGate]

end
end SKSharp
