module
public import UVarianceAssembly
public import UTrialObjective

@[expose] public section

open Set MeasureTheory Filter SKUpper

namespace SKSharp
noncomputable section

set_option maxHeartbeats 1800000

def EarlyHighNearVariance (β far : ℝ) : Prop :=
  ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ,
    hardStart n ≤ ρ → ρ < scheduledTilt n → L < ρ/hardStart n →
    ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)) →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      ρ*integratedVariance D ((freeMeasure D).restrict (highNearLevels D A far)) ≤
        C*(pressureBudget n*A^(-(1/10000:ℝ)))+ρ*defect D/4

def NativeHighNearVariance (β : ℝ) (K : Constants β) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (D : Trial) (_hN : D.N = n) (hβ : D.β = β),
      SectionFive D (hβ.symm ▸ K) .middle →
      let A := D.ρ/hardStart n
      D.ρ*integratedVariance D ((freeMeasure D).restrict (highNearLevels D A K.far)) ≤
        C*(pressureBudget n*A^(-(1/10000:ℝ)))+D.ρ*defect D/4

def StableBridgeResidualVariance (β far : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ,
    hardStart n ≤ ρ → stableStart n < ρ → ρ < scheduledTilt n →
    ρ/hardStart n > (radius n)^(-(7/20:ℝ)) →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      ρ*integratedVariance D ((freeMeasure D).restrict (lowNearLevels D (rankCut A) (3*far))ᶜ) ≤
        C*(pressureBudget n*A^(-(1/10000:ℝ)))+ρ*defect D/2

theorem summableTrials_of_physicalResiduals {β : ℝ} (hβ : 1 < β)
    (hEarly : ∀ far : ℝ, 1 ≤ far → EarlyHighNearVariance β far)
    (hMid : ∀ K : Constants β, NativeHighNearVariance β K)
    (hBridge : ∀ far : ℝ, 1 ≤ far → StableBridgeResidualVariance β far) :
    SummableTrials β := by
  obtain ⟨f₁,hf₁,farEarly⟩ := actualEarlyFar hβ
  obtain ⟨f₂,b,hf₂,hb,farMid⟩ := nativeMiddleFarAttainment hβ
  let K : Constants β := {
    tiltLimit := β/4
    scalarCost := 1
    cutoff := 1
    far := max f₁ f₂
    rootFactor := 1
    reserveFraction := 1
    guardFraction := 1
    lagFraction := 1
    middleFraction := 1
    defectFactor := b+1
    regularFactor := 1
    tiltRange := ⟨by positivity,le_rfl⟩
    positive := ⟨by norm_num,by norm_num,(zero_lt_one.trans_le hf₁).trans_le (le_max_left _ _),
      by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by positivity,by norm_num⟩
  }
  have hK₁ : f₁ ≤ K.far := le_max_left _ _
  have hK₂ : f₂ ≤ K.far := le_max_right _ _
  have hKb : b ≤ K.defectFactor := le_add_of_nonneg_right zero_le_one
  have hKfar : 1 ≤ K.far := hf₁.trans hK₁
  obtain ⟨L,C₁,hL,hC₁,nearEarly⟩ := hEarly K.far hKfar
  obtain ⟨C₂,hC₂,nearMid⟩ := hMid K
  obtain ⟨C₃,hC₃,nearBridge⟩ := hBridge K.far hKfar
  obtain ⟨Csmall,hCsmall,small⟩ := boundedRelativeMiddleVariance hβ hL
  obtain ⟨Clow,hClow,low⟩ := lowNearVariance_penalized hβ
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (zero_le_one.trans hKfar))
  have hβ₀ := zero_lt_one.trans hβ
  let c := C₁+C₂+C₃+Csmall+Clow+2
  have hc : 0 < c := by unfold c; positivity
  let B := max (5*β^2/4) (β^2/2*(1018+c+1))
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < 5*β^2/4) (le_max_left _ _)
  have hT : Tendsto scheduledTilt atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 4/25)).comp tendsto_natCast_atTop_atTop
  refine ⟨1/10000,B,by norm_num,hB,?_⟩
  filter_upwards [eventually_ge_atTop 2,hT.eventually_lt_const (lt_min (by norm_num : (0:ℝ)<1/2) (half_pos hβ₀)),
    stableTrial hβ,thermalTrial hβ,farEarly K hK₁,farMid K hK₂ hKb,nearEarly,nearMid,nearBridge,small,low,
    eventually_middleStart_le_of_late (show 0 < K.cutoff by norm_num [K])] with
    n hn ht hStable hThermal hFarEarly hFarMid hNearEarly hNearMid hNearBridge hSmall hLow hMiddle
  intro ρ hρ hρ₁
  have hn₀ : 0 < n := by omega
  have hρ₀ := (pow_pos (radius_pos hn₀) 2).trans_le hρ
  have hA : 1 ≤ ρ/hardStart n := (one_le_div (pow_pos (radius_pos hn₀) 2)).2 hρ
  have hFloor : scheduledFloor n β ∈ Ioc (0:ℝ) (1/2) :=
    ⟨div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) _) hβ₀,
      (div_le_iff₀ hβ₀).mpr ((ht.trans_le (min_le_right _ _)).le.trans_eq (by ring))⟩
  obtain ⟨O,hN,hβO,hρO,hFloorO,hOrd⟩ := native.attainment n β ρ (scheduledFloor n β) hn hβ
    ⟨hρ₀.le,hρ₁.le⟩ hFloor
  have hO : AtTimeSumNode n β ρ O := ⟨hN,hβO,hρO,hFloorO⟩
  let A := ρ/hardStart n
  let P := pressureBudget n*A^(-(1/10000:ℝ))
  have hP : 0 ≤ P := mul_nonneg (pow_nonneg (radius_pos hn₀).le 4)
    (Real.rpow_nonneg (zero_le_one.trans hA) _)
  change ∃ D : Trial, AtTimeSumNode n β ρ D ∧
    fieldFunctional D.N D.β D.ρ D.s D.profile.val-timeSumMinimum n β ρ+
      ρ*(β^2/4*defect D) ≤ B*pressureBudget n*A^(-(1/10000:ℝ))
  rw [mul_assoc]
  by_cases hStableTime : scheduledTilt n ≤ ρ
  · refine ⟨O,hO,?_⟩
    have hMin : timeSumMinimum n β ρ = fieldFunctional O.N O.β O.ρ O.s O.profile.val := by
      rw [← ordinary_fieldMinimum_eq O hOrd,hN,hβO,hρO,hFloorO]
      rfl
    have h := hStable O hN hβO hFloorO (hρO.symm ▸ hStableTime) (hρO.symm ▸ hρ₁) hOrd
    rw [hρO] at h
    have h' : ρ*defect O ≤ 5*P := by simpa only [P,A,mul_assoc] using h
    rw [hMin,sub_self,zero_add]
    exact (show ρ*(β^2/4*defect O) ≤ (5*β^2/4)*P by
      linarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg β)]).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)
  have hρS : ρ < scheduledTilt n := lt_of_not_ge hStableTime
  have hρHalf := (hρS.trans (ht.trans_le (min_le_left _ _))).le
  have hLowCoef : pressureBudget n*A^(-(1/5000:ℝ)) ≤ P :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num))
      (pow_nonneg (radius_pos hn₀).le _)
  have hAssemble (D : Trial) (hNode : AtTimeSumNode n β ρ D) (F : ℝ → ℝ) (hPen : Penalized D F)
      (hClock : VarianceClockGeometry D) (hMass : VarianceClockMassTransport D)
      (a : ℝ)
      (hHi : ρ*integratedVariance D ((freeMeasure D).restrict (highNearLevels D A K.far)) ≤
        a*P+ρ*defect D/4)
      (hFar : ρ*integratedVariance D ((freeMeasure D).restrict (farLevels D K.far)) ≤
        P*(defectRatio D)^(2/9:ℝ)) :
      ρ*integratedVariance D (freeMeasure D) ≤ (Clow+5/4+a)*P+ρ*defect D/2 := by
    have hParts := mul_le_mul_of_nonneg_left
      (wholeVariance_le_of_physicalPieces (hNode.1.symm ▸ hn) (hNode.2.2.1.symm ▸ hρHalf)
        hClock hMass A K.far) hρ₀.le
    have hF := hFar.trans (farDefect_pay hn₀ hNode.1 hNode.2.2.1 hρ)
    have hLo := (hLow ρ hρ D hNode F hPen).trans (mul_le_mul_of_nonneg_left hLowCoef hClow.le)
    rw [mul_add,mul_add] at hParts
    linear_combination hParts+hF+hLo+hHi
  have hFinish (Q : Trial) (hQ : AtTimeSumNode n β ρ Q) (hOrdQ : Ordinary Q)
      (μ : Profile Q.s) (F : ℝ → ℝ) (hPen : Penalized (atProfile Q μ) F)
      (hCost : ρ*rankDistanceSq Q.s (canonicalFreeRank Q) F ≤ 1018*P)
      (hV : ρ*integratedVariance (atProfile Q μ) (freeMeasure (atProfile Q μ)) ≤
        c*P+ρ*defect (atProfile Q μ)/2) :
      fieldFunctional (atProfile Q μ).N (atProfile Q μ).β (atProfile Q μ).ρ (atProfile Q μ).s
        (atProfile Q μ).profile.val-timeSumMinimum n β ρ+ρ*(β^2/4*defect (atProfile Q μ)) ≤ B*P := by
    have hTh := hThermal (atProfile Q μ) F hQ.1 hQ.2.1 hQ.2.2.2 hPen
    have hρQ : (atProfile Q μ).ρ = ρ := hQ.2.2.1
    rw [hρQ] at hTh
    exact (penalizedTrialObjective_price Q hQ hOrdQ μ F hPen hCost hTh hV).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hP)
  have hprescribed (hV : ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      ρ*integratedVariance (atProfile O μ) (freeMeasure (atProfile O μ)) ≤
        c*P+ρ*defect (atProfile O μ)/2) :
      ∃ D : Trial, AtTimeSumNode n β ρ D ∧
        fieldFunctional D.N D.β D.ρ D.s D.profile.val-timeSumMinimum n β ρ+
          ρ*(β^2/4*defect D) ≤ B*P := by
    have htime : hardStart O.N ≤ O.ρ := by rwa [hN,hρO]
    obtain ⟨μ,hPen⟩ := native.contact.1 O (trialCenter O) (hρO.symm ▸ hρ₀) (centerValid O htime).1
    have hCost := centerPaid O htime
    rw [hN,hρO] at hCost
    exact ⟨atProfile O μ,hO,hFinish O hO hOrd μ (trialCenter O) hPen hCost (hV μ hPen)⟩
  by_cases hLowTime : A ≤ L
  · apply hprescribed
    intro μ hPen
    have h := hSmall ρ hρ hρ₁ hLowTime O hO hOrd μ hPen
    have hDef : 0 ≤ ρ*defect (atProfile O μ) := mul_nonneg hρ₀.le
      (QuantitativePaper.vectorInterpolationDefect_nonneg O.positiveSize μ.val O.s O.β
        (oldTime O) (oldTimeBound O))
    have hC : Csmall ≤ c := by unfold c; linarith only [hC₁,hC₂,hC₃,hClow]
    linarith only [h,mul_le_mul_of_nonneg_right hC hP,hDef]
  by_cases hEarlyTime : A ≤ (radius n)^(-(7/20:ℝ))
  · apply hprescribed
    intro μ hPen
    have hD : AtTimeSumNode n β ρ (atProfile O μ) := hO
    obtain ⟨hClock,hMass⟩ := trialCenterClock O (atProfile O μ) (hN.symm ▸ hρO.symm ▸ hρ)
      (hN.symm ▸ hn) (hρO.symm ▸ hρHalf) hPen
    have h := hAssemble (atProfile O μ) hD (trialCenter O) hPen hClock hMass C₁
      (hNearEarly ρ hρ hρS (lt_of_not_ge hLowTime) hEarlyTime O hO hOrd μ hPen)
      (hFarEarly ρ hρ hρS.le hEarlyTime O hO hOrd μ hPen)
    have hC : Clow+5/4+C₁ ≤ c := by unfold c; linarith only [hC₂,hC₃,hCsmall]
    exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_right hC hP) _)
  by_cases hMiddleTime : ρ ≤ stableStart n
  · obtain ⟨Q,hQ,hOrdQ,μ,hPen,hFive,hDist,hFar⟩ :=
      hFarMid ρ ⟨hMiddle ρ (lt_of_not_ge hEarlyTime),hMiddleTime⟩
    let D := atProfile Q μ
    let K' : Constants D.β := hQ.2.1.symm ▸ K
    obtain ⟨hClock,hMass⟩ := nativeFarInputs.transport D K' .middle hFive
    have hNear' := hNearMid D hQ.1 hQ.2.1 hFive
    have hρQ : D.ρ = ρ := hQ.2.2.1
    rw [hρQ] at hNear'
    have hWhole := hAssemble D hQ (middleCenter Q) hPen hClock hMass C₂ hNear' hFar
    have hC : Clow+5/4+C₂ ≤ c := by unfold c; linarith only [hC₁,hC₃,hCsmall]
    have hV := hWhole.trans (add_le_add_left (mul_le_mul_of_nonneg_right hC hP) _)
    have hCost : ρ*rankDistanceSq Q.s (canonicalFreeRank Q) (middleCenter Q) ≤ 1018*P :=
      ((mul_le_mul_of_nonneg_left hDist hρ₀.le).trans (nativeMiddleCenterPaid hn₀ hρ hρ₁.le)).trans
        (le_mul_of_one_le_left hP (by norm_num))
    exact ⟨D,hQ,hFinish Q hQ hOrdQ μ (middleCenter Q) hPen hCost hV⟩
  apply hprescribed
  intro μ hPen
  let D := atProfile O μ
  let S := lowNearLevels D (rankCut A) (3*K.far)
  have hL₀ := (hLow ρ hρ D hO (trialCenter O) hPen).trans (mul_le_mul_of_nonneg_left hLowCoef hClow.le)
  have hR₀ := hNearBridge ρ hρ (lt_of_not_ge hMiddleTime) hρS (lt_of_not_ge hEarlyTime) O hO hOrd μ hPen
  have hInt := (physicalTraceDecompositionV3 D hPen.1).varianceIntegrable
  have heq : integratedVariance D ((freeMeasure D).restrict S)+integratedVariance D ((freeMeasure D).restrict Sᶜ)
      = integratedVariance D (freeMeasure D) := integral_add_compl (lowNearLevels_measurable D _ _) hInt
  have hC : Clow+C₃ ≤ c := by unfold c; linarith only [hC₁,hC₂,hCsmall]
  linarith only [hL₀,hR₀,congrArg (fun x => ρ*x) heq,mul_le_mul_of_nonneg_right hC hP]

end
end SKSharp
