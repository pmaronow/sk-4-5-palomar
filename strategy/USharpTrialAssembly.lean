module
public import UPaidMiddle
public import URobustStable
public import UTrialTimeTransfer

@[expose] public section

open Set MeasureTheory Filter SKUpper

namespace SKSharp
noncomputable section

private theorem bridgeScale {n : ℕ} (hn : 0 < n) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hρ : ρ ≤ stableBridgeTime n) :
    (ρ/stableStart n)*(stableStart n/hardStart n)^(-(1/10000:ℝ)) ≤
      (ρ/hardStart n)^(-(1/1000000:ℝ)) := by
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hS : 0 < stableStart n := Real.rpow_pos_of_pos hn₀ _
  have hTime : stableBridgeTime n = stableStart n*(n:ℝ)^(1/100000:ℝ) := by
    unfold stableBridgeTime stableStart
    rw [← Real.rpow_add hn₀]
    ring_nf
  have hRatio : ρ/stableStart n ≤ (n:ℝ)^(1/100000:ℝ) := by
    apply (div_le_iff₀ hS).2
    simpa only [hTime,mul_comm] using hρ
  have hAnchor : stableStart n/hardStart n = (n:ℝ)^(7/30:ℝ) := by
    unfold stableStart hardStart endpointWidth
    rw [← Real.rpow_mul_natCast hn₀.le,div_eq_mul_inv,← Real.rpow_neg hn₀.le,← Real.rpow_add hn₀]
    norm_num
  have hA : ρ/hardStart n ≤ (n:ℝ) := by
    unfold hardStart endpointWidth
    rw [div_eq_mul_inv,← Real.rpow_mul_natCast hn₀.le,← Real.rpow_neg hn₀.le]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hn₀.le _) hρ₁).trans
      ((Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : -(-(1/5:ℝ)*((2:ℕ):ℝ)) ≤ 1)).trans_eq
        (Real.rpow_one _))
  rw [hAnchor,← Real.rpow_mul hn₀.le]
  calc
    _ ≤ (n:ℝ)^(1/100000:ℝ)*(n:ℝ)^((7/30)*(-(1/10000:ℝ))) :=
      mul_le_mul_of_nonneg_right hRatio (Real.rpow_nonneg hn₀.le _)
    _ ≤ (n:ℝ)^(-(1/1000000:ℝ)) := by
      rw [← Real.rpow_add hn₀]
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos
      (div_pos hρ₀ (pow_pos (radius_pos hn) 2)) hA (by norm_num)

theorem summableTrials_of_lateNearResiduals {β : ℝ} (hβ : 1 < β)
    (hEarly : ∀ far : ℝ, 1 ≤ far → EarlyHighNearVariance β far)
    (hMid : ∀ K : Constants β, NativeHighNearVarianceOn β K
      (fun D => (radius D.N)^(-(7/20:ℝ)) ≤ D.ρ/hardStart D.N)) :
    SummableTrials β := by
  obtain ⟨C,hC,hMiddle⟩ := paidTrials_throughMiddle_late hβ hEarly hMid
  let B := max (2*C) (5*β^2/4)
  have hB : 0 < B := (show 0 < 2*C by positivity).trans_le (le_max_left _ _)
  let t := (1/1000000:ℝ)
  have hβ₀ := zero_lt_one.trans hβ
  have hT : Tendsto scheduledTilt atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<4/25)).comp tendsto_natCast_atTop_atTop
  refine ⟨t,B,by unfold t; norm_num,hB,?_⟩
  filter_upwards [hMiddle,robustStableTrial hβ,eventually_ge_atTop 2,
    hT.eventually_lt_const (half_pos hβ₀)] with n hMidN hStable hn hFloor'
  intro ρ hρ hρ₁
  have hn₀ : 0 < n := by omega
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hρ₀ := (pow_pos (radius_pos hn₀) 2).trans_le hρ
  have hA := (one_le_div (pow_pos (radius_pos hn₀) 2)).2 hρ
  let P := pressureBudget n*(ρ/hardStart n)^(-t)
  have hP : 0 ≤ P := mul_nonneg (pow_nonneg (radius_pos hn₀).le _)
    (Real.rpow_nonneg (zero_le_one.trans hA) _)
  change ∃ D : Trial, AtTimeSumNode n β ρ D ∧
    fieldFunctional D.N D.β D.ρ D.s D.profile.val-timeSumMinimum n β ρ+
      ρ*(β^2/4*defect D) ≤ B*pressureBudget n*(ρ/hardStart n)^(-t)
  rw [mul_assoc]
  by_cases hMiddleTime : ρ ≤ stableStart n
  · obtain ⟨D,hD,hPrice⟩ := hMidN ρ hρ hMiddleTime
    refine ⟨D,hD,hPrice.trans ?_⟩
    have hP' : pressureBudget n*(ρ/hardStart n)^(-(1/10000:ℝ)) ≤ P :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num [t]))
        (pow_nonneg (radius_pos hn₀).le _)
    have hBC : C ≤ B := (le_mul_of_one_le_left hC.le (by norm_num)).trans (le_max_left _ _)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hP' hC.le).trans (mul_le_mul_of_nonneg_right hBC hP)
  by_cases hBridge : ρ ≤ stableBridgeTime n
  · have hσ : 0 < stableStart n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) _
    have hσρ : stableStart n ≤ ρ := (lt_of_not_ge hMiddleTime).le
    have hStart : hardStart n ≤ stableStart n := by
      unfold hardStart endpointWidth stableStart
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow_of_exponent_le hnr (by norm_num)
    obtain ⟨D,hD,hPrice⟩ := hMidN (stableStart n) hStart le_rfl
    obtain ⟨E,hE,hMove⟩ := paidTrial_transfer hn hβ D hD hσ hσρ hρ₁
    have hFactor : 0 ≤ 2*ρ/stableStart n := by positivity
    refine ⟨E,hE,(hMove.trans (mul_le_mul_of_nonneg_left hPrice hFactor)).trans ?_⟩
    have hBP : 0 ≤ 2*C*pressureBudget n := by unfold pressureBudget; positivity
    have h := mul_le_mul_of_nonneg_left (bridgeScale hn₀ hρ₀ hρ₁.le hBridge) hBP
    have h₁ : 2*ρ/stableStart n*(C*pressureBudget n*(stableStart n/hardStart n)^(-(1/10000:ℝ))) ≤
      (2*C)*P := by
      unfold P t
      linear_combination h
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)
  have hFloor : scheduledFloor n β ∈ Ioc (0:ℝ) (1/2) :=
    ⟨div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) _) hβ₀,
      (div_le_iff₀ hβ₀).2 (hFloor'.le.trans_eq (by ring))⟩
  obtain ⟨O,hN,hBT,hTime,hS,hOrd⟩ := native.attainment n β ρ (scheduledFloor n β)
    hn hβ ⟨hρ₀.le,hρ₁.le⟩ hFloor
  refine ⟨O,⟨hN,hBT,hTime,hS⟩,?_⟩
  have hMin : timeSumMinimum n β ρ = fieldFunctional O.N O.β O.ρ O.s O.profile.val := by
    rw [← ordinary_fieldMinimum_eq O hOrd,hN,hBT,hTime,hS]
    rfl
  have h := hStable O hN hBT hS (hTime.symm ▸ (lt_of_not_ge hBridge).le) (hTime.symm ▸ hρ₁) hOrd
  rw [hTime] at h
  have hh : ρ*defect O ≤ 5*P := by simpa only [P,t,mul_assoc] using h
  rw [hMin,sub_self,zero_add]
  exact (show ρ*(β^2/4*defect O) ≤ (5*β^2/4)*P by
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg β)]).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hP)

theorem summableTrials_of_nearResiduals {β : ℝ} (hβ : 1 < β)
    (hEarly : ∀ far : ℝ, 1 ≤ far → EarlyHighNearVariance β far)
    (hMid : ∀ K : Constants β, NativeHighNearVariance β K) : SummableTrials β :=
  summableTrials_of_lateNearResiduals hβ hEarly (fun K => (hMid K).on _)

end
end SKSharp
