module
public import SKUpper.Statements.III.ActiveRowCornersParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter intervalIntegral ProbabilityTheory
open scoped Topology ContDiff
namespace SKUpper

private theorem quadratic_restore_endpoint (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) :
    f 0 = f 1 + quadraticRestoration (derivWithin f (Icc (0 : ℝ) 1) 0)
      (iteratedDerivWithin 2 f (Icc (0 : ℝ) 1)) := by
  have hu : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have h := taylor_integral_remainder (f := f) (x := 1) (x₀ := 0) (n := 1) (by
    rw [hu]; exact hf)
  rw [hu, taylor_within_apply] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, iteratedDerivWithin_zero, iteratedDerivWithin_one, pow_one,
    sub_zero, one_pow, inv_one, Nat.cast_one, one_mul, smul_eq_mul] at h
  norm_num at h
  unfold quadraticRestoration
  linarith [h]

private theorem cubic_restore_endpoint (W : ℝ → ℝ)
    (hW : ContDiffOn ℝ 1 W (Icc (0 : ℝ) 1)) :
    W 0 = W 1 + cubicRestoration (derivWithin W (Icc (0 : ℝ) 1)) := by
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcont : ContinuousOn (derivWithin W (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hW.continuousOn_derivWithin hI le_rfl
  have hint : IntervalIntegrable (derivWithin W (Icc (0 : ℝ) 1)) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt W (derivWithin W (Icc (0 : ℝ) 1) x) x := by
    intro x hx
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    rw [derivWithin_of_mem_nhds hnhds]
    exact ((hW.contDiffAt hnhds).differentiableAt (by norm_num)).hasDerivAt
  have hfta := integral_eq_sub_of_hasDerivAt_of_le zero_le_one hW.continuousOn hderiv hint
  unfold cubicRestoration
  linarith [hfta]

private theorem restore_row_algebra
    (J L Q W : ℝ → ℝ) (pref second : ℝ)
    (hTaylor : J 1 - J 0 - L 1 =
      iteratedDerivWithin 2 J (Icc (0 : ℝ) 1) 0 / 2 -
        iteratedDerivWithin 1 L (Icc (0 : ℝ) 1) 0 +
        (iteratedDerivWithin 3 J (Icc (0 : ℝ) 1) 0 / 6 -
          iteratedDerivWithin 2 L (Icc (0 : ℝ) 1) 0 / 2) +
        fourthTaylorTerms
          (iteratedDerivWithin 4 J (Icc (0 : ℝ) 1))
          (iteratedDerivWithin 3 L (Icc (0 : ℝ) 1)))
    (hMixed : derivWithin L (Icc (0 : ℝ) 1) 0 = second)
    (hQuadratic : pref * (iteratedDerivWithin 2 J (Icc (0 : ℝ) 1) 0 / 2 -
        (derivWithin L (Icc (0 : ℝ) 1) 0 + second) / 2) = Q 0)
    (hCubic : pref * (iteratedDerivWithin 3 J (Icc (0 : ℝ) 1) 0 / 6 -
        iteratedDerivWithin 2 L (Icc (0 : ℝ) 1) 0 / 2) -
        derivWithin Q (Icc (0 : ℝ) 1) 0 = W 0)
    (hQrestore : Q 0 = Q 1 + quadraticRestoration
      (derivWithin Q (Icc (0 : ℝ) 1) 0)
      (iteratedDerivWithin 2 Q (Icc (0 : ℝ) 1)))
    (hWrestore : W 0 = W 1 + cubicRestoration
      (derivWithin W (Icc (0 : ℝ) 1))) :
    pref * (J 1 - J 0 - L 1) =
      Q 1 + W 1 + pref * fourthTaylorTerms
        (iteratedDerivWithin 4 J (Icc (0 : ℝ) 1))
        (iteratedDerivWithin 3 L (Icc (0 : ℝ) 1)) +
        quadraticRestoration 0 (iteratedDerivWithin 2 Q (Icc (0 : ℝ) 1)) +
        cubicRestoration (derivWithin W (Icc (0 : ℝ) 1)) := by
  rw [hTaylor, iteratedDerivWithin_one]
  rw [← hMixed] at hQuadratic
  unfold quadraticRestoration at hQrestore ⊢
  linear_combination hQuadratic + hCubic + hQrestore + hWrestore

private theorem abs_clippedCovariance_le (D : Trial) (p q : Level) :
    |clippedCovariance D p q| ≤ 2 := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hn : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hw : endpointWidth D.N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hw0 : 0 ≤ endpointWidth D.N := by unfold endpointWidth; positivity
  have habs (x : ℝ) : |clip (endpointWidth D.N) x| ≤ 1 := by
    rw [abs_le]
    exact ⟨(neg_le_neg hw).trans (le_max_left _ _),
      max_le (by linarith) ((min_le_left _ _).trans hw)⟩
  have hsum (z : Sample D) : ∑ σ, jointSpinWeight D q z σ = 1 := by
    let ν := QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D)
      (oldTimeBound D) q (z.1.1, QuantitativePaper.vectorMeasureState D.profile.val D.β
        (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1)
    change ∑ σ, ν.real {σ} = 1
    rw [sum_measureReal_singleton]
    simp
  have hpair (z : Sample D) : |pairClip D q z| ≤ 1 := by
    unfold pairClip
    calc
      _ ≤ ∑ σ, ∑ τ, jointSpinWeight D q z σ * jointSpinWeight D q z τ := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro σ _
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro τ _
        have hp : 0 ≤ jointSpinWeight D q z σ * jointSpinWeight D q z τ := by
          unfold jointSpinWeight restartSpinWeight
          positivity
        rw [abs_mul, abs_of_nonneg hp]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (habs _) hp
      _ = 1 := by
        simp_rw [← Finset.mul_sum, hsum, mul_one]
        exact hsum z
  have hmean : |clipMean D q| ≤ 1 := by
    have hb : ∀ᵐ z ∂physicalLaw D, ‖pairClip D q z‖ ≤ 1 :=
      Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hpair z
    simpa [clipMean, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb
  unfold clippedCovariance
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ := physicalLaw D) (C := 2) ?_).trans_eq ?_
  · refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hz := QuantitativeFollowup.vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β
      (oldTime D) (oldTimeBound D) p z
    have he := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) p
    have ha : |centeredSelf D p z| ≤ 1 := by
      change |QuantitativeFollowup.vectorSelfOverlap D.profile.val D.β (oldTime D)
        (oldTimeBound D) p z - QuantitativeFollowup.vectorMeanOverlap (n := D.N) D.profile.val
          D.β (oldTime D) D.s (oldTimeBound D) p| ≤ 1
      rw [abs_le]
      constructor <;> linarith [hz.1, hz.2, he.1, he.2]
    exact (mul_le_mul ha ((abs_sub _ _).trans (add_le_add (hpair z) hmean))
      (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  · simp

def ActiveCoefficientRegularityStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
      ContDiffOn ℝ 2 (activeQuadratic D tag p q) (Icc 0 1) ∧
      ContDiffOn ℝ 1 (fun x => activeCubic D tag p q x false) (Icc 0 1) ∧
      HasDerivWithinAt (activeQuadratic D tag p q) (quadraticRestorationSlope D tag p q 0 false)
        (Icc 0 1) 0

def ActiveCoefficientEndpointChangeStatement : Prop :=
  ∀ (β : ℝ), 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
      ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
        |activeQuadratic D tag p q 1 - quadraticCorner D tag p q| +
          |activeCubic D tag p q 1 false - activeCubic D tag p q 1 true| ≤ C / (D.N : ℝ)

theorem restoreCoefficients_of_regularity_and_endpoint_change
    (hregular : ActiveCoefficientRegularityStatement) (hchange : ActiveCoefficientEndpointChangeStatement)
    (hpure : ActiveRowCornersPureTaylorCornerStatement)
    (hmixed : ActiveRowCornersMixedSummedCornerStatement)
    (hsite : ActiveRowCornersFullSiteTransferStatement) :
    ActiveRowCornersRestoreCoefficientsStatement := by
  have hrow (D : Trial) (K : Constants D.β) (trial : TrialClass) (hD : sourceTestDomain D K trial)
      (tag : MarkedTest) (p q : Level) (hpq : activeOriginalDomain D tag p q) :
      activeRowPrefactor D tag * (activePureRow D tag p q 1 - activePureRow D tag p q 0 -
        activeMixedRow D tag p q 1) = activeQuadratic D tag p q 1 + activeCubic D tag p q 1 false +
          pureFourthTaylorPrice D tag p q + restoredFourthTaylorPrice D tag p q := by
    obtain ⟨hQ, hW, _⟩ := hregular D K trial hD tag p q hpq
    obtain ⟨_, _, _, hTaylor⟩ := hpure D K trial hD tag p q hpq
    obtain ⟨_, hSecond, hQuadratic, hCubic⟩ := hmixed D K trial hD tag p q hpq
    simpa only [pureFourthTaylorPrice, restoredFourthTaylorPrice, add_assoc] using
      restore_row_algebra _ _ _ _ _ _ hTaylor hSecond hQuadratic hCubic
        (quadratic_restore_endpoint _ hQ) (cubic_restore_endpoint _ hW)
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ
    obtain ⟨C, hC, hchange⟩ := hchange β hβ
    refine ⟨C, hC, ?_⟩
    intro D K trial hβD hD tag p q hpq
    obtain ⟨hQ, hW, hslope⟩ := hregular D K trial hD tag p q hpq
    exact ⟨hQ, hW, hslope, quadratic_restore_endpoint _ hQ, cubic_restore_endpoint _ hW,
      hchange D K trial hβD hD tag p q hpq, hrow D K trial hD tag p q hpq⟩
  · intro β hβ
    obtain ⟨C, hC, hchange⟩ := hchange β hβ
    obtain ⟨_, _, hsite⟩ := hsite β hβ
    refine ⟨C, hC, ?_⟩
    intro D K trial hβD hD p hp
    have hp' : activeOriginalDomain D .oneOriginal p p := hp
    obtain ⟨hJ0, hJ1, hL1⟩ := (hsite D K trial hβD hD).2.1 p hp
    have hEq := hrow D K trial hD .oneOriginal p p hp'
    rw [hJ0, hJ1, hL1, sub_zero] at hEq
    simp only [activeRowPrefactor, one_mul] at hEq
    let dQ := activeQuadratic D .oneOriginal p p 1 - quadraticCorner D .oneOriginal p p
    let dW := activeCubic D .oneOriginal p p 1 false - activeCubic D .oneOriginal p p 1 true
    refine ⟨hL1, dQ + dW, ?_, ?_⟩
    · exact (abs_add_le _ _).trans (hchange D K trial hβD hD .oneOriginal p p hp')
    · unfold signedHigherRemainder dQ dW
      linarith only [hEq]
  · intro β hβ
    obtain ⟨C, hC, hchange⟩ := hchange β hβ
    obtain ⟨S, hS, hsite⟩ := hsite β hβ
    refine ⟨C + 2 * S + 2, by linarith, ?_⟩
    intro D K trial hβD hD p q hpq
    have hpq' : activeOriginalDomain D .protectedPair p q := hpq
    obtain ⟨hJ0, hJ1, hL1⟩ := (hsite D K trial hβD hD).2.2 p q hpq
    have hEq := hrow D K trial hD .protectedPair p q hpq'
    rw [hJ0, sub_zero, mul_sub] at hEq
    let pref := activeRowPrefactor D .protectedPair
    let cov := clippedCovariance D p q
    let dQ := activeQuadratic D .protectedPair p q 1 - quadraticCorner D .protectedPair p q
    let dW := activeCubic D .protectedPair p q 1 false - activeCubic D .protectedPair p q 1 true
    let dJ := pref * (cov - activePureRow D .protectedPair p q 1)
    let dPref := (1 - pref) * cov
    let dL := pref * activeMixedRow D .protectedPair p q 1 - firstSiteColumn D p q
    refine ⟨dQ + dW + dJ + dPref + dL, ?_, ?_⟩
    · have hN : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
      have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
      have hPref : |pref| ≤ 1 := by
        dsimp only [pref, activeRowPrefactor]
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hN1) hN.le), div_le_one₀ hN]
        linarith
      have hDiff : 1 - pref = 1 / (D.N : ℝ) := by
        dsimp only [pref, activeRowPrefactor]
        field_simp
        ring
      have h1 : |dJ| ≤ S / (D.N : ℝ) := by
        dsimp only [dJ, cov]
        rw [abs_mul, abs_sub_comm]
        exact (mul_le_of_le_one_left (abs_nonneg _) hPref).trans hJ1
      have h2 : |dPref| ≤ 2 / (D.N : ℝ) := by
        dsimp only [dPref]
        rw [abs_mul, hDiff, abs_of_nonneg (div_nonneg zero_le_one hN.le)]
        calc
          _ ≤ (1 / (D.N : ℝ)) * 2 := mul_le_mul_of_nonneg_left
            (abs_clippedCovariance_le D p q) (div_nonneg zero_le_one hN.le)
          _ = _ := by ring
      calc
        _ ≤ |dQ| + |dW| + |dJ| + |dPref| + |dL| := by
          have hQW := abs_add_le dQ dW
          have hQWJ := (abs_add_le (dQ + dW) dJ).trans (add_le_add hQW le_rfl)
          have hQWJP := (abs_add_le (dQ + dW + dJ) dPref).trans (add_le_add hQWJ le_rfl)
          exact (abs_add_le (dQ + dW + dJ + dPref) dL).trans (add_le_add hQWJP le_rfl)
        _ ≤ C / (D.N : ℝ) + S / (D.N : ℝ) + 2 / (D.N : ℝ) + S / (D.N : ℝ) :=
          add_le_add (add_le_add (add_le_add (hchange D K trial hβD hD .protectedPair p q hpq')
            h1) h2) hL1
        _ = _ := by ring
    · unfold dQ dW dJ dPref dL cov pref firstSiteColumn multiplierGap signedHigherRemainder
      linear_combination hEq

end SKUpper
