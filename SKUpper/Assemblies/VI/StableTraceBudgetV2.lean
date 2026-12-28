module

public import SKUpper.Assemblies.VI.StableTraceNativeV2
public import SKUpper.Statements.VI.StableTraceBudgetV2
import QuantitativeFollowup.FollowupCavityContractionAbsorption
import QuantitativeFollowup.SmallIntervalDecomposition
import QuantitativeFollowup.SmallIntervalNormalization

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon QuantitativeFollowup QuantitativePaper

namespace SKUpper

private theorem traceBudget_root_nonneg (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) :
    0 ≤ rootWidthTerm β μ := by
  have hex : 0 ≤ scalarExcess β μ := by
    rw [scalarExcess, Paper.parisiPDEValue_eq_finiteStep β hβ.ne' 0]
    exact sub_nonneg.mpr (Paper.parisiValue_le_parisiPDEFunctional β hβ.ne' 0 μ)
  exact le_min zero_le_one (Real.rpow_nonneg hex _)

private theorem traceBudget_floor_eventually (β : ℝ) (hβ : 1 < β) :
    ∃ N₀ : ℕ, ∀ D : Trial, N₀ ≤ D.N → D.β = β → StableOrdinary D →
      (D.N : ℝ)⁻¹ ≤ D.s := by
  have hb : 0 < β := by linarith
  have hr : Tendsto (fun N : ℕ => (N : ℝ) ^ (21/25 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 21/25)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hr.eventually_ge_atTop β)
  refine ⟨N₀, fun D hN heq h => ?_⟩
  have hn : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  rw [h.2.2.1, scheduledFloor, heq, le_div_iff₀ hb]
  calc
    (D.N : ℝ)⁻¹ * β ≤ (D.N : ℝ)⁻¹ * (D.N : ℝ) ^ (21/25 : ℝ) :=
      mul_le_mul_of_nonneg_left (hN₀ _ hN) (inv_nonneg.mpr hn.le)
    _ = scheduledTilt D.N := by
      rw [scheduledTilt, ← Real.rpow_neg_one, ← Real.rpow_add hn]
      norm_num

private theorem traceBudget_width (D : Trial) (hfloor : (D.N : ℝ)⁻¹ ≤ D.s) :
    1 + uninflatedWidth D / D.s ≤ 3 * (1 + rootWidthTerm D.β D.profile.val / D.s) := by
  have hs := D.floorRange.1
  have hroot := div_nonneg (traceBudget_root_nonneg D.β D.positiveBeta D.profile.val) hs.le
  have hinv := (div_le_one hs).2 hfloor
  rw [uninflatedWidth, add_div, add_div, div_self hs.ne']
  linarith

private theorem traceBudget_log_pos (N : ℕ) : 1 ≤ logSize N := by
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlog : 0 ≤ Real.log (2 + (N : ℝ)) := Real.log_nonneg (by linarith)
  unfold logSize
  linarith

private theorem traceBudget_thermal (D : Trial) (h : StableOrdinary D) :
    D.ρ * stablePhysicalThermal D ≤
      (1 + 912 * smallIntervalLogConstant D.β ^ 2) * logSize D.N ^ 2 / ((D.N : ℝ) * D.s) := by
  let M := clockMass D.N D.β D.ρ
  let L := smallIntervalLogConstant D.β
  have hρ := stableTimeRange D h
  have ht := stableTraceOldTimeV2 D h
  have hmin := stableTraceOrdinaryMinimizerV2 D h.2.2.2.2
  have hN : (2 : ℝ) ≤ D.N := by exact_mod_cast h.2.1
  have hNp : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hs : 0 < D.s := D.floorRange.1
  have hB : 1 < D.β := h.1
  have hL : 0 < L := smallIntervalLogConstant_pos D.β hB
  have hM : 0 < M := mul_pos hNp (mul_pos (sq_pos_of_ne_zero D.positiveBeta.ne') hρ.1)
  have hMle : M ≤ D.β ^ 2 * (D.N : ℝ) := by
    unfold M clockMass fieldSpeed
    calc
      _ ≤ (D.N : ℝ) * (D.β ^ 2 * 1) := by gcongr; exact hρ.2
      _ = _ := by ring
  have hclock : (D.N : ℝ) * ((1 - oldTime D) * D.β ^ 2) = M := by
    unfold M clockMass fieldSpeed oldTime
    ring
  have htrace := vector_free_trace_floor_bound D.positiveSize D.profile.val D.s D.β
    (oldTime D) D.positiveBeta.ne' ht (stableTraceFloorRangeV2 D) D.profile.property hmin
  rw [hclock] at htrace
  change thermalTrace D ≤ 1 / (M * D.s) at htrace
  have hj := vector_mean_direction_covariance_integral_bound D.positiveSize D.profile.val D.s
    D.β (oldTime D) D.positiveBeta.ne' ht (stableTraceFloorRangeV2 D) D.profile.property hmin
  rw [hclock] at hj
  have hj' : (∫ q, longitudinal D q ∂freeMeasure D) ≤ 456 * (1 + logPlus M)^2 / (M * D.s) := by
    simpa only [vectorMeanDirectionCovarianceIntegral, stableTraceLongitudinalV2 D h, freeMeasure]
      using hj
  have hlog := smallInterval_log_bound (D.N : ℝ) D.β M hN hB hM hMle
  have hlog' : 1 + logPlus M ≤ L * logSize D.N :=
    hlog.trans (mul_le_mul_of_nonneg_left (by unfold logSize; linarith) hL.le)
  have hpow : (1 + logPlus M)^2 ≤ (L * logSize D.N)^2 :=
    pow_le_pow_left₀ (by linarith [logPlus_nonneg M]) hlog' 2
  have hpow' : 1 ≤ logSize D.N ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (traceBudget_log_pos D.N) 2
  have hden := mul_pos hM hs
  have hthermal : stablePhysicalThermal D ≤
      (1 + 912 * L ^ 2) * logSize D.N ^ 2 / (M * D.s) := by
    unfold stablePhysicalThermal
    have hi := (le_div_iff₀ hden).mp htrace
    have hk := (le_div_iff₀ hden).mp hj'
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hi, hk, hpow, hpow']
  have hcancel (x : ℝ) : D.ρ * (x / (M * D.s)) = x / ((D.N : ℝ) * D.s * D.β ^ 2) := by
    unfold M clockMass fieldSpeed
    field_simp [hρ.1.ne', hs.ne', hNp.ne', D.positiveBeta.ne']
  refine (mul_le_mul_of_nonneg_left hthermal hρ.1.le).trans ?_
  rw [hcancel]
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos hNp hs)
  exact le_mul_of_one_le_right (by positivity) (by nlinarith only [hB, sq_nonneg (D.β - 1)])

private theorem traceBudget_response (D : Trial) (h : StableOrdinary D)
    (horder : ∀ v : stableTransportSpace D,
      inner ℝ v (stableResponse D (stableTimeRange D h) v) ≤ (1 + D.ρ / 4) * ‖v‖ ^ 2) :
    stableResponseTrace D (stableTimeRange D h) ≤
      (1 + D.ρ / 4) * stableRestVariance D (stableTimeRange D h) := by
  let ht := stableTimeRange D h
  have hone := followupCavity_minimizer_no_upper_atom D.positiveSize D.profile.val D.β
    (oldTime D) D.s D.positiveBeta.ne' (stableTraceOldTimeV2 D h) (stableTraceFloorRangeV2 D)
    D.profile.property (stableTraceOrdinaryMinimizerV2 D h.2.2.2.2)
  exact cavityRestResponseTrace_le_of_quadratic_order (stableRestRow D ht) (stableScalarBeta D)
    (stableScalarBeta_ne D ht) D.profile.val D.s (stableFloorRange D) D.profile.property
    hone (1 + D.ρ / 4) horder

private def traceBudget_coefficient (β : ℝ) : ℝ :=
  720 * β^2 * Real.exp (21 * β^2) + (24 * β^2 + followupCavityCppTaylorCubicConstant β)

private theorem traceBudget_coefficient_nonneg (β : ℝ) : 0 ≤ traceBudget_coefficient β := by
  unfold traceBudget_coefficient
  exact add_nonneg (by positivity)
    (add_nonneg (by positivity) (followupCavityCppTaylorCubicConstant_nonneg β))

private theorem traceBudget_contraction (D : Trial) (h : StableOrdinary D)
    (htrace : stableResponseTrace D (stableTimeRange D h) ≤
      (1 + D.ρ / 4) * stableRestVariance D (stableTimeRange D h)) :
    let ht := stableTimeRange D h
    let W := stableRestWeights D ht
    D.ρ * integratedVariance D (freeMeasure D) ≤
      (2 + 4 * traceBudget_coefficient D.β) *
        ((D.N : ℝ)⁻¹ + (W.1 + W.2 + stableCubic D ht)) := by
  let ht := stableTimeRange D h
  let V := integratedVariance D (freeMeasure D)
  let W := stableRestWeights D ht
  let G := stableCubic D ht
  let n := stableRestSize D
  let x : ℝ := (n : ℝ) / (D.N : ℝ)
  let K := traceBudget_coefficient D.β
  let T := followupCavityCppTaylorCubicConstant D.β
  let L := 720 * D.β ^ 2 * Real.exp (21 * D.β ^ 2)
  let E := W.1 + W.2 + G
  let θ := responseFactor D * (1 + D.ρ / 4)
  have hN : 2 ≤ D.N := h.2.1
  have hn : 0 < n := by dsimp [n, stableRestSize]; omega
  have hcast : (n : ℝ) = (D.N : ℝ) - 1 := by
    have hN' : 1 ≤ D.N := by omega
    simp only [n, stableRestSize, Nat.cast_sub hN', Nat.cast_one]
  have hnp : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hNp : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hNp.le
  have hx1 : x ≤ 1 := (div_le_one hNp).mpr (by linarith [hcast])
  have hV : 0 ≤ V := integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))
  have hα : incidentVariance D = followupCavityAlpha n D.β D.ρ := by
    unfold incidentVariance oldTime followupCavityAlpha
    rw [hcast]
    ring_nf
  have hα0 : 0 ≤ incidentVariance D := by
    rw [hα]
    exact followupCavityAlpha_nonneg n D.β D.ρ ht.2
  have hα1 : incidentVariance D ≤ D.β ^ 2 := by
    rw [hα]
    have hh := (followupCavityD_window n hn D.β D.ρ ⟨ht.1.le, ht.2⟩).2
    unfold followupCavityD at hh
    exact (le_add_of_nonneg_left (mul_nonneg (sq_nonneg D.β) ht.1.le)).trans hh
  have hratio : 0 ≤ incidentVariance D / stableScalarSpeed D := by
    rw [hα]
    exact (followupCavityAlpha_div_D_mem_contraction_interval hn D.β D.ρ D.positiveBeta ht).1
  have hA : 0 ≤ W.1 := integral_nonneg fun q =>
    mul_nonneg (scalarGamma_nonneg (stableScalarBeta D) D.profile.val q)
      (cavitySignedResponseCovarianceTraceMoment_bounds (stableRestRow D ht) D.profile.val D.s q).1
  have hJ : 0 ≤ W.2 := integral_nonneg fun q =>
    mul_nonneg (scalarGamma_nonneg (stableScalarBeta D) D.profile.val q)
      (cavitySignedResponseCovarianceMoment_nonneg (stableRestRow D ht) D.profile.val D.s Finset.univ q)
  have hG : 0 ≤ G :=
    (cavityPhysicalCubicSupremum_bounds (n := n) D.profile.val D.β D.ρ D.s
      D.positiveBeta ht (stableFloorRange D)).1
  have hE : 0 ≤ E := by dsimp only [E]; linarith
  have hK : 0 ≤ K := traceBudget_coefficient_nonneg D.β
  have hT : 0 ≤ T := followupCavityCppTaylorCubicConstant_nonneg D.β
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hpen : 0 ≤ stableFuturePenalty D ht :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hsite, heq, hsigned, htaylor, hrest, hθ0, hθ1, _⟩ := stableTraceExactBudgetV2 D h
  have hr : x * (incidentVariance D / stableScalarSpeed D * stableResponseTrace D ht) ≤
      θ * stableRestVariance D ht := by
    calc
      _ ≤ x * (incidentVariance D / stableScalarSpeed D *
          ((1 + D.ρ / 4) * stableRestVariance D ht)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htrace hratio) hx0
      _ = _ := by
        unfold θ responseFactor x
        rw [stableTraceScalarSpeedV2 D hN, hcast]
        ring
  have habs : |stableSignedResponse D ht| ≤ 24 * E := by
    change |stableSignedResponse D ht| ≤ W.1 + 24 * W.2 at hsigned
    dsimp only [E]
    linarith only [hsigned, hA, hG]
  have hsign : incidentVariance D * stableSignedResponse D ht ≤ 24 * D.β ^ 2 * E := by
    calc
      _ ≤ incidentVariance D * |stableSignedResponse D ht| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hα0
      _ ≤ D.β ^ 2 * (24 * E) :=
        mul_le_mul hα1 habs (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hGE : G ≤ E := by dsimp only [E]; linarith
  have hterr : stableTaylorRemainder D ht ≤ T * E :=
    (le_abs_self _).trans (htaylor.trans (mul_le_mul_of_nonneg_left hGE hT))
  have hrest' : stableRestVariance D ht ≤ V + K * E + 1 / (4 * (n : ℝ)^2) := by
    have hLG := mul_le_mul_of_nonneg_left hGE hL
    have hKE : L * E ≤ K * E :=
      mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg D.β)) hT)) hE
    change stableRestVariance D ht ≤ V + L * G + 1 / (4 * (n : ℝ)^2) at hrest
    linarith only [hrest, hLG, hKE]
  have hfull : V ≤ (D.N : ℝ)⁻¹ / 4 + θ * stableRestVariance D ht + K * E := by
    change V = stableSiteVariance D ht / (D.N : ℝ) + x *
      (incidentVariance D / stableScalarSpeed D * stableResponseTrace D ht -
        incidentVariance D / 2 * stableFuturePenalty D ht +
        incidentVariance D * stableSignedResponse D ht + stableTaylorRemainder D ht) at heq
    have hS := div_le_div_of_nonneg_right hsite.2 hNp.le
    have hS' : stableSiteVariance D ht / (D.N : ℝ) ≤ (D.N : ℝ)⁻¹ / 4 := by
      simpa only [div_eq_mul_inv, mul_comm, one_mul] using hS
    have hP := mul_nonneg hx0 (mul_nonneg (div_nonneg hα0 (by norm_num : (0 : ℝ) ≤ 2)) hpen)
    have hsig := mul_le_mul_of_nonneg_left hsign hx0
    have htay := mul_le_mul_of_nonneg_left hterr hx0
    have hKS : x * (24 * D.β^2 * E) ≤ (24 * D.β^2) * E :=
      mul_le_of_le_one_left (by positivity) hx1
    have hKT : x * (T * E) ≤ T * E := mul_le_of_le_one_left (mul_nonneg hT hE) hx1
    change V ≤ _ + θ * stableRestVariance D ht + (L + (24 * D.β ^ 2 + T)) * E
    nlinarith only [heq, hS', hr, hP, hsig, htay, hKS, hKT, mul_nonneg hL hE]
  have hdelta : 1 / (4 * (n : ℝ)^2) ≤ (D.N : ℝ)⁻¹ := by
    rw [← one_div (D.N : ℝ)]
    apply div_le_div_of_nonneg_left zero_le_one hNp
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith) (Nat.cast_nonneg n)]
  have hcontract := cavityContraction_three_quarters_absorption V (stableRestVariance D ht)
    θ K E (1 / (4 * (n : ℝ)^2)) ((D.N : ℝ)⁻¹ / 4) D.ρ hV ht.1.le hθ0 hθ1
    hK hE (by positivity) hrest' hfull
  change D.ρ * V ≤ (2 + 4 * K) * ((D.N : ℝ)⁻¹ + E)
  nlinarith only [hcontract, hdelta, inv_nonneg.mpr hNp.le, hE,
    mul_nonneg hK (inv_nonneg.mpr hNp.le), mul_nonneg hK hE]

private theorem traceBudget_asymptotic
    (hform : StableMultiplierUpperResponseFormStatement)
    (hcost : PositiveTerminalComparisonThreeLeafDirectionTransferStatement)
    (β : ℝ) (hβ : 1 < β) :
    ∃ C : ℝ, 2 ≤ C ∧ ∃ N₀ : ℕ,
      ∀ D : Trial, N₀ ≤ D.N → D.β = β → ∀ h : StableOrdinary D,
        let ht := stableTimeRange D h
        let Ω := rootWidthTerm β D.profile.val
        (D.N : ℝ)⁻¹ ≤ D.s ∧
        (1 + uninflatedWidth D / D.s ≤ C * (1 + Ω / D.s)) ∧
        stableResponseTrace D ht ≤ (1 + D.ρ / 4) * stableRestVariance D ht ∧
        D.ρ * stablePhysicalThermal D ≤ C * logSize D.N ^ 2 / ((D.N : ℝ) * D.s) ∧
        D.ρ * integratedVariance D (freeMeasure D) ≤ C * (D.N : ℝ)⁻¹ +
          C * logSize D.N ^ C * ((1 + Ω / D.s) / ((D.N : ℝ) * D.ρ)) := by
  obtain ⟨Nf, hf⟩ := traceBudget_floor_eventually β hβ
  obtain ⟨_, _, Nj, hj⟩ := hform β hβ
  obtain ⟨Cw, hCw, Nw, hw⟩ := hcost.2 β hβ
  let A := 1 + 912 * smallIntervalLogConstant β ^ 2
  let K := 2 + 4 * traceBudget_coefficient β
  let C := max 3 (max A (max Cw (K * (1 + Cw))))
  have h3 : 3 ≤ C := le_max_left _ _
  have hA : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCwC : Cw ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hkC : K * (1 + Cw) ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK : 0 ≤ K := by dsimp only [K]; linarith [traceBudget_coefficient_nonneg β]
  refine ⟨C, by linarith, max Nf (max Nj Nw), ?_⟩
  intro D hN hβD h
  dsimp only
  let ht := stableTimeRange D h
  let Ω := rootWidthTerm β D.profile.val
  let W := stableRestWeights D ht
  let E := W.1 + W.2 + stableCubic D ht
  let N : ℝ := D.N
  let H := (1 + Ω / D.s) / (N * D.ρ)
  let Q := logSize D.N ^ Cw * H
  have hn : 0 < N := Nat.cast_pos.mpr D.positiveSize
  have hn1 : 1 ≤ N := by
    change (1 : ℝ) ≤ (D.N : ℝ)
    exact_mod_cast (show 1 ≤ D.N from D.positiveSize)
  have hlog := traceBudget_log_pos D.N
  have hlog0 := zero_le_one.trans hlog
  have hΩ := traceBudget_root_nonneg β (by linarith) D.profile.val
  have hnum : 0 ≤ 1 + Ω / D.s := by linarith [div_nonneg hΩ D.floorRange.1.le]
  have hH : 0 ≤ H := div_nonneg hnum (mul_nonneg hn.le ht.1.le)
  have hQ : 0 ≤ Q := mul_nonneg (Real.rpow_nonneg hlog0 Cw) hH
  have hf' := hf D (le_trans (le_max_left _ _) hN) hβD h
  have hj' := (hj D ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) hβD h).2.2
  have htrace := traceBudget_response D h hj'
  refine ⟨hf', ?_, htrace, ?_, ?_⟩
  · have hh := traceBudget_width D hf'
    rw [hβD] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right h3 hnum)
  · have hh := traceBudget_thermal D h
    rw [hβD] at hh
    exact hh.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (sq_nonneg _)) (mul_nonneg hn.le D.floorRange.1.le))
  have hw' := (hw D ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) hβD h).2
  change E ≤ Cw * logSize D.N ^ Cw * (1 + Ω / D.s) / clockMass D.N β D.ρ + Cw * N⁻¹^2 at hw'
  have hβsq : 1 ≤ β ^ 2 := by nlinarith [sq_nonneg (β - 1)]
  have hclock : N * D.ρ ≤ clockMass D.N β D.ρ := by
    calc
      _ ≤ (N * D.ρ) * β^2 := le_mul_of_one_le_right (mul_nonneg hn.le ht.1.le) hβsq
      _ = _ := by unfold clockMass fieldSpeed N; ring
  have hbudget : E ≤ Cw * Q + Cw * N⁻¹ := by
    have hdiv := div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg hCw.le (Real.rpow_nonneg hlog0 Cw)) hnum)
      (mul_pos hn ht.1) hclock
    have hdiv' : Cw * logSize D.N ^ Cw * (1 + Ω / D.s) / clockMass D.N β D.ρ ≤ Cw * Q := by
      simpa only [Q, H, mul_div_assoc, mul_assoc] using hdiv
    have hinv : N⁻¹^2 ≤ N⁻¹ := by
      rw [pow_two]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hn.le) (inv_le_one_of_one_le₀ hn1)
    linarith only [hw', hdiv', mul_le_mul_of_nonneg_left hinv hCw.le]
  have hbound := traceBudget_contraction D h htrace
  rw [hβD] at hbound
  change D.ρ * integratedVariance D (freeMeasure D) ≤ K * (N⁻¹ + E) at hbound
  have hKcw : K * Cw ≤ C :=
    (mul_le_mul_of_nonneg_left (by linarith : Cw ≤ 1 + Cw) hK).trans hkC
  have hpow : Q ≤ logSize D.N ^ C * H :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hlog hCwC) hH
  calc
    _ ≤ K * (N⁻¹ + E) := hbound
    _ ≤ K * (N⁻¹ + (Cw * Q + Cw * N⁻¹)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hbudget) hK
    _ = K * (1 + Cw) * N⁻¹ + (K * Cw) * Q := by ring
    _ ≤ C * N⁻¹ + C * Q := add_le_add
      (mul_le_mul_of_nonneg_right hkC (inv_nonneg.mpr hn.le))
      (mul_le_mul_of_nonneg_right hKcw hQ)
    _ ≤ C * N⁻¹ + C * (logSize D.N ^ C * H) := by gcongr
    _ = _ := by unfold H N Ω; ring

theorem stableTraceBudgetV2_of_deps
    (hform : StableMultiplierUpperResponseFormStatement)
    (hcost : PositiveTerminalComparisonThreeLeafDirectionTransferStatement) :
    StableTraceStableTraceBudgetStatement := by
  refine ⟨stableTraceExactBudgetV2, ?_, ?_⟩
  · intro β hβ
    obtain ⟨C, hC, N₀, hN⟩ := traceBudget_asymptotic hform hcost β hβ
    exact ⟨C, by linarith, N₀, hN⟩
  · intro β hβ
    obtain ⟨C, hC, N₀, hN⟩ := traceBudget_asymptotic hform hcost β hβ
    refine ⟨C, by linarith, N₀, ?_⟩
    intro D hD hβD h
    obtain ⟨_, _, _, hTh, hV⟩ := hN D hD hβD h
    let X := (D.N : ℝ) * D.s
    let B := (1 + rootWidthTerm β D.profile.val / D.s) / ((D.N : ℝ) * D.ρ)
    have hX : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) D.floorRange.1.le
    have hlog := traceBudget_log_pos D.N
    have hp : logSize D.N ^ (2 : ℕ) ≤ logSize D.N ^ C := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog (by exact_mod_cast hC)
    have hTh' : D.ρ * stablePhysicalThermal D ≤ C * logSize D.N ^ C * X⁻¹ := by
      exact hTh.trans (by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by linarith)) hX)
    rw [stableTraceDefectDecompositionV2 D h, mul_add]
    change D.ρ * integratedVariance D (freeMeasure D) + D.ρ * stablePhysicalThermal D ≤
      C * (D.N : ℝ)⁻¹ + C * logSize D.N ^ C * (X⁻¹ + B)
    change D.ρ * integratedVariance D (freeMeasure D) ≤
      C * (D.N : ℝ)⁻¹ + C * logSize D.N ^ C * B at hV
    nlinarith only [hV, hTh']

end SKUpper
