module
public import SKUpper.Statements.VI.ThreeLeafTraceV2
public import SKUpper.Assemblies.VI.ThreeLeafTraceMeasurabilityV2
public import SKUpper.Assemblies.I.ScalarReferenceComparison
import QuantitativeFollowup.FollowupCavityThirdRestMomentThermalMoments
import QuantitativeFollowup.SupportingPrintedFreeQuantile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory FourPapersCommon QuantitativeFollowup QuantitativePaper
open scoped BigOperators

namespace SKUpper

private theorem threeLeaf_thermal (D : Trial) (h : StableOrdinary D)
    (w q : Level) :
    stableThreeLeafSquare D (stableTimeRange D h) w q ≤
      8 * Real.exp (43 * D.β^2) *
        (foundationThermalTrace (n := D.N) D.profile.val D.β (oldTime D) D.s
          (oldTimeBound D) q +
         foundationMeanCovariance (n := D.N) D.profile.val D.β (oldTime D) D.s
          (oldTimeBound D) q + (D.N : ℝ)⁻¹^2) := by
  let ht := stableTimeRange D h
  let n := stableRestSize D
  have hN : 2 ≤ D.N := h.2.1
  have hn : 0 < n := by
    dsimp [n, stableRestSize]
    omega
  have ha : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hfloor : D.s ≤ Paper.parisiCDF D.profile.val 0 :=
    scalarFloor_cdf_lower D.profile.property (by norm_num)
  have h := QuantitativeFollowup.followup_cavity_three_deleted_half_square_le
    hn D.profile.val D.β D.ρ D.s D.positiveBeta ht ha hfloor q (w : ℝ) w.property
  have hsucc : n + 1 = D.N := by
    dsimp [n, stableRestSize]
    exact Nat.sub_add_cancel (by omega)
  simpa [stableThreeLeafSquare, stableCavityRow, n, stableRestSize, oldTime, hsucc] using h

private theorem threeLeaf_zero_identity (D : Trial) (h : StableOrdinary D)
    (q : Level) :
    stableThreeLeafSquare D (stableTimeRange D h) 0 q =
      cavitySignedResponseCovarianceTraceMoment (stableRestRow D (stableTimeRange D h))
        D.profile.val D.s q +
      cavitySignedResponseCovarianceMoment (stableRestRow D (stableTimeRange D h))
        D.profile.val D.s Finset.univ q := by
  let ht := stableTimeRange D h
  let n := stableRestSize D
  have hN : 2 ≤ D.N := h.2.1
  have h := QuantitativeFollowup.followup_cavity_zero_deleted_three_half_square
    D.profile.val n D.β D.ρ D.positiveBeta ht D.s q
  have hsucc : n + 1 = D.N := by
    dsimp [n, stableRestSize]
    exact Nat.sub_add_cancel (by omega)
  simpa [stableThreeLeafSquare, stableCavityRow, stableRestRow, n, stableRestSize, hsucc] using h

private theorem threeLeaf_gamma_bounds (D : Trial) (h : StableOrdinary D) (q : Level) :
    stableGamma D q ∈ Icc (0 : ℝ) (min 1 (stableScalarSpeed D * (q : ℝ))) := by
  have hβ := stableScalarBeta_ne D (stableTimeRange D h)
  have hbase := QuantitativeFollowup.scalarGamma_bound
    (stableScalarBeta D) hβ D.profile.val (q : ℝ) q.property
  have hd : stableScalarBeta D ^ 2 = stableScalarSpeed D := by
    dsimp [stableScalarBeta, stableScalarSpeed, followupCavityScalarBeta]
    exact Real.sq_sqrt (le_of_lt (QuantitativeFollowup.followupCavityD_pos
      (stableRestSize D) D.β D.ρ D.positiveBeta (stableTimeRange D h)))
  change 0 ≤ stableGamma D q ∧ stableGamma D q ≤
    min 1 (stableScalarSpeed D * (q : ℝ))
  rw [stableGamma, ← hd]
  exact hbase

private theorem threeLeaf_restWeights_sum_identity {n : ℕ} (μ : Paper.ParisiMeasure) (β ρ a β0 : ℝ)
    (hβ : 0 < β) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hβ0 : β0 ≠ 0) :
    cavitySignedResponseWeightedA (followupCavityRestSpinModel n β ρ hβ hρ) μ a β0 +
      cavitySignedResponseWeightedJ (followupCavityRestSpinModel n β ρ hβ hρ) μ a β0
        Finset.univ =
    ∫ q : Paper.Overlap,
      FRSB.Gamma β0 μ q *
        (cavitySignedResponseCovarianceTraceMoment (followupCavityRestSpinModel n β ρ hβ hρ) μ a q +
          cavitySignedResponseCovarianceMoment (followupCavityRestSpinModel n β ρ hβ hρ) μ a
            Finset.univ q)
      ∂parisiFreeMeasure μ a := by
  set D := followupCavityRestSpinModel n β ρ hβ hρ with hD
  have hsum : Integrable (fun q : Paper.Overlap =>
      cavitySignedResponseCovarianceTraceMoment D μ a q +
        cavitySignedResponseCovarianceMoment D μ a Finset.univ q)
      (parisiFreeMeasure μ a) := by
    have hi := (integrable_cavityThreeDescendant_normalized_difference_square
      (followupCavitySpinModel n β ρ hβ hρ 0 ⟨le_rfl, zero_le_one⟩) μ a (n : ℝ)
      (Finset.univ.erase (Fin.last n)) (parisiFreeMeasure μ a)).div_const 2
    exact hi.congr (.of_forall fun q =>
      followup_cavity_zero_deleted_three_half_square μ n β ρ hβ hρ a q)
  have hΓ : Measurable (fun q : Paper.Overlap => FRSB.Gamma β0 μ q) :=
    ((FRSB.continuousOn_Gamma β0 hβ0 μ).comp_continuous continuous_subtype_val
      (fun q => q.property)).measurable
  have hA0 (q : Paper.Overlap) : 0 ≤ cavitySignedResponseCovarianceTraceMoment D μ a q :=
    (cavitySignedResponseCovarianceTraceMoment_bounds D μ a q).1
  have hJ0 (q : Paper.Overlap) : 0 ≤ cavitySignedResponseCovarianceMoment D μ a Finset.univ q :=
    cavitySignedResponseCovarianceMoment_nonneg D μ a Finset.univ q
  have hiA : Integrable (fun q : Paper.Overlap =>
      FRSB.Gamma β0 μ q * cavitySignedResponseCovarianceTraceMoment D μ a q)
      (parisiFreeMeasure μ a) :=
    hsum.mono' (hΓ.mul (measurable_cavitySignedResponseCovarianceTraceMoment D μ a)).aestronglyMeasurable
      (.of_forall fun q => by
        rw [Real.norm_of_nonneg (mul_nonneg (scalarGamma_nonneg β0 μ q) (hA0 q))]
        exact (mul_le_mul_of_nonneg_right (scalarGamma_le_one β0 μ q q.property) (hA0 q)).trans
          (by simpa only [one_mul] using le_add_of_nonneg_right (hJ0 q)))
  have hiJ : Integrable (fun q : Paper.Overlap =>
      FRSB.Gamma β0 μ q * cavitySignedResponseCovarianceMoment D μ a Finset.univ q)
      (parisiFreeMeasure μ a) :=
    hsum.mono' (hΓ.mul (measurable_cavitySignedResponseCovarianceMoment D μ a Finset.univ)).aestronglyMeasurable
      (.of_forall fun q => by
        rw [Real.norm_of_nonneg (mul_nonneg (scalarGamma_nonneg β0 μ q) (hJ0 q))]
        exact (mul_le_mul_of_nonneg_right (scalarGamma_le_one β0 μ q q.property) (hJ0 q)).trans
          (by simpa only [one_mul] using le_add_of_nonneg_left (hA0 q)))
  unfold cavitySignedResponseWeightedA cavitySignedResponseWeightedJ
  rw [← integral_add hiA hiJ]
  refine integral_congr_ae (.of_forall fun q => ?_)
  exact (mul_add _ _ _).symm

private theorem threeLeaf_restWeights_sum_eq (D : Trial) (h : StableOrdinary D) :
    (stableRestWeights D (stableTimeRange D h)).1 + (stableRestWeights D (stableTimeRange D h)).2 =
      ∫ q, stableGamma D q * stableThreeLeafSquare D (stableTimeRange D h) 0 q
        ∂freeMeasure D := by
  have key := threeLeaf_restWeights_sum_identity (n := stableRestSize D) D.profile.val D.β D.ρ D.s
    (stableScalarBeta D) D.positiveBeta (stableTimeRange D h)
    (stableScalarBeta_ne D (stableTimeRange D h))
  have hz : (fun q : Level => stableGamma D q * stableThreeLeafSquare D (stableTimeRange D h) 0 q) =
      fun q : Level => FRSB.Gamma (stableScalarBeta D) D.profile.val q *
        (cavitySignedResponseCovarianceTraceMoment
            (followupCavityRestSpinModel (stableRestSize D) D.β D.ρ D.positiveBeta
              (stableTimeRange D h)) D.profile.val D.s q +
          cavitySignedResponseCovarianceMoment
            (followupCavityRestSpinModel (stableRestSize D) D.β D.ρ D.positiveBeta
              (stableTimeRange D h)) D.profile.val D.s Finset.univ q) := by
    funext q
    rw [threeLeaf_zero_identity D h q]
    rfl
  rw [hz]
  exact key

private theorem threeLeaf_momentTrial (slope : OrdinarySupportSlopeStatement)
    (D : Trial) (h : StableOrdinary D) : MomentTrial D := by
  have ht := stableTimeRange D h
  refine ⟨h.2.1, h.1, ht.1, ?_⟩
  intro q hq z
  exact (slope D h.1 ht.1 h.2.2.2.2 q hq z).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

private theorem threeLeaf_physicalTrace (D : Trial) (h : StableOrdinary D) (q : Level) :
    foundationThermalTrace (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q +
      foundationMeanCovariance (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q ≤
        longitudinal D q + physicalThermalSquare D q := by
  have ht : oldTime D < 1 := by
    unfold oldTime
    linarith [(stableTimeRange D h).1]
  have hEq : physicalThermalSquare D q =
      foundationThermalTrace (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q +
        2 * foundationMeanCovariance (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q :=
    vectorConditionalReplica_centered_square_thermal D.positiveSize D.profile.val D.β
      (oldTime D) D.s D.positiveBeta.ne' ht q
  have hJ := foundationMeanCovariance_nonneg (n := D.N) D.profile.val D.β
    (oldTime D) D.s D.positiveBeta.ne' ht q
  have hL : 0 ≤ longitudinal D q := integral_nonneg fun _ => sq_nonneg _
  linarith only [hEq, hJ, hL]

private theorem threeLeaf_logSize (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + N by linarith [Nat.cast_nonneg (α := ℝ) N])]

private theorem threeLeaf_floor_log (D : Trial) (h : StableOrdinary D) :
    Real.log (1 / D.s) ≤ (1 + Real.log D.β) * logSize D.N := by
  have hn : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hn₁ : 1 ≤ (D.N : ℝ) := by
    exact_mod_cast (show 1 ≤ D.N from D.positiveSize)
  have hlogN : 0 ≤ Real.log (D.N : ℝ) := Real.log_nonneg hn₁
  have hlogβ := Real.log_nonneg h.1.le
  have hL := threeLeaf_logSize D.N
  have hNlog : Real.log (D.N : ℝ) ≤ logSize D.N := by
    unfold logSize
    linarith [Real.log_le_log hn (show (D.N : ℝ) ≤ 2 + D.N by linarith)]
  rw [h.2.2.1, one_div, Real.log_inv, scheduledFloor, scheduledTilt,
    Real.log_div (Real.rpow_pos_of_pos hn _).ne' D.positiveBeta.ne', Real.log_rpow hn]
  nlinarith only [hlogN, hNlog, mul_nonneg hlogβ (sub_nonneg.mpr hL)]

private theorem threeLeaf_clock_pos (D : Trial) (h : StableOrdinary D) :
    0 < clockMass D.N D.β D.ρ :=
  mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (pow_pos D.positiveBeta 2) (stableTimeRange D h).1)

private theorem threeLeaf_support_bound (D : Trial) (h : StableOrdinary D)
    {A : ℝ} (hA : 0 < A)
    (thermal : ∀ q ∈ freeSupport D,
      longitudinal D q + physicalThermalSquare D q ≤
        A * logSize D.N^2 / (clockMass D.N D.β D.ρ * cdf D q^2)) :
    ∀ q ∈ freeSupport D, stableThreeLeafSquare D (stableTimeRange D h) 0 q ≤
      (8 * Real.exp (43 * D.β^2) * (A + 1)) * logSize D.N^2 /
        (clockMass D.N D.β D.ρ * cdf D q^2) +
      (8 * Real.exp (43 * D.β^2) * (A + 1)) * (D.N : ℝ)⁻¹^2 := by
  intro q hq
  let K := 8 * Real.exp (43 * D.β^2)
  let T := logSize D.N^2 / (clockMass D.N D.β D.ρ * cdf D q^2)
  let δ := (D.N : ℝ)⁻¹^2
  have hK : 0 < K := mul_pos (by norm_num) (Real.exp_pos _)
  have hT : 0 ≤ T := div_nonneg (sq_nonneg _) (mul_nonneg (threeLeaf_clock_pos D h).le (sq_nonneg _))
  have hδ : 0 ≤ δ := sq_nonneg _
  have hAq : longitudinal D q + physicalThermalSquare D q ≤ A * T := by
    unfold T
    rw [← mul_div_assoc]
    exact thermal q hq
  have hp := (threeLeaf_physicalTrace D h q).trans hAq
  have hb := threeLeaf_thermal D h 0 q
  change stableThreeLeafSquare D (stableTimeRange D h) 0 q ≤ K * (
    (foundationThermalTrace (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q +
      foundationMeanCovariance (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q) + δ) at hb
  have hbound := hb.trans (mul_le_mul_of_nonneg_left (add_le_add hp le_rfl) hK.le)
  change stableThreeLeafSquare D (stableTimeRange D h) 0 q ≤ K * (A + 1) *
    logSize D.N^2 / (clockMass D.N D.β D.ρ * cdf D q^2) + (K * (A + 1)) * δ
  rw [mul_div_assoc]
  change _ ≤ (K * (A + 1)) * T + (K * (A + 1)) * δ
  nlinarith only [hbound, mul_nonneg hK.le hT, mul_nonneg hK.le (mul_nonneg hA.le hδ)]

private theorem threeLeaf_rank_integrals (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    let ν := volume.restrict (Ioo 0 (1-s))
    Integrable (fun w : ℝ => (s+w)⁻¹) ν ∧
    Integrable (fun w : ℝ => ((s+w)^2)⁻¹) ν ∧
    (∫ w : ℝ, (s+w)⁻¹ ∂ν) = Real.log (1/s) ∧
    (∫ w : ℝ, ((s+w)^2)⁻¹ ∂ν) = s⁻¹ - 1 := by
  dsimp only
  have hw : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
  have hcont : ContinuousOn (fun w : ℝ => (s+w)⁻¹) (Icc 0 (1-s)) :=
    (continuous_const.add continuous_id).continuousOn.inv₀
      (fun w hw => (add_pos_of_pos_of_nonneg hs.1 hw.1).ne')
  have hi := (hcont.intervalIntegrable_of_Icc (μ := volume) hw).1
  have hcont2 : ContinuousOn (fun w : ℝ => ((s+w)^2)⁻¹) (Icc 0 (1-s)) := by
    have hh : ContinuousOn (fun w : ℝ => ((s+w)⁻¹)^2) (Icc 0 (1-s)) := hcont.pow 2
    simpa only [inv_pow] using hh
  have hi2 := (hcont2.intervalIntegrable_of_Icc (μ := volume) hw).1
  refine ⟨hi.mono_set Ioo_subset_Ioc_self, hi2.mono_set Ioo_subset_Ioc_self, ?_, ?_⟩
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw,
      intervalIntegral.integral_comp_add_left (f := fun x : ℝ => x⁻¹),
      add_zero, show s + (1-s) = 1 by ring]
    exact integral_inv_of_pos hs.1 one_pos
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw,
      intervalIntegral.integral_comp_add_left (f := fun x : ℝ => (x^2)⁻¹),
      add_zero, show s + (1-s) = 1 by ring]
    have hzero : (0 : ℝ) ∉ uIcc s 1 := by
      rw [uIcc_of_le hs.2.le]
      exact fun hx => hs.1.not_ge hx.1
    have hz := integral_zpow (a := s) (b := 1) (n := -2)
      (Or.inr ⟨by norm_num, hzero⟩)
    norm_num [zpow_neg] at hz
    linarith only [hz]

private theorem threeLeaf_weighted_bound (D : Trial) (h : StableOrdinary D)
    {A R : ℝ} (hA : 0 < A) (hR : 0 < R)
    (pointwise : ∀ q ∈ freeSupport D, stableThreeLeafSquare D (stableTimeRange D h) 0 q ≤
      A * logSize D.N^2 / (clockMass D.N D.β D.ρ * cdf D q^2) + A * (D.N : ℝ)⁻¹^2)
    (rank : ∀ w ∈ Ioo 0 (1-D.s),
      D.s + w ≤ cdf D (freeQuantile D w) ∧
      (freeQuantile D w : ℝ) ≤ R * (D.s + w + rootWidthTerm D.β D.profile.val)) :
    let W := stableRestWeights D (stableTimeRange D h)
    W.1 + W.2 ≤ (A * D.β^2 * R * (1 + Real.log D.β)) * logSize D.N^3 *
      (1 + rootWidthTerm D.β D.profile.val / D.s) / clockMass D.N D.β D.ρ +
        A * (D.N : ℝ)⁻¹^2 := by
  dsimp only
  let ht := stableTimeRange D h
  let η := freeMeasure D
  let s := D.s
  let Ω := rootWidthTerm D.β D.profile.val
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  let Q := freeQuantile D
  let ν := volume.restrict (Ioo 0 (1-s))
  let P := stableThreeLeafSquare D ht 0
  let Γ : Level → ℝ := fun q => stableGamma D q
  let F := fun q : Level => Γ q * P q
  let a := A * L^2 / M
  let b := D.β^2 * R * a
  let δ := A * (D.N : ℝ)⁻¹^2
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩
  have hΩ : 0 ≤ Ω := le_min zero_le_one
    (Real.rpow_nonneg (scalarExcess_nonneg D.β D.profile.val) _)
  have hM := threeLeaf_clock_pos D h
  have hL := threeLeaf_logSize D.N
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hA.le (sq_nonneg _)) hM.le
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg (sq_nonneg _) hR.le) ha
  have hδ : 0 ≤ δ := mul_nonneg hA.le (sq_nonneg _)
  have hn : 0 < stableRestSize D := by dsimp [stableRestSize]; have := h.2.1; omega
  have hspeed : stableScalarSpeed D ≤ D.β^2 :=
    (followupCavityD_window (stableRestSize D) hn D.β D.ρ ⟨ht.1.le, ht.2⟩).2
  have hQ : Measurable Q := parisiFreeQuantile_measurable D.profile.val s
  have hmap : ν.map Q = η := parisiFreeQuantile_printed_open_map D.profile.val s
  have hsupp : ∀ᵐ w ∂ν, Q w ∈ freeSupport D := by
    have hclosed : MeasurableSet (freeSupport D) :=
      (Measure.isClosed_support (μ := η)).measurableSet
    apply (ae_map_iff hQ.aemeasurable hclosed).mp
    rw [hmap]
    exact η.support_mem_ae
  let : IsFiniteMeasure η := parisiFreeMeasure_finite D.profile.val s
  have hP : Integrable P η :=
    (integrable_cavityThreeDescendant_normalized_difference_square
      (stableCavityRow D ht 0) D.profile.val s (stableRestSize D : ℝ)
      (Finset.univ.erase (Fin.last (stableRestSize D))) η).div_const 2
  have hΓ : Measurable Γ :=
    ((FRSB.continuousOn_Gamma (stableScalarBeta D) (stableScalarBeta_ne D ht)
      D.profile.val).comp_continuous continuous_subtype_val
        (fun q => q.property)).measurable
  have hF : Integrable F η := by
    refine hP.mono' (hΓ.aestronglyMeasurable.mul hP.aestronglyMeasurable) (.of_forall ?_)
    intro q
    have hP0 : 0 ≤ P q := div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
    have hΓ0 := (threeLeaf_gamma_bounds D h q).1
    have hΓ1 := (threeLeaf_gamma_bounds D h q).2.trans (min_le_left _ _)
    change ‖Γ q * P q‖ ≤ P q
    rw [Real.norm_of_nonneg (mul_nonneg hΓ0 hP0)]
    exact mul_le_of_le_one_left hP0 hΓ1
  have hFmap : Integrable F (ν.map Q) := hmap.symm ▸ hF
  have hFi : Integrable (fun w => F (Q w)) ν := hFmap.comp_measurable hQ
  obtain ⟨hi, hi2, hiEq, hiEq2⟩ := threeLeaf_rank_integrals s hs
  let J1 : ℝ → ℝ := fun w => b*(s+w)⁻¹
  let J2 : ℝ → ℝ := fun w => (b*Ω)*((s+w)^2)⁻¹
  let J3 : ℝ → ℝ := fun _ => δ
  have h1 : Integrable J1 ν := hi.const_mul b
  have h2 : Integrable J2 ν := hi2.const_mul (b*Ω)
  have h3 : Integrable J3 ν := integrable_const δ
  have hrankBound : ∀ᵐ w ∂ν, F (Q w) ≤
      b * (s+w)⁻¹ + (b*Ω) * ((s+w)^2)⁻¹ + δ := by
    filter_upwards [hsupp, ae_restrict_mem (μ := volume) (s := Ioo 0 (1-s)) measurableSet_Ioo]
      with w hq hw
    let q := Q w
    let r := s+w
    let m := cdf D q
    have hr : 0 < r := add_pos hs.1 hw.1
    have hm : r ≤ m := (rank w hw).1
    have hm0 : 0 < m := hr.trans_le hm
    have hq0 : 0 ≤ (q : ℝ) := q.property.1
    have hqle := (rank w hw).2
    have hΓq := threeLeaf_gamma_bounds D h q
    have hΓr : Γ q ≤ (D.β^2 * R) * (r+Ω) := by
      calc
        Γ q ≤ stableScalarSpeed D * (q : ℝ) := hΓq.2.trans (min_le_right _ _)
        _ ≤ D.β^2 * (q : ℝ) := mul_le_mul_of_nonneg_right hspeed hq0
        _ ≤ D.β^2 * (R * (r+Ω)) := mul_le_mul_of_nonneg_left hqle (sq_nonneg _)
        _ = _ := by ring
    have hΓ1 : Γ q ≤ 1 := hΓq.2.trans (min_le_left _ _)
    have hPq : P q ≤ a/m^2 + δ := by
      have h := pointwise q hq
      change P q ≤ (A * L^2) / (M*m^2) + δ at h
      rw [← div_div] at h
      exact h
    change Γ q * P q ≤ b * r⁻¹ + (b*Ω) * (r^2)⁻¹ + δ
    calc
      _ ≤ Γ q * (a/m^2 + δ) := mul_le_mul_of_nonneg_left hPq hΓq.1
      _ = Γ q * (a/m^2) + Γ q * δ := by ring
      _ ≤ (D.β^2 * R * (r+Ω)) * (a/m^2) + δ := add_le_add
        (mul_le_mul_of_nonneg_right hΓr (div_nonneg ha (sq_nonneg _)))
        (mul_le_of_le_one_left hδ hΓ1)
      _ ≤ (D.β^2 * R * (r+Ω)) * (a/r^2) + δ := by
        have hr2 : 0 < r^2 := pow_pos hr 2
        have hm2 : r^2 ≤ m^2 := (sq_le_sq₀ hr.le hm0.le).mpr hm
        have hpos : 0 ≤ D.β^2 * R * (r+Ω) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) hR.le) (add_nonneg hr.le hΩ)
        exact add_le_add (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left ha hr2 hm2) hpos) le_rfl
      _ = _ := by unfold b; field_simp [hr.ne']
  have hbound := integral_mono_ae hFi ((h1.add h2).add h3) hrankBound
  change (∫ w, F (Q w) ∂ν) ≤ ∫ w, (J1+J2+J3) w ∂ν at hbound
  have hJ1 : (∫ w, J1 w ∂ν) = b * Real.log (1/s) := by
    unfold J1
    rw [integral_const_mul]
    exact congrArg (b * ·) hiEq
  have hJ2 : (∫ w, J2 w ∂ν) = (b*Ω) * (s⁻¹ - 1) := by
    unfold J2
    rw [integral_const_mul]
    exact congrArg ((b*Ω) * ·) hiEq2
  have hJ3 : (∫ w, J3 w ∂ν) = ν.real univ * δ := by
    unfold J3
    rw [integral_const, smul_eq_mul]
  rw [integral_add' (h1.add h2) h3, integral_add' h1 h2, hJ1, hJ2, hJ3] at hbound
  have hmass : ν.real univ ≤ 1 := by
    change ((volume.restrict (Ioo (0 : ℝ) (1-s))) univ).toReal ≤ 1
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hs.2])]
    linarith [hs.1]
  have hlogβ := Real.log_nonneg h.1.le
  have hfactor : 1 ≤ (1 + Real.log D.β) * L := by
    exact one_le_mul_of_one_le_of_one_le (by linarith) hL
  have hΩs : 0 ≤ Ω/s := div_nonneg hΩ hs.1.le
  have hfloorLog := threeLeaf_floor_log D h
  have hprimitive :
      Real.log (1/s) + Ω*(s⁻¹-1) ≤ (1+Real.log D.β)*L*(1+Ω/s) := by
    have hΩterm : Ω * (s⁻¹-1) ≤ Ω / s := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hΩ
    calc
      _ ≤ (1+Real.log D.β)*L + Ω/s := add_le_add hfloorLog hΩterm
      _ ≤ (1+Real.log D.β)*L + ((1+Real.log D.β)*L)*(Ω/s) :=
        add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right hfactor hΩs)
      _ = _ := by ring
  rw [threeLeaf_restWeights_sum_eq D h]
  change (∫ q, F q ∂η) ≤ _
  rw [← hmap, integral_map hQ.aemeasurable hFmap.aestronglyMeasurable]
  calc
    _ ≤ b * Real.log (1/s) + (b*Ω)*(s⁻¹-1) + ν.real univ * δ := hbound
    _ ≤ b * ((1 + Real.log D.β) * L * (1 + Ω/s)) + δ := by
      exact add_le_add
        (by simpa only [mul_add, mul_assoc] using mul_le_mul_of_nonneg_left hprimitive hb)
        (mul_le_of_le_one_left hδ hmass)
    _ = _ := by unfold b a δ; ring

theorem positiveTerminalComparisonThreeLeafDirectionTransferV2_of_deps :
    OrdinarySupportSlopeStatement → BandThermalTraceLogSquaredStatement →
    OrdinaryRankMajorantStatement → PositiveTerminalComparisonTwoLeafTraceTransferStatement →
    PositiveTerminalComparisonThreeLeafDirectionTransferStatement := by
  intro slope thermal ranks twoLeaf
  refine ⟨?_, ?_⟩
  · intro D h
    exact ⟨measurable_stableThreeLeafSquareV2 D h, threeLeaf_thermal D h, threeLeaf_zero_identity D h,
      threeLeaf_gamma_bounds D h, threeLeaf_restWeights_sum_eq D h⟩
  intro β hβ
  obtain ⟨A, hA, hthermal⟩ := thermal.2 β (zero_lt_one.trans hβ)
  obtain ⟨R, hR, hranks⟩ := ranks β hβ
  obtain ⟨E, hE, N₀, hcubic⟩ := twoLeaf.2 β hβ
  let T := 8 * Real.exp (43 * β^2) * (A+1)
  let W := T * β^2 * R * (1 + Real.log β)
  let C := max (max 3 E) (T + W + E)
  have hT : 0 < T := by unfold T; positivity
  have hW : 0 ≤ W := by
    have hlog := Real.log_nonneg hβ.le
    unfold W
    positivity
  have hC3 : 3 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCE : E ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hsumC : T + W + E ≤ C := le_max_right _ _
  have hTC : T ≤ C := by linarith
  have hC : 0 < C := by linarith
  refine ⟨C, hC, N₀, ?_⟩
  intro D hN htemp h
  have hM : 0 < clockMass D.N β D.ρ := htemp ▸ threeLeaf_clock_pos D h
  let L := logSize D.N
  let Ω := rootWidthTerm β D.profile.val
  let δ := (D.N : ℝ)⁻¹
  let M := clockMass D.N β D.ρ
  let P := stableThreeLeafSquare D (stableTimeRange D h) 0
  let Wt := stableRestWeights D (stableTimeRange D h)
  let B := 1 + Ω / D.s
  have hδ0 : 0 ≤ δ := inv_nonneg.mpr (Nat.cast_nonneg D.N)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast D.positiveSize)
  have hδ3 : δ^3 ≤ δ^2 := by
    rw [show (3 : ℕ) = 2+1 by decide, pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hδ1
  have hL := threeLeaf_logSize D.N
  have hB : 0 ≤ B := by
    have hΩ : 0 ≤ Ω := le_min zero_le_one (Real.rpow_nonneg (scalarExcess_nonneg β _) _)
    exact add_nonneg zero_le_one (div_nonneg hΩ D.floorRange.1.le)
  have hbound := threeLeaf_support_bound D h hA
    (hthermal D htemp (threeLeaf_momentTrial slope D h)).1
  have hbound' : ∀ q ∈ freeSupport D, P q ≤ T * L^2 / (M * cdf D q^2) + T * δ^2 := by
    simpa only [P, T, L, M, δ, htemp] using hbound
  refine ⟨?_, ?_⟩
  · intro q hq
    exact (hbound' q hq).trans (add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTC (sq_nonneg _))
        (mul_nonneg hM.le (sq_nonneg _)))
      (mul_le_mul_of_nonneg_right hTC (sq_nonneg _)))
  have hrest := threeLeaf_weighted_bound D h (A := 8 * Real.exp (43 * D.β^2) * (A+1))
    (by positivity) hR hbound (by simpa only [htemp] using hranks D htemp h)
  have hrest' : Wt.1 + Wt.2 ≤ W * L^3 * B / M + T * δ^2 := by
    simpa only [Wt, W, T, L, B, M, δ, Ω, htemp] using hrest
  have hcub : stableCubic D (stableTimeRange D h) ≤ E * L^E * B / M + E * δ^3 :=
    hcubic D hN htemp h
  have hpow3 : L^3 ≤ L^C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by exact_mod_cast hC3)
  have hpowE : L^E ≤ L^C := Real.rpow_le_rpow_of_exponent_le hL hCE
  have hterm {x y : ℝ} (hxy : x ≤ y) (c : ℝ) (hc : 0 ≤ c) :
      c*x*B/M ≤ c*y*B/M :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hc) hB) hM.le
  calc
    _ ≤ (W * L^3 * B / M + T * δ^2) + (E * L^E * B / M + E * δ^3) :=
      add_le_add hrest' hcub
    _ ≤ (W * L^C * B / M + T * δ^2) + (E * L^C * B / M + E * δ^2) :=
      add_le_add (add_le_add (hterm hpow3 W hW) le_rfl)
        (add_le_add (hterm hpowE E hE.le) (mul_le_mul_of_nonneg_left hδ3 hE.le))
    _ = (W+E)*L^C*B/M + (T+E)*δ^2 := by ring
    _ ≤ C * L^C * B / M + C * δ^2 :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (zero_le_one.trans hL) C))
        hB) hM.le) (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end SKUpper
