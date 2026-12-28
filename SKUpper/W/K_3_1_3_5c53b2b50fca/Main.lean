module
public import SKUpper.Statements.I.QuantileTangent
public import SKUpper.Statements.I.ProfileContinuity
public import SKUpper.Statements.I.QuantileTangentParts

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SKUpper
open Paper QuantitativeFollowup QuantitativePaper

private theorem trialValue_at_one (D : Trial) (hρ : D.ρ = 1) :
    trialValue D = parisiPDEFunctional D.β 0 D.profile.val := by
  unfold trialValue fieldFunctional
  rw [hρ, sub_self]
  exact vectorMeasureFunctional_zero D.N D.positiveSize D.profile.val D.β
    D.positiveBeta.ne' D.s

private theorem vectorOverlap_at_zero {n : ℕ} (hn : 0 < n) (μ : Paper.ParisiMeasure)
    (β s : ℝ) (hβ : β ≠ 0) (q : Level) :
    vectorMeanOverlap (n := n) μ β 0 s (by norm_num) q = FRSB.Gamma β μ q := by
  let overlap := vectorMeanOverlapReal (n := n) μ β 0 s (by norm_num)
  let tail := vectorOverlapDeficit (n := n) μ β 0 s (by norm_num)
  let scalarTail := selectedParisiG β 0 hβ μ
  have hscale : β ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero _ hβ) (by norm_num)

  have hd (x : Level) :
      β ^ 2 / 2 * (tail x - ∫ y : Level, tail y ∂(μ : Measure Level)) =
        scalarTail x - ∫ y : Level, scalarTail y ∂(μ : Measure Level) := by
    let ν := diracOverlap (x : ℝ) x.property
    have hv := hasDerivWithinAt_vectorMeasureFunctional_mix_deficit hn μ ν β 0 s hβ
      (by norm_num)
    simp_rw [vectorMeasureFunctional_zero n hn _ β hβ s] at hv
    have hs := hasDerivWithinAt_parisiPDEFunctional_mix_G_Icc β 0 hβ μ ν
    have he := (uniqueDiffOn_Icc_zero_one 0 (by norm_num)).eq_deriv _ hv hs
    simpa [ν, diracOverlap, tail, scalarTail] using he
  have ht : EqOn (fun x => β ^ 2 / 2 * tail x) scalarTail (Icc 0 1) := by
    intro x hx
    have h := hd ⟨x, hx⟩
    have h₁ := hd (1 : Level)
    have hv₁ : tail 1 = 0 := by simp [tail, vectorOverlapDeficit, transportDeficit]
    have hs₁ : scalarTail 1 = 0 := by simp [scalarTail, selectedParisiG, parisiG]
    change β ^ 2 / 2 * (tail 1 - _) = scalarTail 1 - _ at h₁
    rw [hv₁, hs₁] at h₁
    change β ^ 2 / 2 * tail x = scalarTail x
    change β ^ 2 / 2 * (tail x - _) = scalarTail x - _ at h
    linarith only [h, h₁]
  have ho : Continuous overlap := continuous_vectorMeanOverlapReal μ β 0 s (by norm_num)
  have hi : EqOn overlap (FRSB.Gamma β μ) (Ioo 0 1) := by
    intro x hx
    have hc : Continuous (fun y : ℝ => overlap y - y) := ho.sub continuous_id
    have hv := (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x 1)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul (β ^ 2 / 2)
    change HasDerivAt (fun y => β ^ 2 / 2 * tail y) (β ^ 2 / 2 * -(overlap x - x)) x at hv
    have hs := hasDerivAt_selectedParisiG β 0 hβ μ x hx
    have he := ht.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2)
    have hd' := (hv.congr_of_eventuallyEq he.symm).unique hs
    rw [← FRSB.Gamma_eq_selectedSecondMoment β hβ μ x] at hd'
    have hsub := mul_left_cancel₀ hscale hd'
    linarith only [hsub]
  have he := hi.of_subset_closure ho.continuousOn (FRSB.continuousOn_Gamma β hβ μ)
    Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  have hq := he q.property
  simpa [overlap, vectorMeanOverlapReal, projIcc_of_mem zero_le_one q.property] using hq

private theorem overlap_at_one (D : Trial) (hρ : D.ρ = 1) (q : Level) :
    expectedSelfOverlap D q = HexagonPaper.scalarVarianceGamma (D.β ^ 2) D.profile.val q := by
  have ht : oldTime D = 0 := by simp [oldTime, hρ]
  unfold expectedSelfOverlap HexagonPaper.scalarVarianceGamma
  simp only [Real.sqrt_sq D.positiveBeta.le]
  generalize oldTimeBound D = h
  revert h
  rw [ht]
  intro h
  exact vectorOverlap_at_zero D.positiveSize D.profile.val D.β D.s D.positiveBeta.ne' q

private theorem scalar_floor_comparison (floor : QuantileTangentFloorStatement)
    (β : ℝ) (hβ : 0 < β) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2))
    (μ ν : Profile s) :
    parisiPDEFunctional β 0 ν.val - parisiPDEFunctional β 0 μ.val ≤
      β ^ 2 / 2 * (∫ w, ((parisiFreeQuantile μ.val s w : ℝ) -
        FRSB.Gamma β μ.val (parisiFreeQuantile μ.val s w)) *
        ((parisiFreeQuantile ν.val s w : ℝ) - parisiFreeQuantile μ.val s w) ∂freeRanks s) +
      β ^ 2 / 4 * (∫ w, ((parisiFreeQuantile ν.val s w : ℝ) -
        parisiFreeQuantile μ.val s w) ^ 2 ∂freeRanks s) := by
  let D : Trial := ⟨1, β, 1, s, by norm_num, hβ, by norm_num, hs, μ⟩
  have h := floor D ν
  have hρ : D.ρ = 1 := rfl
  have hρ' : (atProfile D ν).ρ = 1 := rfl
  rw [trialValue_at_one (atProfile D ν) hρ', trialValue_at_one D hρ] at h
  simp_rw [overlap_at_one D hρ, HexagonPaper.scalarVarianceGamma, Real.sqrt_sq D.positiveBeta.le] at h
  simpa only [fieldSpeed, hρ, mul_one, freeRankVelocity, rankDistanceSq, canonicalFreeRank,
    freeQuantile, atProfile, D] using h

private def rootMix (μ : Paper.ParisiMeasure) (s : ℝ) : Paper.ParisiMeasure :=
  parisiMix μ (diracOverlap 0 (by norm_num)) s

private theorem rootMix_cdf (μ : Paper.ParisiMeasure) {s x : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    parisiCDF (rootMix μ s) x = (1 - s) * parisiCDF μ x + s := by
  simp [rootMix, parisiCDF_mix _ _ _ _ hs, hx]

private theorem rootMix_mem_floor (μ : Paper.ParisiMeasure) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : rootMix μ s ∈ scalarFloor s := by
  rw [mem_scalarFloor_iff, zeroMass_eq_parisiCDF_zero, rootMix_cdf μ hs le_rfl]
  have h := mul_nonneg (sub_nonneg.mpr hs.2) (parisiCDF_nonneg μ 0)
  linarith

private theorem rootMix_freeQuantile (μ : Paper.ParisiMeasure) {s r : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs₁ : s < 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    parisiFreeQuantile (rootMix μ s) s ((1 - s) * r) = totalQuantile μ r := by
  apply Subtype.ext
  change parisiQuantile (rootMix μ s) (s + (1 - s) * r) = parisiQuantile μ r
  have hc := sub_pos.mpr hs₁
  have hsr : s + (1 - s) * r ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg hs.1 (mul_nonneg hc.le hr.1.le)
    · nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hr.2.le)]
  have htest (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      parisiQuantile (rootMix μ s) (s + (1 - s) * r) ≤ x ↔ parisiQuantile μ r ≤ x := by
    rw [parisiQuantile_le_iff _ _ _ hx, parisiQuantile_le_iff _ _ _ hx,
      quantileLevel_eq hsr, quantileLevel_eq ⟨hr.1.le, hr.2.le⟩,
      rootMix_cdf μ hs hx.1, add_comm s, add_le_add_iff_right, mul_le_mul_iff_right₀ hc]
  exact le_antisymm ((htest _ (parisiQuantile_mem μ r)).2 le_rfl)
    ((htest _ (parisiQuantile_mem (rootMix μ s) _)).1 le_rfl)

private theorem integral_freeRanks_rescale {s : ℝ} (hs : s < 1) (f g : ℝ → ℝ)
    (hfg : EqOn (fun r => f ((1 - s) * r)) g (Ioo (0 : ℝ) 1)) :
    (∫ w, f w ∂freeRanks s) = (1 - s) * ∫ r, g r ∂freeRanks 0 := by
  have hc : 0 ≤ 1 - s := sub_nonneg.mpr hs.le
  have h₁ : (∫ w, f w ∂freeRanks s) = ∫ w in (0 : ℝ)..(1 - s), f w := by
    rw [freeRanks, Measure.restrict_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hc]
  have h₂ : (∫ r, g r ∂freeRanks 0) = ∫ r in (0 : ℝ)..1, g r := by
    rw [freeRanks, sub_zero, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      intervalIntegral.integral_of_le zero_le_one]
  have hchange := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f (1 - s)
  simp only [smul_eq_mul, mul_zero, mul_one] at hchange
  rw [h₁, h₂, ← hchange]
  congr 1
  apply intervalIntegral.integral_congr_uIoo
  rwa [uIoo_of_le zero_le_one]

private theorem gamma_continuous (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    Continuous (fun q : Level => FRSB.Gamma β μ q) :=
  continuousOn_iff_continuous_domRestrict.mp (FRSB.continuousOn_Gamma β hβ μ)

private theorem gamma_mem (β : ℝ) (μ : Paper.ParisiMeasure) (q : Level) :
    FRSB.Gamma β μ q ∈ Icc (0 : ℝ) 1 :=
  ⟨scalarGamma_nonneg β μ q, scalarGamma_le_one β μ q q.property⟩

private theorem scalar_comparison (floor : QuantileTangentFloorStatement)
    (continuity : ScalarProfileContinuityStatement)
    (β : ℝ) (hβ : 0 < β) (μ ν : Paper.ParisiMeasure) :
    parisiPDEFunctional β 0 ν - parisiPDEFunctional β 0 μ ≤
      β ^ 2 / 2 * (∫ r, (canonicalTotalRank μ r - FRSB.Gamma β μ (canonicalTotalRank μ r)) *
        (canonicalTotalRank ν r - canonicalTotalRank μ r) ∂freeRanks 0) +
      β ^ 2 / 4 * rankDistanceSq 0 (canonicalTotalRank ν) (canonicalTotalRank μ) := by
  let s (j : ℕ) : ℝ := 1 / ((j : ℝ) + 2)
  have hs (j : ℕ) : s j ∈ Ioc (0 : ℝ) (1 / 2) := by
    change 0 < s j ∧ s j ≤ 1 / 2
    dsimp only [s]
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hs₁ (j : ℕ) : s j < 1 := (hs j).2.trans_lt (by norm_num)
  have hsI (j : ℕ) : s j ∈ Icc (0 : ℝ) 1 := ⟨(hs j).1.le, (hs₁ j).le⟩
  have hs₀ : Tendsto s atTop (𝓝 0) := by
    simpa only [s, Nat.cast_add, Nat.cast_ofNat] using (tendsto_add_atTop_iff_nat 2).2
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdist (η : Paper.ParisiMeasure) :
      Tendsto (fun j => parisiCDFDistance (rootMix η (s j)) η) atTop (𝓝 0) := by
    have hwithin : Tendsto s atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hs₀, Eventually.of_forall hsI⟩
    exact (tendsto_parisiCDFDistance_mix_left η (diracOverlap 0 (by norm_num))).comp hwithin
  obtain ⟨_, _, hμ, hΓ⟩ := continuity β hβ μ (fun j => rootMix μ (s j)) (hdist μ)
  obtain ⟨_, _, hν, _⟩ := continuity β hβ ν (fun j => rootMix ν (s j)) (hdist ν)
  let pair (η : Paper.ParisiMeasure) (r : ℝ) : ℝ :=
    (canonicalTotalRank μ r - FRSB.Gamma β η (canonicalTotalRank μ r)) *
      (canonicalTotalRank ν r - canonicalTotalRank μ r)
  have hpair : Tendsto (fun j => ∫ r, pair (rootMix μ (s j)) r ∂freeRanks 0) atTop
      (𝓝 (∫ r, pair μ r ∂freeRanks 0)) := by
    let : IsFiniteMeasure (freeRanks 0) := by unfold freeRanks; infer_instance
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · intro j
      have hg := (gamma_continuous β hβ.ne' (rootMix μ (s j))).measurable.comp
        (parisiOverlapQuantile_measurable μ)
      exact (((parisiQuantile_measurable μ).sub hg).mul
        ((parisiQuantile_measurable ν).sub (parisiQuantile_measurable μ))).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      refine Eventually.of_forall fun r => ?_
      have bound {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
          ‖x - y‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      dsimp only [pair]
      rw [norm_mul]
      exact (mul_le_mul (bound (parisiQuantile_mem μ r) (gamma_mem β _ (totalQuantile μ r)))
        (bound (parisiQuantile_mem ν r) (parisiQuantile_mem μ r)) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · exact Eventually.of_forall fun r =>
        (tendsto_const_nhds.sub (hΓ.tendsto_at (totalQuantile μ r))).mul tendsto_const_nhds
  have hstep (j : ℕ) :
      parisiPDEFunctional β 0 (rootMix ν (s j)) - parisiPDEFunctional β 0 (rootMix μ (s j)) ≤
        β ^ 2 / 2 * ((1 - s j) * ∫ r, pair (rootMix μ (s j)) r ∂freeRanks 0) +
        β ^ 2 / 4 * ((1 - s j) * rankDistanceSq 0 (canonicalTotalRank ν) (canonicalTotalRank μ)) := by
    let Q := parisiFreeQuantile (rootMix μ (s j)) (s j)
    let R := parisiFreeQuantile (rootMix ν (s j)) (s j)

    have hQ {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) := rootMix_freeQuantile μ (hsI j) (hs₁ j) hr
    have hR {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) := rootMix_freeQuantile ν (hsI j) (hs₁ j) hr
    have hlinear := integral_freeRanks_rescale (hs₁ j)
      (fun w => ((Q w : ℝ) - FRSB.Gamma β (rootMix μ (s j)) (Q w)) * ((R w : ℝ) - Q w))
      (pair (rootMix μ (s j))) (by intro r hr; dsimp only [Q, R, pair]; rw [hQ hr, hR hr])
    have hsquare := integral_freeRanks_rescale (hs₁ j) (fun w => ((R w : ℝ) - Q w) ^ 2)
      (fun r => (canonicalTotalRank ν r - canonicalTotalRank μ r) ^ 2)
      (by intro r hr; dsimp only [Q, R]; rw [hQ hr, hR hr])
    unfold rankDistanceSq
    rw [← hlinear, ← hsquare]
    exact scalar_floor_comparison floor β hβ (hs j)
      ⟨_, rootMix_mem_floor μ (hsI j)⟩ ⟨_, rootMix_mem_floor ν (hsI j)⟩
  have hfactor : Tendsto (fun j => 1 - s j) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hs₀
  have hrhs := ((hfactor.mul hpair).const_mul (β ^ 2 / 2)).add
    ((hfactor.mul_const (rankDistanceSq 0 (canonicalTotalRank ν) (canonicalTotalRank μ))).const_mul
      (β ^ 2 / 4))
  simpa only [one_mul, pair] using
    le_of_tendsto_of_tendsto (hν.sub hμ) hrhs (Eventually.of_forall hstep)

private theorem cdf_map (μ : Paper.ParisiMeasure) {T : Level → Level}
    (hT : Measurable T) (x : Level) :
    parisiCDF (μ.map T) x = (μ : Measure Level).real (T ⁻¹' Iic x) := by
  change ((μ.map T : Measure Level) (Iic x)).toReal = _
  rw [ProbabilityMeasure.map_apply' μ hT.aemeasurable measurableSet_Iic, Measure.real]

private theorem totalQuantile_map (μ : Paper.ParisiMeasure) {T : Level → Level}
    (hc : Continuous T) (hm : Monotone T) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    totalQuantile (μ.map T) r = T (totalQuantile μ r) := by
  have htest (η : Paper.ParisiMeasure) (x : Level) :
      totalQuantile η r ≤ x ↔ r ≤ parisiCDF η x := by
    change parisiQuantile η r ≤ (x : ℝ) ↔ _
    rw [parisiQuantile_le_iff η r x x.property, quantileLevel_eq ⟨hr.1.le, hr.2.le⟩]
  let q := totalQuantile μ r
  let q' := totalQuantile (μ.map T) r
  apply le_antisymm
  · apply (htest _ _).2
    rw [cdf_map μ hc.measurable]
    exact ((htest μ q).1 le_rfl).trans (measureReal_mono fun _ hx => hm hx)
  · have hmass : r ≤ (μ : Measure Level).real (T ⁻¹' Iic q') := by
      rw [← cdf_map μ hc.measurable]
      exact (htest (μ.map T) q').1 le_rfl
    have hne : (T ⁻¹' Iic q').Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hmass
      exact (not_le_of_gt hr.1) hmass

    obtain ⟨x, hx⟩ := ((isClosed_Iic.preimage hc).isCompact).exists_isGreatest hne
    have hset : T ⁻¹' Iic q' = Iic x := by
      ext y
      exact ⟨fun hy => hx.2 hy, fun hy => (hm hy).trans hx.1⟩
    rw [hset] at hmass
    exact (hm ((htest μ x).2 hmass)).trans hx.1

private theorem scalar_excess_bound (floor : QuantileTangentFloorStatement)
    (continuity : ScalarProfileContinuityStatement)
    (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) :
    β ^ 2 / 4 * (∫ r, (canonicalTotalRank μ r - FRSB.Gamma β μ (canonicalTotalRank μ r)) ^ 2
      ∂freeRanks 0) ≤ scalarExcess β μ := by
  let T (q : Level) : Level := ⟨FRSB.Gamma β μ q, gamma_mem β μ q⟩
  have hc : Continuous T := (gamma_continuous β hβ.ne' μ).subtype_mk _
  have hm : Monotone T := fun q x h => scalarGamma_monotoneOn β hβ.ne' μ q.property x.property h
  let ν := μ.map T
  let gap (r : ℝ) : ℝ := canonicalTotalRank μ r - FRSB.Gamma β μ (canonicalTotalRank μ r)
  have hshift (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      canonicalTotalRank ν r - canonicalTotalRank μ r = -gap r := by
    have h := congrArg Subtype.val (totalQuantile_map μ hc hm hr)
    change canonicalTotalRank ν r = FRSB.Gamma β μ (canonicalTotalRank μ r) at h
    dsimp only [gap]
    rw [h]
    ring
  have hlinear : (∫ r, gap r * (canonicalTotalRank ν r - canonicalTotalRank μ r) ∂freeRanks 0) =
      -(∫ r, gap r ^ 2 ∂freeRanks 0) := by
    rw [← integral_neg, freeRanks, sub_zero]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [hshift r hr]
    ring
  have hsquare : rankDistanceSq 0 (canonicalTotalRank ν) (canonicalTotalRank μ) =
      ∫ r, gap r ^ 2 ∂freeRanks 0 := by
    unfold rankDistanceSq
    rw [freeRanks, sub_zero]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [hshift r hr, neg_sq]
  have h := scalar_comparison floor continuity β hβ μ ν
  change _ ≤ β ^ 2 / 2 * (∫ r, gap r * (canonicalTotalRank ν r - canonicalTotalRank μ r)
    ∂freeRanks 0) + _ at h
  rw [hlinear, hsquare] at h
  have hvalue : parisiPDEValue β 0 ≤ parisiPDEFunctional β 0 ν :=
    csInf_le (bddBelow_parisiPDESet β hβ.ne' 0) ⟨ν, rfl⟩
  change β ^ 2 / 4 * (∫ r, gap r ^ 2 ∂freeRanks 0) ≤ _
  unfold scalarExcess
  linarith only [h, hvalue]

public theorem quantileTangentUnrestrictedScalarEndpoint_of_deps :
    SKUpper.QuantileTangentFloorStatement → SKUpper.ProfileContinuityStatement →
      SKUpper.QuantileTangentUnrestrictedScalarEndpointStatement := by
  intro floor continuity
  refine ⟨overlap_at_one, ?_, ?_⟩
  · intro β hβ μ ν
    simpa only [HexagonPaper.scalarVarianceGamma, Real.sqrt_sq hβ.le] using
      scalar_comparison floor continuity.2.2.2 β hβ μ ν
  · intro β hβ μ
    simpa only [HexagonPaper.scalarVarianceGamma, Real.sqrt_sq hβ.le] using
      scalar_excess_bound floor continuity.2.2.2 β hβ μ

end SKUpper
