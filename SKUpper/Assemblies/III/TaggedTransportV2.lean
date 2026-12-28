module
public import SKUpper.Statements.III.TaggedTransportV2
public import SKUpper.Statements.III.CompensatedSourceParts

public section
noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal Topology
namespace SKUpper

private theorem positiveTrialTime {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : SectionFive D K tag) : 0 < D.ρ := by
  rcases tag with _ | _ | _
  · exact h.2.2.2.1
  · obtain ⟨μ, _, _, hpen⟩ := h.2.2.2.2
    exact hpen.1
  · obtain ⟨_, μ, _, hpen⟩ := h.2.2.2.2
    exact hpen.1

private theorem fieldSpeedPositive {D : Trial} (ht : 0 < D.ρ) :
    0 < fieldSpeed D.β D.ρ :=
  mul_pos (pow_pos D.positiveBeta _) ht

private theorem incidentVarianceNonneg (D : Trial) : 0 ≤ incidentVariance D := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have ht : 0 ≤ oldTime D := by unfold oldTime; linarith [D.timeRange.2]
  unfold incidentVariance
  positivity

private theorem scalarSpeedPositive {D : Trial} (ht : 0 < D.ρ) : 0 < scalarSpeed D :=
  add_pos_of_pos_of_nonneg (fieldSpeedPositive ht) (incidentVarianceNonneg D)

private def meanClock (D : Trial) (p : Level) : Level :=
  projIcc 0 1 zero_le_one
    ((fieldSpeed D.β D.ρ * (p : ℝ) + incidentVariance D * expectedSelfOverlap D p) /
      scalarSpeed D)

private theorem expectedSelfOverlapBounds (D : Trial) (p : Level) :
    expectedSelfOverlap D p ∈ Icc 0 1 :=
  QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p

private theorem expectedSelfOverlapZero (D : Trial) : expectedSelfOverlap D 0 = 0 :=
  QuantitativeFollowup.vectorMeanOverlap_zero D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem meanClockValue {D : Trial} (ht : 0 < D.ρ) (p : Level) :
    (meanClock D p : ℝ) =
      (fieldSpeed D.β D.ρ * (p : ℝ) + incidentVariance D * expectedSelfOverlap D p) /
        scalarSpeed D := by
  have hfield := fieldSpeedPositive ht
  have hi := incidentVarianceNonneg D
  have hspeed := scalarSpeedPositive ht
  have hm := expectedSelfOverlapBounds D p
  unfold meanClock
  rw [projIcc_of_mem _]
  refine ⟨div_nonneg (add_nonneg (mul_nonneg hfield.le p.property.1) (mul_nonneg hi hm.1))
    hspeed.le, (div_le_one hspeed).2 ?_⟩
  unfold scalarSpeed
  simpa using add_le_add (mul_le_mul_of_nonneg_left p.property.2 hfield.le)
    (mul_le_mul_of_nonneg_left hm.2 hi)

private theorem meanClockStrictMono {D : Trial} (ht : 0 < D.ρ) :
    StrictMono (meanClock D) := by
  have hold : oldTime D < 1 := by unfold oldTime; linarith
  have hm : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β (oldTime D)
      D.s D.positiveBeta.ne' hold
  intro p q hpq
  change (meanClock D p : ℝ) < (meanClock D q : ℝ)
  rw [meanClockValue ht, meanClockValue ht]
  exact (div_lt_div_iff_of_pos_right (scalarSpeedPositive ht)).2
    (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hpq (fieldSpeedPositive ht))
      (mul_le_mul_of_nonneg_left (hm hpq.le) (incidentVarianceNonneg D)))

private theorem varianceMapZero (D : Trial) : varianceMap D 0 = meanClock D 0 := by
  classical
  have hanchor : (0 : ℝ) ∈ clockAnchors D := Or.inr (by simp)
  have hext : extendedMean D 0 = 0 := by
    change (if (0 : ℝ) ∈ clockAnchors D then anchorMean D 0 else _) = 0
    rw [ite_eq_left hanchor]
    simp [anchorMean]
  unfold varianceMap meanClock
  rw [hext, expectedSelfOverlapZero]

private theorem varianceMapAtSupport {D : Trial} {p : Level} (hp : p ∈ freeSupport D)
    (hp1 : p ≠ 1) : varianceMap D p = meanClock D p := by
  by_cases h : p = 0
  · subst p
    exact varianceMapZero D
  have hp0 : (p : ℝ) ≠ 0 := fun he => h (Subtype.ext he)
  have hp1' : (p : ℝ) ≠ 1 := fun he => hp1 (Subtype.ext he)
  have hanchor : (p : ℝ) ∈ clockAnchors D := Or.inl ⟨p, hp, rfl⟩
  have hq : projIcc 0 1 zero_le_one (p : ℝ) = p :=
    projIcc_of_mem zero_le_one p.property
  have hext : extendedMean D p = expectedSelfOverlap D p := by
    simp [extendedMean, hanchor, anchorMean, hp0, hp1', hq]
  unfold varianceMap meanClock
  rw [hext]

private theorem varianceMapInteriorAtSupport {D : Trial} (ht : 0 < D.ρ)
    {p : Level} (hp : p ∈ freeSupport D ∩ physicalInterior) :
    (varianceMap D p : ℝ) ∈ Ioo 0 1 := by
  have hp0 : 0 < (p : ℝ) := hp.2.1
  have hp1 : (p : ℝ) < 1 := hp.2.2
  have hp1' : p ≠ 1 := fun he => hp1.ne (congrArg Subtype.val he)
  rw [varianceMapAtSupport hp.1 hp1', meanClockValue ht]
  have hfield := fieldSpeedPositive ht
  have hi := incidentVarianceNonneg D
  have hspeed := scalarSpeedPositive ht
  have hm := expectedSelfOverlapBounds D p
  refine ⟨div_pos (add_pos_of_pos_of_nonneg (mul_pos hfield hp0) (mul_nonneg hi hm.1))
    hspeed, (div_lt_one hspeed).2 ?_⟩
  unfold scalarSpeed
  simpa using add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp1 hfield)
    (mul_le_mul_of_nonneg_left hm.2 hi)

private theorem freeMeasureSingleton {D : Trial}
    (h : ∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z) (p : Level) :
    freeMeasure D {p} = 0 := by
  rw [freeMeasure, ← QuantitativeFollowup.parisiFreeQuantile_printed_open_map,
    Measure.map_apply (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
      (measurableSet_singleton p)]
  have he : {w | freeQuantile D w ≠ p}ᶜ = freeQuantile D ⁻¹' {p} := by ext w; simp
  exact he ▸ ae_iff.1 (h p)

private theorem varianceMapAe {D : Trial} (hone : freeMeasure D {1} = 0) :
    varianceMap D =ᵐ[(D.profile.val : Measure Level)] meanClock D := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  rw [← QuantitativeFollowup.root_add_parisiFreeMeasure D.profile.val D.s hs D.profile.property]
  refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ?_ _, ?_⟩
  · have hz : QuantitativePaper.zeroOverlap = (0 : Level) := Subtype.ext rfl
    simpa only [hz, ae_dirac_eq, Filter.eventually_pure] using varianceMapZero D
  · have hn : ∀ᵐ q ∂freeMeasure D, q ≠ 1 := ae_iff.2 (by simpa using hone)
    filter_upwards [(freeMeasure D).support_mem_ae, hn] with q hq hq1
    exact varianceMapAtSupport hq hq1

private theorem imageCdfAtSupport {D : Trial} (ht : 0 < D.ρ) (hone : freeMeasure D {1} = 0)
    {p : Level} (hp : p ∈ freeSupport D) (hp1 : p ≠ 1) :
    Paper.parisiCDF (imageProfile D) (varianceMap D p) = cdf D p := by
  have hmono := meanClockStrictMono ht
  have hmeas := hmono.monotone.measurable
  have hmap : (imageProfile D : Measure Level) = (D.profile.val : Measure Level).map (meanClock D) :=
    Measure.map_congr (varianceMapAe hone)
  change ((imageProfile D : Measure Level) (Iic (varianceMap D p))).toReal =
    ((D.profile.val : Measure Level) (Iic p)).toReal
  rw [varianceMapAtSupport hp hp1, hmap, Measure.map_apply hmeas measurableSet_Iic]
  have he : meanClock D ⁻¹' Iic (meanClock D p) = Iic p := by
    ext q
    exact hmono.le_iff_le
  rw [he]

private theorem curvatureAtInterior (D : Trial) (hd : 0 < scalarSpeed D)
    (p : Level) (hp : (p : ℝ) < 1) :
    4 * rightCurvature D p / scalarSpeed D ^ 2 =
      4 * ∫ ω, FRSB.D (Real.sqrt (scalarSpeed D)) (imageProfile D) p ω ^ 2 -
        2 * Paper.parisiCDF (imageProfile D) p *
          FRSB.C (Real.sqrt (scalarSpeed D)) (imageProfile D) p ω ^ 3
        ∂Paper.canonicalBrownianMeasure := by
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  have hβ : β ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  let S := FRSB.curvatureEvolutionSource β hβ μ μ
  have hS : ContinuousWithinAt S (Ici (p : ℝ)) (p : ℝ) := by
    exact continuousWithinAt_const.mul
      ((FRSB.continuous_fixedStateJetPower β hβ μ μ 2 2).continuousWithinAt.sub
        ((continuousWithinAt_const.mul (FRSB.parisiCDF_continuousWithinAt_right μ p)).mul
          (FRSB.continuous_fixedStateJetPower β hβ μ μ 1 3).continuousWithinAt))
  have hmem : (p : ℝ) ∈ Icc (p : ℝ) 1 := ⟨le_rfl, hp.le⟩
  let : Fact ((p : ℝ) ∈ Icc (p : ℝ) 1) := ⟨hmem⟩
  have hdS : HasDerivWithinAt (fun t => ∫ r in (p : ℝ)..t, S r) (S p)
      (Icc (p : ℝ) 1) (p : ℝ) :=
    intervalIntegral.integral_hasDerivWithinAt_right (by simp)
      (FRSB.measurable_curvatureEvolutionSource β hβ μ μ).stronglyMeasurable.stronglyMeasurableAtFilter
      (hS.mono Icc_subset_Ici_self)
  have hderiv : HasDerivWithinAt (FRSB.curvatureMoment2 β μ) (S p)
      (Ici (p : ℝ)) (p : ℝ) := by
    have h₁ : HasDerivWithinAt (FRSB.curvatureMoment2 β μ) (S p)
        (Icc (p : ℝ) 1) (p : ℝ) := by
      apply (hdS.const_add (FRSB.curvatureMoment2 β μ p)).congr
      · intro t ht
        have hdiff := FRSB.curvatureMoment2_interval_integral β hβ μ
          p.property ⟨p.property.1.trans ht.1, ht.2⟩
        exact sub_eq_iff_eq_add'.mp hdiff
      · simp
    apply h₁.congr_set
    filter_upwards [Iio_mem_nhds hp] with t ht
    exact propext ⟨fun ht' => ht'.1, fun ht' => ⟨ht', ht.le⟩⟩
  have himg : imageMultiplier D = fun t => scalarSpeed D * FRSB.curvatureMoment2 β μ t := rfl
  have hpne : p ≠ 1 := by
    rintro rfl
    norm_num at hp
  rw [rightCurvature, ite_eq_right hpne, himg,
    (hderiv.const_mul (scalarSpeed D)).derivWithin (uniqueDiffWithinAt_Ici _)]
  have hvalue := FRSB.curvatureEvolutionSource_self_physical β hβ μ p.property
  change S p = _ at hvalue
  rw [hvalue, show β ^ 2 = scalarSpeed D from Real.sq_sqrt hd.le]
  field_simp
  rfl

theorem taggedCurvatureIntegral_eq
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (htag : tag ≠ .ordinary)
    (h : SectionFive D K tag) {p : Level} (hp : p ∈ freeSupport D ∩ physicalInterior) :
    4 * rightCurvature D (varianceMap D p) / scalarSpeed D ^ 2 = taggedScalarCurvatureIntegral D p := by
  have ht := positiveTrialTime h
  have hone := freeMeasureSingleton (source.2.2.2 D K tag ⟨h.1, h.2.1, h⟩ htag).1 1
  have hp1 : p ≠ 1 := fun he => hp.2.2.ne (congrArg Subtype.val he)
  unfold taggedScalarCurvatureIntegral
  rw [curvatureAtInterior D (scalarSpeedPositive ht) (varianceMap D p)
    (varianceMapInteriorAtSupport ht hp).2, imageCdfAtSupport ht hone hp.1 hp1]

theorem taggedCumulantRestrictedTransport_of_joint_moments
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (disconnect : TaggedDisconnectedCancellationV2Statement)
    (later : TaggedJointLaterMomentV2Statement) (other : TaggedJointOtherMomentV2Statement) :
    TaggedCumulantRestrictedTransportStatement := by
  intro D K tag htag hD p hp
  have hCurvature := taggedCurvatureIntegral_eq source htag hD hp
  obtain ⟨hDiscSingle, hDiscProtected⟩ := disconnect D K tag htag hD p hp
  obtain ⟨hLaterSingle, hLaterProtected⟩ := later D K tag htag hD p hp
  refine ⟨fun A => (hDiscSingle A).trans ((hLaterSingle A).trans hCurvature.symm), ?_⟩
  intro q hq hqp A r s hr hs
  rw [hDiscProtected q hq hqp A r s hr hs]
  by_cases h : r = p ∧ s = p
  · rw [if_pos h, h.1, h.2, hLaterProtected q hq hqp A, hCurvature]
  · rw [if_neg h, other D K tag htag hD p q hp hq hqp A r s hr hs h]

end SKUpper
