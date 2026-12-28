module
public import SKUpper.Statements.III.SingleForkFarShellV2
public import SKUpper.Statements.III.SingleForkResponse
public import SKUpper.Statements.III.SingleForkRemainder
public import SKUpper.Assemblies.III.SingleForkNearCurvatureV2
public import SKUpper.Statements.II.CommonRootWidth
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Statements.II.VarianceMapTransport

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SKUpper

local instance (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite _ _

private theorem nonordinary_clock (transport : VarianceMapTransportStatement) (D : Trial)
    (K : Constants D.β) (tag : TrialClass) (hTag : tag ≠ .ordinary)
    (hTrial : SectionFive D K tag) : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
  have h := transport D K tag hTrial
  cases tag with
  | ordinary => exact (hTag rfl).elim
  | hard => exact h
  | middle => exact h

private theorem farShell_subset_bandInterior (D : Trial) (j m : ℕ) (far : ℝ) :
    farShell D j m far ⊆ cdfBand D j ∩ physicalInterior := by
  rintro q ⟨hBand, _, hPos, hBelow, _⟩
  exact ⟨hBand, hPos, hBelow⟩

private theorem measurableSet_farShell (D : Trial) (j m : ℕ) (far : ℝ)
    (hCdf : Measurable (fun q : Level => cdf D q)) (hClock : Measurable (varianceMap D)) :
    MeasurableSet (farShell D j m far) := by
  have hVal : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  have hMap := hVal.comp hClock
  unfold farShell cdfBand
  dsimp only
  refine (MeasurableSet.inter ?_ ?_)
  · refine (MeasurableSet.const _).inter ((measurableSet_le measurable_const hCdf).inter ?_)
    exact (measurableSet_lt hCdf measurable_const).union
      ((MeasurableSet.const _).inter (measurableSet_eq_fun hCdf measurable_const))
  · exact (MeasurableSet.const _).inter ((measurableSet_lt measurable_const hVal).inter
      ((measurableSet_lt hVal measurable_const).inter
        ((measurableSet_lt measurable_const hMap).inter
          ((measurableSet_le measurable_const hMap).inter
            (measurableSet_lt hMap measurable_const)))))

private theorem ae_prescribedOriginal_farShell (D : Trial) (j m : ℕ) (far : ℝ)
    (hI : MeasurableSet (farShell D j m far)) :
    ∀ᵐ q ∂(freeMeasure D).restrict (farShell D j m far), prescribedOriginal D q := by
  have hSupport : ∀ᵐ q ∂freeMeasure D, q ∈ freeSupport D := Measure.support_mem_ae
  filter_upwards [ae_restrict_mem hI, ae_mono Measure.restrict_le_self hSupport] with q hq hs
  exact ⟨(farShell_subset_bandInterior D j m far hq).2, hs⟩

private theorem integrable_farDisplacement (D : Trial) (hSpeed : 0 < scalarSpeed D)
    (hClock : Continuous (varianceMap D)) (I : Set Level) :
    Integrable (singleForkFarDisplacement D) ((freeMeasure D).restrict I) := by
  have : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hGamma : Continuous (fun q : Level => imageGamma D q) := by
    apply continuousOn_iff_continuous_domRestrict.mp
    intro p hp
    exact (HexagonPaper.scalar_variance_Gamma_hasDerivWithinAt _ hSpeed _ _ hp).continuousWithinAt
  have hDisplacement : Continuous (singleForkFarDisplacement D) :=
    (hGamma.comp hClock).sub (continuous_subtype_val.comp hClock)
  refine (integrable_const (1 : ℝ)).mono' hDisplacement.measurable.aestronglyMeasurable ?_
  filter_upwards with q
  have h := QuantitativeFollowup.scalarGamma_bound (Real.sqrt (scalarSpeed D))
    (Real.sqrt_pos.mpr hSpeed).ne' (imageProfile D) (varianceMap D q) (varianceMap D q).property
  have hLower : 0 ≤ imageGamma D (varianceMap D q) := h.1
  have hUpper : imageGamma D (varianceMap D q) ≤ 1 := h.2.trans (min_le_left _ _)
  rw [Real.norm_eq_abs, abs_le]
  change -1 ≤ imageGamma D (varianceMap D q) - (varianceMap D q : ℝ) ∧
    imageGamma D (varianceMap D q) - (varianceMap D q : ℝ) ≤ 1
  constructor <;> linarith [(varianceMap D q).property.1, (varianceMap D q).property.2]

private theorem remainder_on_farShell (bound : SingleForkRemainderStatement)
    (β CΔ : ℝ) (hβ : 1 < β) (hCΔ : 1 ≤ CΔ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
        D.β = β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
        ∀ (j m : ℕ) (far : ℝ),
          let I := farShell D j m far
          MeasurableSet I →
          Integrable (fun q => signedHigherRemainder D .oneOriginal q q) ((freeMeasure D).restrict I) ∧
          (∫ q in I, |signedHigherRemainder D .oneOriginal q q| ∂freeMeasure D) ≤
            C * logSize D.N ^ C * TaylorScalePrice D tag .oneOriginal j CΔ := by
  obtain ⟨C₄, hC₄, N₀, fourth⟩ := bound.1 β CΔ hβ hCΔ
  obtain ⟨C, hC, remainder⟩ := bound.2 β CΔ C₄ 1 hβ hCΔ hC₄ (by norm_num)
  refine ⟨C, hC, N₀, ?_⟩
  intro D K tag hBeta hN hTag hTrial j m far I hI
  have hDomain : sourceTestDomain D K tag := ⟨hTrial.1, hTrial.2.1, hTrial⟩
  have hFourth := fourth D K tag hBeta hDomain hN (Or.inl hTag)
  have : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  let Λ := ((freeMeasure D).restrict (farShell D j m far)).toSignedMeasure
  have hVariation : Λ.totalVariation = (freeMeasure D).restrict (farShell D j m far) := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
  have hPrescribed := ae_prescribedOriginal_farShell D j m far hI
  have hDomination : Λ.totalVariation ≤ ENNReal.ofReal 1 • TaylorBandRestriction D j := by
    rw [hVariation, ENNReal.ofReal_one, one_smul]
    exact Measure.restrict_mono (farShell_subset_bandInterior D j m far) le_rfl
  have h := remainder D K tag hBeta hDomain hFourth j Λ (by rwa [hVariation]) hDomination
  rw [hVariation] at h
  exact ⟨h.1, h.2.1⟩

private theorem farShell_displacement_le (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hTrial : SectionFive D K tag) (clock : VarianceClockGeometry D)
    (j m : ℕ) (far Csite : ℝ) (hCsite : 0 ≤ Csite)
    (hExpansion : ∀ q, prescribedOriginal D q →
      ∃ site : ℝ, |site| ≤ Csite / (D.N : ℝ) ∧
        expectedSelfOverlap D q - imageGamma D (varianceMap D q) =
          quadraticCorner D .oneOriginal q q + signedHigherRemainder D .oneOriginal q q + site)
    (hI : MeasurableSet (farShell D j m far))
    (hRemaining : Integrable (fun q =>
      quadraticCorner D .oneOriginal q q - oneOriginalBothFreshQuadratic D q)
      ((freeMeasure D).restrict (farShell D j m far)))
    (hBothFresh : Integrable (oneOriginalBothFreshQuadratic D)
      ((freeMeasure D).restrict (farShell D j m far)))
    (hRemainder : Integrable (fun q => signedHigherRemainder D .oneOriginal q q)
      ((freeMeasure D).restrict (farShell D j m far))) :
    let I := farShell D j m far
    (∫ q in I, |singleForkFarDisplacement D q| ∂freeMeasure D) ≤
      (∫ q in I, |quadraticCorner D .oneOriginal q q - oneOriginalBothFreshQuadratic D q| ∂freeMeasure D) +
      (∫ q in I, |oneOriginalBothFreshQuadratic D q| ∂freeMeasure D) +
      (∫ q in I, |signedHigherRemainder D .oneOriginal q q| ∂freeMeasure D) +
      Csite / (D.N : ℝ) +
      2 * D.ρ * (∫ q in I, |expectedSelfOverlap D q - (q : ℝ)| ∂freeMeasure D) := by
  let I := farShell D j m far
  let η := (freeMeasure D).restrict I
  let Q := fun q => |quadraticCorner D .oneOriginal q q|
  let R := fun q => |signedHigherRemainder D .oneOriginal q q|
  let E := fun q : Level => |expectedSelfOverlap D q - (q : ℝ)|
  let S : Level → ℝ := fun _ => Csite / (D.N : ℝ)
  let W : Level → ℝ := fun q => 2 * D.ρ * E q
  have : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  obtain ⟨_, _, hSpeed, ⟨e, he⟩, _, _, _, _, _, _, hSupportClock, _⟩ := clock
  have hClock : Continuous (varianceMap D) := (funext he : (e : Level → Level) = varianceMap D) ▸ e.continuous
  have hEH : Continuous (expectedSelfOverlap D) :=
    QuantitativeFollowup.continuous_vectorMeanOverlap _ _ _ _ _
  have hE : Integrable E η := by
    apply (integrable_const (1 : ℝ)).mono' (hEH.sub continuous_subtype_val).abs.measurable.aestronglyMeasurable
    filter_upwards with q
    have h : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
      QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D)
        D.s (oldTimeBound D) q
    change ‖|expectedSelfOverlap D q - (q : ℝ)|‖ ≤ 1
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
    constructor <;> linarith [h.1, h.2, q.property.1, q.property.2]
  have hSize : (0 : ℝ) < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hSpeedLower : D.β ^ 2 / 2 ≤ scalarSpeed D := by
    have hN : (2 : ℝ) ≤ D.N := by exact_mod_cast hTrial.2.1
    have hFactor : (1 / 2 : ℝ) ≤ ((D.N : ℝ) - 1) / D.N :=
      (le_div_iff₀ hSize).mpr (by linarith)
    have hTime : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
    have hIncident := mul_le_mul_of_nonneg_left hFactor (mul_nonneg (sq_nonneg D.β) hTime)
    have hIncident' : D.β ^ 2 * oldTime D * (1 / 2) ≤ incidentVariance D := by
      simpa only [incidentVariance, mul_div_assoc] using hIncident
    unfold scalarSpeed fieldSpeed oldTime at *
    nlinarith [mul_nonneg (sq_nonneg D.β) D.timeRange.1]
  have hField : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  have hRatio : fieldSpeed D.β D.ρ / scalarSpeed D ≤ 2 * D.ρ := by
    apply (div_le_iff₀ hSpeed).mpr
    calc
      fieldSpeed D.β D.ρ = (2 * D.ρ) * (D.β ^ 2 / 2) := by unfold fieldSpeed; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSpeedLower (by linarith [D.timeRange.1])
  have hPointwise : ∀ᵐ q ∂η, |singleForkFarDisplacement D q| ≤
      Q q + R q + Csite / (D.N : ℝ) + (2 * D.ρ) * E q := by
    filter_upwards [ae_prescribedOriginal_farShell D j m far hI] with q hq
    obtain ⟨site, hSite, hResponse⟩ := hExpansion q hq
    have hTransport := (hSupportClock q hq.2).2.2
    have hSplit : singleForkFarDisplacement D q =
        fieldSpeed D.β D.ρ / scalarSpeed D * (expectedSelfOverlap D q - (q : ℝ)) -
          quadraticCorner D .oneOriginal q q - signedHigherRemainder D .oneOriginal q q - site := by
      unfold singleForkFarDisplacement scalarDisplacement
      have hRatioSum : fieldSpeed D.β D.ρ / scalarSpeed D + incidentVariance D / scalarSpeed D = 1 := by
        rw [← add_div]
        exact div_self hSpeed.ne'
      have hMul := congrArg (fun t : ℝ => t * (expectedSelfOverlap D q - (q : ℝ))) hRatioSum
      simp only [add_mul, one_mul] at hMul
      linarith
    rw [hSplit]
    have hMain : |fieldSpeed D.β D.ρ / scalarSpeed D * (expectedSelfOverlap D q - (q : ℝ))| ≤
        2 * D.ρ * E q := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hField hSpeed.le)]
      exact mul_le_mul_of_nonneg_right hRatio (abs_nonneg _)
    have h₁ := abs_sub (fieldSpeed D.β D.ρ / scalarSpeed D *
      (expectedSelfOverlap D q - (q : ℝ))) (quadraticCorner D .oneOriginal q q)
    have h₂ := abs_sub (fieldSpeed D.β D.ρ / scalarSpeed D *
      (expectedSelfOverlap D q - (q : ℝ)) - quadraticCorner D .oneOriginal q q)
      (signedHigherRemainder D .oneOriginal q q)
    have h₃ := abs_sub (fieldSpeed D.β D.ρ / scalarSpeed D *
      (expectedSelfOverlap D q - (q : ℝ)) - quadraticCorner D .oneOriginal q q -
      signedHigherRemainder D .oneOriginal q q) site
    dsimp [Q, R] at *
    linarith
  have hV : η.real univ ≤ 1 := by
    have hMass : (freeMeasure D) univ = ENNReal.ofReal (1 - D.s) :=
      QuantitativeFollowup.parisiFreeMeasure_univ _ _
    have hη : η univ ≤ 1 := calc
      η univ ≤ (freeMeasure D) univ := Measure.restrict_le_self univ
      _ ≤ 1 := hMass ▸ (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [D.floorRange.1]))
    simpa only [measureReal_def, ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) hη
  have hQuad : Integrable (fun q => quadraticCorner D .oneOriginal q q) η := by
    apply (hRemaining.add hBothFresh).congr
    exact Filter.Eventually.of_forall fun q => sub_add_cancel _ _
  have hQ : Integrable Q η := hQuad.abs
  have hR : Integrable R η := hRemainder.abs
  have hSiteInt : Integrable S η := integrable_const _
  have hMismatch : Integrable W η := hE.const_mul (2 * D.ρ)
  have hDisplacement := (integrable_farDisplacement D hSpeed hClock I).abs
  have hBound := integral_mono_ae hDisplacement (((hQ.add hR).add hSiteInt).add hMismatch) hPointwise
  change (∫ q, |singleForkFarDisplacement D q| ∂η) ≤
    ∫ q, (Q + R + S + W) q ∂η at hBound
  rw [integral_add' ((hQ.add hR).add hSiteInt) hMismatch,
    integral_add' (hQ.add hR) hSiteInt, integral_add' hQ hR] at hBound
  dsimp only [S, W] at hBound
  rw [integral_const, smul_eq_mul, integral_const_mul] at hBound
  have hQuadraticBound : (∫ q, Q q ∂η) ≤
      (∫ q, |quadraticCorner D .oneOriginal q q - oneOriginalBothFreshQuadratic D q| ∂η) +
      (∫ q, |oneOriginalBothFreshQuadratic D q| ∂η) := by
    rw [← integral_add hRemaining.abs hBothFresh.abs]
    apply integral_mono_ae hQ (hRemaining.abs.add hBothFresh.abs)
    filter_upwards with q
    simp only [Q, Pi.add_apply]
    simpa only [sub_add_cancel] using
      abs_add_le (quadraticCorner D .oneOriginal q q - oneOriginalBothFreshQuadratic D q)
        (oneOriginalBothFreshQuadratic D q)
  exact hBound.trans (by
    dsimp [I, η, Q, R, E] at *
    linarith [mul_le_of_le_one_left (div_nonneg hCsite hSize.le) hV])

private theorem farShell_mass_le (D : Trial) (j m : ℕ) (far : ℝ)
    (hI : MeasurableSet (farShell D j m far)) :
    ((freeMeasure D).restrict (farShell D j m far)).real univ ≤ 2 * bandValue D.s j := by
  let I := farShell D j m far
  let v := bandValue D.s j
  have hv : 0 < v := mul_pos (pow_pos (by norm_num) _) D.floorRange.1
  let Q := QuantitativeFollowup.parisiOverlapQuantile D.profile.val
  have hQ : Measurable Q := QuantitativeFollowup.parisiOverlapQuantile_measurable _
  have hMeasure : (freeMeasure D) I ≤ ENNReal.ofReal (2 * v) := by
    change ((volume.restrict (Ioc D.s 1)).map Q) I ≤ _
    rw [Measure.map_apply hQ hI, Measure.restrict_apply (hQ hI)]
    calc
      volume (Q ⁻¹' I ∩ Ioc D.s 1) ≤ volume (Icc 0 (2 * v)) := by
        apply measure_mono
        rintro u ⟨hQu, hu⟩
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨(D.floorRange.1.trans hu.1).le, hu.2⟩
        have hCDF : u ≤ cdf D (Q u) := QuantitativeFollowup.le_parisiCDF_quantile _ hu'
        have hBand := (farShell_subset_bandInterior D j m far hQu).1
        rcases hBand.2.2 with h | ⟨h, _⟩
        · exact ⟨hu'.1, hCDF.trans h.le⟩
        · exact ⟨hu'.1, hu'.2.trans h.le⟩
      _ = ENNReal.ofReal (2 * v) := by rw [Real.volume_Icc, sub_zero]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMeasure
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * v)] at h
  simpa only [measureReal_def, Measure.restrict_apply_univ] using h

private theorem bothFreshQuadratic_on_farShell (primitive : SingleForkStationaritySingleSourcePrimitiveStatement)
    (transport : VarianceMapTransportStatement) (β : ℝ) (hβ : 1 < β) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
        β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
        ∀ (j m : ℕ) (far : ℝ),
          let I := farShell D j m far
          MeasurableSet I →
          Integrable (oneOriginalBothFreshQuadratic D) ((freeMeasure D).restrict I) ∧
          (∫ q in I, |oneOriginalBothFreshQuadratic D q| ∂freeMeasure D) ≤
            C * logSize D.N ^ k * (bandValue D.s j * paddedDefect D) := by
  obtain ⟨C, k, hC, hk, N₀, hPrimitive⟩ := primitive β hβ
  refine ⟨2 * C, k, by positivity, hk, N₀, ?_⟩
  intro D K tag hBeta hN hTag hTrial j m far I hI
  obtain ⟨hMeas, hEq, _, _, hBound⟩ := hPrimitive D K tag hBeta hN hTag hTrial
  obtain ⟨clock, _⟩ := nonordinary_clock transport D K tag hTag hTrial
  obtain ⟨e, he⟩ := clock.2.2.2.1
  have hClock : Continuous (varianceMap D) := (funext he : (e : Level → Level) = varianceMap D) ▸ e.continuous
  have : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  let η := (freeMeasure D).restrict I
  let B := C * logSize D.N ^ k * paddedDefect D
  have hDefect : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg
    D.positiveSize D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hLog : 0 < logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N] : (1 : ℝ) ≤ 2 + D.N)]
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hLog.le _))
    (add_nonneg hDefect (sq_nonneg _))
  have hSup (w : Level) : |scalarPrimitive D w| ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB).mp ((le_self_add).trans (hBound w))
  have hComp : Integrable (fun q => scalarPrimitive D (varianceMap D q)) η := by
    refine (integrable_const B).mono' (hMeas.comp hClock.measurable).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, abs_of_nonneg hB] using Filter.Eventually.of_forall (fun q => hSup (varianceMap D q))
  have hInt : Integrable (oneOriginalBothFreshQuadratic D) η := by
    apply hComp.neg.congr
    filter_upwards [ae_restrict_mem hI] with q hq
    change -(scalarPrimitive D (varianceMap D q)) = oneOriginalBothFreshQuadratic D q
    rw [hEq q (farShell_subset_bandInterior D j m far hq).2, neg_neg]
  refine ⟨hInt, ?_⟩
  calc
    (∫ q, |oneOriginalBothFreshQuadratic D q| ∂η) ≤ ∫ _q, B ∂η := by
      apply integral_mono_ae hInt.abs (integrable_const B)
      filter_upwards [ae_restrict_mem hI] with q hq
      have h := hSup (varianceMap D q)
      rwa [hEq q (farShell_subset_bandInterior D j m far hq).2, abs_neg] at h
    _ = η.real univ * B := by rw [integral_const, smul_eq_mul]
    _ ≤ 2 * bandValue D.s j * B := mul_le_mul_of_nonneg_right (farShell_mass_le D j m far hI) hB
    _ = (2 * C) * logSize D.N ^ k * (bandValue D.s j * paddedDefect D) := by unfold B; ring

private theorem singleForkPrefixVariance_nonneg (D : Trial) (q : Level) :
    0 ≤ singleForkPrefixVariance D q := integral_nonneg fun z => sq_nonneg (centeredSelf D q z)

private theorem singleForkCenteredSelf_jointMeasurable (D : Trial) :
    Measurable (fun z : Level × Sample D => centeredSelf D z.1 z.2) := by
  have hj := QuantitativeFollowup.measurable_uncurry_vectorCenteredSelfOverlap
    (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hmean : Measurable (expectedSelfOverlap D) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap _ _ _ _ _).measurable
  have hEq : (fun z : Level × Sample D => centeredSelf D z.1 z.2) =
      fun z => Function.uncurry (QuantitativeFollowup.vectorCenteredSelfOverlap
        (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)) z +
        ((z.1 : ℝ) - expectedSelfOverlap D z.1) := by
    funext z
    change selfOverlap D z.1 z.2 - expectedSelfOverlap D z.1 =
      selfOverlap D z.1 z.2 - (z.1 : ℝ) + ((z.1 : ℝ) - expectedSelfOverlap D z.1)
    ring
  rw [hEq]
  exact hj.add ((measurable_subtype_coe.comp measurable_fst).sub (hmean.comp measurable_fst))

private theorem singleForkCenteredSelf_square_le_one (D : Trial) (q : Level) (z : Sample D) :
    centeredSelf D q z ^ 2 ≤ 1 := by
  have hs := QuantitativeFollowup.vectorSelfOverlap_bounds D.positiveSize
    D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have hm := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one
    (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  change 0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1 at hs
  change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at hm
  have h : |centeredSelf D q z| ≤ 1 := by
    rw [centeredSelf, abs_le]
    exact ⟨by linarith only [hs.1, hm.2], by linarith only [hs.2, hm.1]⟩
  simpa only [sq_abs, one_pow] using (pow_le_pow_left₀ (abs_nonneg _) h 2)

private theorem singleForkPrefixVariance_le_one (D : Trial) (q : Level) :
    singleForkPrefixVariance D q ≤ 1 := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let f : Sample D → ℝ := fun z => centeredSelf D q z ^ 2
  have hMeas : Measurable (centeredSelf D q) :=
    (QuantitativeFollowup.measurable_vectorSelfOverlap
      D.profile.val D.β (oldTime D) (oldTimeBound D) q).sub measurable_const
  have hInt : Integrable f (physicalLaw D) := by
    refine (integrable_const (1 : ℝ)).mono' (hMeas.pow_const 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z =>
      (Real.norm_of_nonneg (sq_nonneg (centeredSelf D q z))).trans_le
        (singleForkCenteredSelf_square_le_one D q z)
  have hIntegral := integral_mono hInt (integrable_const (1 : ℝ)) (singleForkCenteredSelf_square_le_one D q)
  rwa [integral_const, smul_eq_mul, probReal_univ, one_mul] at hIntegral

private theorem singleForkPrefixVariance_integrable (D : Trial) (J : Set Level) :
    Integrable (singleForkPrefixVariance D) ((freeMeasure D).restrict J) := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hvarMeas : Measurable (singleForkPrefixVariance D) :=
    (((singleForkCenteredSelf_jointMeasurable D).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := physicalLaw D)).measurable
  refine (integrable_const (1 : ℝ)).mono' hvarMeas.aestronglyMeasurable ?_
  exact Eventually.of_forall fun q =>
    (Real.norm_of_nonneg (singleForkPrefixVariance_nonneg D q)).trans_le (singleForkPrefixVariance_le_one D q)

private theorem farShell_radius_le (D : Trial) (j m : ℕ) (far Δ C : ℝ)
    (hMass : VarianceClockMassTransport D) (hRoot : RootWidthComparison D Δ C) (hC : 0 ≤ C)
    {q : Level} (hq : q ∈ farShell D j m far) :
    ((2 : ℝ) ^ m)⁻¹ ≤ C * (2 * bandValue D.s j + Δ) := by
  obtain ⟨hBand, _, _, _, _, hLower, _⟩ := hq
  have hUpper : cdf D q ≤ 2 * bandValue D.s j := by
    rcases hBand.2.2 with h | ⟨h, hOne⟩
    · exact h.le
    · exact hOne.le.trans h.le
  have hCompare := (hRoot.2.1 _ (varianceMap D q).property).2
  rw [(hMass.1 q).1] at hCompare
  have hSum : cdf D q + Δ ≤ 2 * bandValue D.s j + Δ := by linarith only [hUpper]
  exact hLower.trans (hCompare.trans (mul_le_mul_of_nonneg_left hSum hC))

private theorem farShell_logSize_ge_one (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1 : ℝ) ≤ 2 + N)]

private theorem farShell_comparisonWidth_nonneg (D : Trial) (tag : TrialClass) {CΔ : ℝ}
    (hCΔ : 1 ≤ CΔ) : 0 ≤ comparisonWidth D tag CΔ CΔ := by
  have hfloor := D.floorRange.1.le
  have hexcess : 0 ≤ scalarExcess D.β D.profile.val := by
    unfold scalarExcess
    rw [Paper.parisiPDEValue_eq_finiteStep D.β D.positiveBeta.ne' 0]
    exact sub_nonneg.mpr (Paper.parisiValue_le_parisiPDEFunctional D.β D.positiveBeta.ne' 0 D.profile.val)
  have hroot : 0 ≤ rootWidthTerm D.β D.profile.val :=
    le_min zero_le_one (Real.rpow_nonneg hexcess _)
  have hCΔ₀ := zero_le_one.trans hCΔ
  have hβ := D.positiveBeta.le
  have hρ := D.timeRange.1
  have hN := Nat.cast_nonneg (α := ℝ) D.N
  have hlog := zero_le_one.trans (farShell_logSize_ge_one D.N)
  cases tag <;> unfold comparisonWidth uninflatedWidth baseDefect clockMass fieldSpeed <;> dsimp only <;> positivity

private theorem farShell_comparisonWidth_le (D : Trial) (tag : TrialClass)
    {W A : ℝ} (hW : 1 ≤ W) (hA : 1 ≤ A) :
    comparisonWidth D tag W W ≤ W * logSize D.N ^ W * comparisonWidth D tag A A := by
  have hlog := farShell_logSize_ge_one D.N
  have hnonneg : 0 ≤ comparisonWidth D tag 1 1 := farShell_comparisonWidth_nonneg D tag le_rfl
  let B := match tag with
    | .hard => D.s + baseDefect D.N D.β D.ρ ^ (1 / 5 : ℝ) + (D.N : ℝ)⁻¹
    | _ => uninflatedWidth D
  have hB : 0 ≤ B := by
    change 0 ≤ 1 * logSize D.N ^ (1 : ℝ) * B at hnonneg
    rw [one_mul, Real.rpow_one] at hnonneg
    exact nonneg_of_mul_nonneg_right hnonneg (zero_lt_one.trans_le hlog)
  have hpow : 1 ≤ logSize D.N ^ A := Real.one_le_rpow hlog (zero_le_one.trans hA)
  have hArg : 1 ≤ A * logSize D.N ^ A := hA.trans (le_mul_of_one_le_right (zero_le_one.trans hA) hpow)
  change W * logSize D.N ^ W * B ≤ W * logSize D.N ^ W * (A * logSize D.N ^ A * B)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB hArg)
    (mul_nonneg (zero_le_one.trans hW) (Real.rpow_nonneg (zero_le_one.trans hlog) _))

private theorem farShell_rawQuadratic_le
    {D : Trial} {j m : ℕ} {far Ca H : ℝ} (hCa : 0 ≤ Ca) (hH : 0 ≤ H)
    (hI : MeasurableSet (farShell D j m far))
    (hM : 0 < clockMass D.N D.β D.ρ)
    (hThermal : ∀ q ∈ freeSupport D, longitudinal D q + physicalThermalSquare D q ≤
      H / (clockMass D.N D.β D.ρ * cdf D q ^ 2))
    (hMeas : AEStronglyMeasurable (singleForkFarBothOriginalQuadratic D)
      ((freeMeasure D).restrict (farShell D j m far)))
    (hRaw : ∀ᵐ q ∂(freeMeasure D).restrict (farShell D j m far),
      |singleForkFarBothOriginalQuadratic D q| ≤
        Ca * ((2 : ℝ) ^ m)⁻¹ * (singleForkPrefixVariance D q + physicalThermalSquare D q)) :
    let I := farShell D j m far
    let η := (freeMeasure D).restrict I
    let b := ((2 : ℝ) ^ m)⁻¹
    let v := bandValue D.s j
    let M := clockMass D.N D.β D.ρ
    Integrable (singleForkFarBothOriginalQuadratic D) η ∧
    (∫ q, |singleForkFarBothOriginalQuadratic D q| ∂η) ≤
      Ca * (b * integratedVariance D η) + 2 * Ca * H * (b / (M * v)) := by
  dsimp only
  let I := farShell D j m far
  let η := (freeMeasure D).restrict I
  let b := ((2 : ℝ) ^ m)⁻¹
  let v := bandValue D.s j
  let M := clockMass D.N D.β D.ρ
  let S := H / (M * v ^ 2)
  have hv : 0 < v := by unfold v bandValue; exact mul_pos (by positivity) D.floorRange.1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hcb : 0 ≤ Ca * b := mul_nonneg hCa hb
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hDom : ∀ᵐ q ∂η, |singleForkFarBothOriginalQuadratic D q| ≤
      Ca * b * (singleForkPrefixVariance D q + S) := by
    filter_upwards [hRaw, ae_prescribedOriginal_farShell D j m far hI, ae_restrict_mem hI] with q hq hs hi
    have hvcdf : v ≤ cdf D q := hi.1.2.1
    have hdenom : M * v ^ 2 ≤ M * cdf D q ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvcdf 2) hM.le
    have ht : physicalThermalSquare D q ≤ S := calc
      _ ≤ longitudinal D q + physicalThermalSquare D q :=
        le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
      _ ≤ _ := (hThermal q hs.2).trans (div_le_div_of_nonneg_left hH (mul_pos hM (sq_pos_of_pos hv)) hdenom)
    exact hq.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) hcb)
  have hInt : Integrable (fun q => Ca * b * (singleForkPrefixVariance D q + S)) η :=
    ((singleForkPrefixVariance_integrable D I).add (integrable_const S)).const_mul _
  have hRawInt := hInt.mono' hMeas (hDom.mono fun _ hq => by simpa only [Real.norm_eq_abs] using hq)
  refine ⟨hRawInt, ?_⟩
  calc
    _ ≤ ∫ q, Ca * b * (singleForkPrefixVariance D q + S) ∂η :=
      integral_mono_ae hRawInt.abs hInt hDom
    _ = Ca * b * (integratedVariance D η + η.real univ * S) := by
      rw [integral_const_mul, integral_add (singleForkPrefixVariance_integrable D I)
        (integrable_const S), integral_const, smul_eq_mul]
      rfl
    _ ≤ Ca * b * (integratedVariance D η + 2 * v * S) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (farShell_mass_le D j m far hI) hS)) hcb
    _ = _ := by
      change Ca * b * (integratedVariance D η + 2 * v * S) =
        Ca * (b * integratedVariance D η) + 2 * Ca * H * (b / (M * v))
      have hSimp : 2 * v * S = 2 * H / (M * v) := by
        dsimp only [S]
        have hM' : M ≠ 0 := ne_of_gt hM
        field_simp [hM', ne_of_gt hv]
      rw [hSimp]
      ring

private theorem farShell_site_le (D : Trial) {Cs v Δ : ℝ} (hCs : 0 ≤ Cs)
    (hv : 0 ≤ v) (hΔ : 0 ≤ Δ) (hM : 0 < clockMass D.N D.β D.ρ) :
    Cs / (D.N : ℝ) ≤ Cs * D.β ^ 2 * ((1 + Δ / v) / clockMass D.N D.β D.ρ) := by
  have hN : (0 : ℝ) < D.N := Nat.cast_pos.mpr D.positiveSize
  have hMass : clockMass D.N D.β D.ρ ≤ D.N * D.β ^ 2 := by
    dsimp only [clockMass, fieldSpeed]
    calc
      _ ≤ (D.N : ℝ) * (D.β ^ 2 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left D.timeRange.2 (sq_nonneg _)) hN.le
      _ = _ := by rw [mul_one]
  have hBase : Cs / (D.N : ℝ) ≤ Cs * D.β ^ 2 / clockMass D.N D.β D.ρ := by
    apply (div_le_div_iff₀ hN hM).2
    calc
      Cs * clockMass D.N D.β D.ρ ≤ Cs * ((D.N : ℝ) * D.β ^ 2) :=
        mul_le_mul_of_nonneg_left hMass hCs
      _ = _ := by ring
  refine hBase.trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg hCs (sq_nonneg _))
    (le_add_of_nonneg_right (div_nonneg hΔ hv))) hM.le

theorem singleForkStationarityFarShellParityV2_of_deps
    (primitive : SingleForkStationaritySingleSourcePrimitiveStatement)
    (response : SingleForkResponseStatement) (remainder : SingleForkRemainderStatement)
    (transport : VarianceMapTransportStatement) (width : CommonRootWidthStatement)
    (slope : PenalizedSlopeSupportSlopeStatement) (thermal : BandThermalTraceStatement)
    (raw : SingleForkFarShellRawParityStatement) (mixed : SingleForkFarShellMixedPriceStatement) :
    SingleForkStationarityFarShellParityStatement := by
  intro β hβ
  obtain ⟨fa, Ca, hfa, hCa, Na, hRaw⟩ := raw β hβ
  obtain ⟨fq, Cq, kq, hfq, hCq, hkq, Nq, hMix⟩ := mixed β hβ
  obtain ⟨W, Ccmp, _, _, _, hW, hCcmp, _, _, _, _, widthOn⟩ := width β hβ
  obtain ⟨Ch, hCh, hThermal⟩ := thermal.2 β (zero_lt_one.trans hβ)
  obtain ⟨Cs, hCs, hResponse⟩ := response β hβ
  refine ⟨max fa fq, zero_lt_one.trans_le (hfa.trans (le_max_left _ _)), ?_⟩
  intro CΔ hCΔ
  obtain ⟨Cp, kp, hCp, _, Np, hPrimitive⟩ := bothFreshQuadratic_on_farShell primitive transport β hβ
  obtain ⟨Cr, hCr, Nr, hRem⟩ := remainder_on_farShell remainder β CΔ hβ hCΔ
  let Ct := 4 * Ca * Ch * Ccmp * W
  let C := Cq + Ca + Ct + Cp + Cr + Cs * β ^ 2 + 2
  let k := max kq (max kp (max Cr (Ch + W)))
  refine ⟨C, k, by dsimp [C, Ct]; positivity, hkq.trans (le_max_left _ _),
    max Na (max Nq (max Np Nr)), ?_⟩
  intro D K tag hβD hN hFar htag hD j m hm
  dsimp only
  let I := farShell D j m K.far
  let η := (freeMeasure D).restrict I
  let v := bandValue D.s j
  let b := ((2 : ℝ) ^ m)⁻¹
  let M := clockMass D.N D.β D.ρ
  let Δ := comparisonWidth D tag CΔ CΔ
  let T := (1 + Δ / v) / M
  let P := v * paddedDefect D
  let V := b * integratedVariance D η
  let E := D.ρ * (∫ q, |expectedSelfOverlap D q - (q : ℝ)| ∂η)
  let L := logSize D.N ^ k
  obtain ⟨clock, mass⟩ := nonordinary_clock transport D K tag htag hD
  obtain ⟨e, he⟩ := clock.2.2.2.1
  have hClock : Continuous (varianceMap D) := (funext he : (e : Level → Level) = varianceMap D) ▸ e.continuous
  have hI : MeasurableSet I := measurableSet_farShell D j m K.far mass.2.2.2.1.measurable hClock.measurable
  refine ⟨hI, integrable_farDisplacement D clock.2.2.1 hClock I, ?_⟩
  change (∫ q, |singleForkFarDisplacement D q| ∂η) ≤ C * L * (P + T + V + E)
  have hTa : TaylorScalePrice D tag .oneOriginal j CΔ = T := by
    simp [TaylorScalePrice, T, Δ, M, v]
  have hβ0 := D.positiveBeta
  have hρ := clock.1.1
  have hv : 0 < v := by
    unfold v bandValue
    exact mul_pos (by positivity) D.floorRange.1
  have hM : 0 < M := by
    have hN0 : (0 : ℝ) < D.N := Nat.cast_pos.mpr D.positiveSize
    dsimp [M, clockMass, fieldSpeed]
    positivity
  have hΔ : 0 ≤ Δ := farShell_comparisonWidth_nonneg D tag hCΔ
  have hT : 0 ≤ T := div_nonneg (add_nonneg zero_le_one (div_nonneg hΔ hv.le)) hM.le
  have hP : 0 ≤ P := mul_nonneg hv.le (add_nonneg
    (QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s
      D.β (oldTime D) (oldTimeBound D)) (sq_nonneg _))
  have hV : 0 ≤ V := mul_nonneg (by dsimp [b]; positivity)
    (integral_nonneg (singleForkPrefixVariance_nonneg D))
  have hE : 0 ≤ E := mul_nonneg hρ.le (integral_nonneg fun _ => abs_nonneg _)
  have hlog := farShell_logSize_ge_one D.N
  have hL : 1 ≤ L := Real.one_le_rpow hlog (hkq.trans (le_max_left _ _))
  have hA : 0 ≤ P + T + V + E := by positivity
  by_cases hOcc : I.Nonempty
  · obtain ⟨q, hq⟩ := hOcc
    have hRadius := farShell_radius_le D j m K.far (comparisonWidth D tag W W) Ccmp
      mass (widthOn D K hβD.symm tag hD).2.1 (zero_le_one.trans hCcmp) hq
    have hWScale : 1 ≤ W * logSize D.N ^ W :=
      hW.trans (le_mul_of_one_le_right (zero_le_one.trans hW)
        (Real.one_le_rpow hlog (zero_le_one.trans hW)))
    have hBT : b / (M * v) ≤ 2 * Ccmp * (W * logSize D.N ^ W) * T := by
      have hUpper : b ≤ 2 * Ccmp * (W * logSize D.N ^ W) * (v + Δ) := calc
        _ ≤ Ccmp * (2 * v + comparisonWidth D tag W W) := hRadius
        _ ≤ Ccmp * (2 * v + (W * logSize D.N ^ W) * Δ) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (farShell_comparisonWidth_le D tag hW hCΔ))
            (zero_le_one.trans hCcmp)
        _ ≤ Ccmp * (2 * (W * logSize D.N ^ W) * (v + Δ)) := by
          apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hCcmp)
          nlinarith [mul_le_mul_of_nonneg_right hWScale hv.le,
            mul_nonneg (zero_le_one.trans hWScale) hΔ]
        _ = _ := by ring
      calc
        _ ≤ (2 * Ccmp * (W * logSize D.N ^ W) * (v + Δ)) / (M * v) :=
          div_le_div_of_nonneg_right hUpper (mul_pos hM hv).le
        _ = _ := by dsimp only [T]; field_simp [ne_of_gt hM, ne_of_gt hv]
    have hNa := (le_max_left Na _).trans hN
    have hN' := (le_max_right Na _).trans hN
    have hNq := (le_max_left Nq _).trans hN'
    have hN'' := (le_max_right Nq _).trans hN'
    have hNp := (le_max_left Np Nr).trans hN''
    have hNr := (le_max_right Np Nr).trans hN''
    obtain ⟨hRawMeas, hRawPoint⟩ := hRaw D K tag hβD hNa ((le_max_left _ _).trans hFar) htag hD j m hm
    obtain ⟨hMixInt, hMixPrice⟩ := hMix D K tag hβD hNq ((le_max_right _ _).trans hFar) htag hD j m hm
    obtain ⟨hBoth, hBothPrice⟩ := hPrimitive D K tag hβD hNp htag hD j m K.far hI
    obtain ⟨hHigher, hHigherPrice⟩ := hRem D K tag hβD.symm hNr htag hD j m K.far hI
    have hH : 0 ≤ Ch * logSize D.N ^ Ch := by positivity
    obtain ⟨hRawInt, hRawPrice⟩ := farShell_rawQuadratic_le hCa.le hH hI hM
      (hThermal D hβD.symm (singleForkMomentTrial_of_penalizedSlope slope D K tag htag hD)).1
      hRawMeas hRawPoint
    have hQeq : singleForkNearQuadratic D = fun t =>
        singleForkFarMixedQuadratic D t + singleForkFarBothOriginalQuadratic D t := by
      funext t
      exact (sub_add_cancel _ _).symm
    have hQuad : Integrable (singleForkNearQuadratic D) η := by
      rw [hQeq]
      exact hMixInt.add hRawInt
    have hQsplit : (∫ t, |singleForkNearQuadratic D t| ∂η) ≤
        (∫ t, |singleForkFarMixedQuadratic D t| ∂η) +
          (∫ t, |singleForkFarBothOriginalQuadratic D t| ∂η) := by
      rw [← integral_add hMixInt.abs hRawInt.abs]
      apply integral_mono_ae hQuad.abs (hMixInt.abs.add hRawInt.abs)
      exact .of_forall fun t => by rw [hQeq]; exact abs_add_le _ _
    have hExpansion (p : Level) (hp : prescribedOriginal D p) :=
      (hResponse D K tag hβD.symm ⟨hD.1, hD.2.1, hD⟩ p hp).2
    have hDispPrice := farShell_displacement_le D K tag hD clock j m K.far Cs hCs.le
      hExpansion hI hQuad hBoth hHigher
    have hLq : logSize D.N ^ kq ≤ L := Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
    have hLp : logSize D.N ^ kp ≤ L := Real.rpow_le_rpow_of_exponent_le hlog
      ((le_max_left _ _).trans (le_max_right _ _))
    have hLr : logSize D.N ^ Cr ≤ L := Real.rpow_le_rpow_of_exponent_le hlog
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hLt : logSize D.N ^ (Ch + W) ≤ L := Real.rpow_le_rpow_of_exponent_le hlog
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hInv : M⁻¹ ≤ T := by
      unfold T
      rw [← one_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hΔ hv.le)) hM.le
    have hMixB : (∫ t, |singleForkFarMixedQuadratic D t| ∂η) ≤ Cq * L * T := calc
      _ ≤ Cq * logSize D.N ^ kq / M := hMixPrice
      _ ≤ Cq * logSize D.N ^ kq * T := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hInv (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLq hCq.le) hT
    have hCt : 0 ≤ Ct := by dsimp [Ct]; positivity
    have hRawB : (∫ t, |singleForkFarBothOriginalQuadratic D t| ∂η) ≤ Ca * V + Ct * L * T := calc
      _ ≤ Ca * V + 2 * Ca * (Ch * logSize D.N ^ Ch) * (b / (M * v)) := hRawPrice
      _ ≤ Ca * V + 2 * Ca * (Ch * logSize D.N ^ Ch) *
          (2 * Ccmp * (W * logSize D.N ^ W) * T) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hBT (by positivity))
      _ = Ca * V + Ct * logSize D.N ^ (Ch + W) * T := by
        rw [Real.rpow_add (zero_lt_one.trans_le hlog)]
        dsimp only [Ct]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLt hCt) hT)
    have hBothB : (∫ t, |oneOriginalBothFreshQuadratic D t| ∂η) ≤ Cp * L * P :=
      hBothPrice.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLp hCp.le) hP)
    have hRemB : (∫ t, |signedHigherRemainder D .oneOriginal t t| ∂η) ≤ Cr * L * T := by
      rw [hTa] at hHigherPrice
      exact hHigherPrice.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLr hCr.le) hT)
    have hSite : Cs / (D.N : ℝ) ≤ Cs * β ^ 2 * T := by
      rw [hβD]
      exact farShell_site_le D hCs.le hv.le hΔ hM
    let A := P + T + V + E
    have hPA : P ≤ A := by dsimp [A]; linarith only [hT, hV, hE]
    have hTA : T ≤ A := by dsimp [A]; linarith only [hP, hV, hE]
    have hVA : V ≤ L * A := by
      exact (show V ≤ A from by dsimp [A]; linarith only [hP, hT, hE]).trans (le_mul_of_one_le_left hA hL)
    have hEA : E ≤ L * A := by
      exact (show E ≤ A from by dsimp [A]; linarith only [hP, hT, hV]).trans (le_mul_of_one_le_left hA hL)
    have hSiteA : Cs * β ^ 2 * T ≤ (Cs * β ^ 2) * L * A := by
      rw [mul_assoc (Cs * β ^ 2) L A]
      exact mul_le_mul_of_nonneg_left (hTA.trans (le_mul_of_one_le_left hA hL))
        (mul_nonneg hCs.le (sq_nonneg _))
    calc
      _ ≤ (∫ t, |singleForkNearQuadratic D t| ∂η) +
          (∫ t, |oneOriginalBothFreshQuadratic D t| ∂η) +
          (∫ t, |signedHigherRemainder D .oneOriginal t t| ∂η) + Cs / (D.N : ℝ) + 2 * E := by
        simpa only [E, I, η, singleForkNearQuadratic, mul_assoc] using hDispPrice
      _ ≤ Cq * L * T + (Ca * V + Ct * L * T) + Cp * L * P + Cr * L * T + Cs * β ^ 2 * T + 2 * E :=
        add_le_add (add_le_add (add_le_add (add_le_add
          (hQsplit.trans (add_le_add hMixB hRawB)) hBothB) hRemB) hSite) le_rfl
      _ ≤ Cq * L * A + (Ca * (L * A) + Ct * L * A) + Cp * L * A + Cr * L * A +
          (Cs * β ^ 2) * L * A + 2 * (L * A) := by
        gcongr
      _ = _ := by change _ = C * L * A; dsimp only [C]; ring
  · have hEmpty : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hOcc
    have hZero : (∫ q, |singleForkFarDisplacement D q| ∂η) = 0 := by simp [η, hEmpty]
    rw [hZero]
    exact mul_nonneg (mul_nonneg (by dsimp [C, Ct]; positivity) (zero_le_one.trans hL)) hA

end SKUpper
