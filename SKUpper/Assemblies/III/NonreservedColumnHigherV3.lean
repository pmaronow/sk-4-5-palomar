module
public import SKUpper.Statements.III.RadiusIndependentPriceV2Parts
public import SKUpper.Assemblies.III.ColumnDifference
public import SKUpper.Assemblies.III.NonreservedWidthAdmissionV4
public import SKUpper.Statements.II.VarianceMapTransport

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SKUpper

variable {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ}
  {E : ExtractionInput} {Kext Δ Cw Cg : ℝ}

private theorem nonreserved_logSize_one_le (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + N by
    linarith [Nat.cast_nonneg (α := ℝ) N])]

theorem nonreservedTaylorPriceDomainV3
    (domain : NonreservedPricingDomainV2 D K tag i E Kext Δ Cw Cg) :
    TaylorPriceDomain D .protectedPair i 2 (orderedTest (extractIndexedV2 D E Kext)) := by
  obtain ⟨_, _, _, _, _, _, ⟨sources, physicalOrigin, cdfOrigin, hExtraction⟩,
    _, hEarly, hLate, hPairs, _, _⟩ := domain.1.1
  let π := orderedTest (extractIndexedV2 D E Kext)
  have hMeasure : E.measure ≤ TaylorBandRestriction D i := hExtraction.1
  have hEarly' : π.map Prod.snd ≤ TaylorBandRestriction D i := hEarly.trans hMeasure
  have hFinite : IsFiniteMeasure π := by
    refine ⟨?_⟩
    rw [← show π.map Prod.snd univ = π univ by simp [Measure.map_apply measurable_snd]]
    exact ((Measure.le_iff.mp hEarly') univ MeasurableSet.univ).trans_lt
      ((Measure.restrict_le_self univ).trans_lt (freeMeasure_univ_lt_top D))
  have hTwo : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by norm_num
  refine ⟨hFinite, ?_, ?_, hEarly'.trans ?_⟩
  · filter_upwards [hPairs] with z hz
    exact ⟨⟨hz.1.2, hz.1.1⟩, ⟨hz.2.1.2, hz.2.1.1⟩, hz.2.2.1.le⟩
  · exact hLate.trans (by simpa using smul_le_smul_left (2 : ℝ≥0∞) hMeasure)
  · apply Measure.le_iff.2
    intro s _
    rw [Measure.smul_apply, smul_eq_mul]
    calc
      _ = 1 * TaylorBandRestriction D i s := (one_mul _).symm
      _ ≤ _ := by gcongr

theorem nonreservedResponseWeight_measurableV3 (clock : VarianceMapTransportStatement)
    (domain : NonreservedPricingDomainV2 D K tag i E Kext Δ Cw Cg) :
    Measurable (responseWeight D) := by
  obtain ⟨hSection, htag, _, _⟩ := domain.1.1
  have hClock := clock D K tag hSection
  have hGeometry : VarianceClockGeometry D := by
    cases tag with
    | ordinary => exact htag.elim
    | hard => exact hClock.1
    | middle => exact hClock.1
  have hs := hGeometry.2.2.1
  have hvar := hGeometry.2.2.2.2.1
  have hImage : Continuous (fun q : Level => imageMultiplier D q) :=
    ((FRSB.continuousOn_GammaPrime (Real.sqrt (scalarSpeed D))
      (Real.sqrt_pos.mpr hs).ne' (imageProfile D)).congr (fun q _ =>
        HexagonPaper.scalarVarianceK_eq_GammaPrime (scalarSpeed D) hs (imageProfile D) q)).domRestrict
  have hGap : Measurable (multiplierGap D) :=
    measurable_const.sub (measurable_const.mul (hImage.measurable.comp hvar.monotone.measurable))
  exact measurable_const.div (hGap.comp measurable_snd)

private theorem nonreserved_column_scales
    (hSection : SectionFive D K tag)
    (htag : tag ≠ .ordinary) :
    (D.N : ℝ) ^ (-(1 : ℝ)) ≤ D.s ∧
    (D.N : ℝ) ^ (-(1 : ℝ)) ≤ signedMesh D ∧ signedMesh D ≤ 1 := by
  have hn : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hFloor : (D.N : ℝ)⁻¹ ≤ D.s := by
    obtain ⟨_, _, hTrial⟩ := hSection
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard =>
      obtain ⟨hStanding, _, μ, hμ⟩ := hTrial
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hs⟩ := hStanding
      exact hμ.1 ▸ hs
    | middle =>
      obtain ⟨hStanding, _, hs, _⟩ := hTrial
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hFloor⟩ := hStanding
      exact hs ▸ hFloor
  refine ⟨by simpa [Real.rpow_neg_one] using hFloor, ?_, ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  · exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)

theorem nonreservedColumnDifferenceV3_of_deps
    (column : PhysicalColumnStatement) (clock : VarianceMapTransportStatement) :
    ∀ (β : ℝ) (geometry : Constants β), 1 < β →
    ∃ (N₀ : ℕ) (C k : ℝ), 0 < C ∧ 0 ≤ k ∧
    ∀ (D : Trial) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ Cw Cg : ℝ) (hβD : D.β = β), N₀ ≤ D.N →
      let K : Constants D.β := hβD ▸ geometry
      NonreservedPricingDomainV2 D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexedV2 D E Kext)
      Integrable (fun z => responseWeight D z *
        (columnResponse D z.2 z.2 - columnResponse D z.1 z.2)) π ∧
      |signedColumnDifference D π| ≤
        C * logSize D.N ^ k * (signedMesh D / (signedMass D * signedBand D i)) := by
  intro β geometry hβ
  obtain ⟨C, k, hC, hk, N₀, hColumn⟩ :=
    columnDifference_of_deps column β 1 4 hβ (by norm_num) (by norm_num)
  refine ⟨N₀, C, k, hC, hk, ?_⟩
  intro D tag i E Kext Δ Cw Cg hβD hN
  dsimp only
  intro domain
  let π := orderedTest (extractIndexedV2 D E Kext)
  let w := responseWeight D
  let f := columnDifferenceIntegrand (columnResponse D)
  let density := fun z => ENNReal.ofReal (w z)
  let ν := π.withDensity density
  obtain ⟨hSection, htag, hρ, _, _, _, _, _, _, _, hPairs, _, _⟩ := domain.1.1
  obtain ⟨hFinite, _, hLate, hEarly⟩ := nonreservedTaylorPriceDomainV3 domain
  let : IsFiniteMeasure π := hFinite
  have hw : Measurable w := nonreservedResponseWeight_measurableV3 clock domain
  have hDensity : Measurable density := hw.ennreal_ofReal
  have hTop : ∀ᵐ z ∂π, density z < ⊤ := Filter.Eventually.of_forall fun _ =>
    ENNReal.ofReal_lt_top
  have hNonneg : ∀ᵐ z ∂π, 0 ≤ w z := by
    filter_upwards [hPairs] with z hz
    obtain ⟨_, _, _, _, _, hGap, _, _⟩ := hz
    exact div_nonneg hρ.le hGap.le
  have hDom : ν ≤ (2 : ℝ≥0∞) • π := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [hPairs] with z hz
    obtain ⟨_, _, _, _, _, _, hBound, _⟩ := hz
    have hz' := (le_abs_self (w z)).trans hBound
    simpa [density] using ENNReal.ofReal_le_ofReal hz'
  let : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have hs := hDom univ
    rw [Measure.smul_apply, smul_eq_mul] at hs
    exact hs.trans_lt (ENNReal.mul_lt_top (by norm_num) (measure_lt_top π univ))
  let Λ := ν.toSignedMeasure
  have hVariation : Λ.totalVariation = ν := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
  have hNotOrdinary : tag ≠ .ordinary := by rintro rfl; exact htag
  obtain ⟨hFloor, hMeshLower, hMeshUpper⟩ :=
    nonreserved_column_scales hSection hNotOrdinary
  have hPairs' : ∀ᵐ z ∂ν,
      z.1 ∈ freeSupport D ∩ physicalInterior ∧ z.2 ∈ freeSupport D ∩ physicalInterior ∧
      z.2 ≤ z.1 ∧ (z.1 : ℝ) - (z.2 : ℝ) ≤ signedMesh D := by
    filter_upwards [(withDensity_absolutelyContinuous π density).ae_le hPairs] with z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.1.le, hz.2.2.2.1⟩
  have hMargin (proj : Level × Level → Level) (hp : Measurable proj)
      (hπ : π.map proj ≤ ENNReal.ofReal 2 • TaylorBandRestriction D i) :
      ν.map proj ≤ ENNReal.ofReal 4 • (freeMeasure D).restrict (cdfBand D i) := by
    calc
      ν.map proj ≤ ((2 : ℝ≥0∞) • π).map proj := Measure.map_mono hDom hp
      _ ≤ (2 : ℝ≥0∞) • (ENNReal.ofReal 2 • TaylorBandRestriction D i) := by
        rw [Measure.map_smul _ hp.aemeasurable]
        exact smul_le_smul_left _ hπ
      _ ≤ ENNReal.ofReal 4 • (freeMeasure D).restrict (cdfBand D i) := by
        have hsub : TaylorBandRestriction D i ≤ (freeMeasure D).restrict (cdfBand D i) :=
          Measure.restrict_mono inter_subset_left le_rfl
        have hFour : (2 : ℝ≥0∞) * ENNReal.ofReal 2 = ENNReal.ofReal 4 := by norm_num
        rw [← smul_assoc, smul_eq_mul, hFour]
        exact smul_le_smul_left _ hsub
  have hTest : ColumnTestDomain D tag i 1 4 (signedMesh D) Λ := by
    rw [ColumnTestDomain.eq_def, hVariation]
    refine ⟨hFloor, hMeshLower, hMeshUpper, ?_, hPairs',
      hMargin Prod.fst measurable_fst hLate, hMargin Prod.snd measurable_snd hEarly⟩
    cases tag <;> trivial
  obtain ⟨hf, hPrice⟩ :=
    hColumn D _ tag hβD.symm hN hSection i (signedMesh D) Λ hTest
  change Integrable f Λ.totalVariation at hf
  rw [hVariation] at hf
  have hWeightedEq : (fun z => (density z).toReal • f z) =ᵐ[π] fun z => w z * f z := by
    filter_upwards [hNonneg] with z hz
    exact congrArg (fun a : ℝ => a * f z) (ENNReal.toReal_ofReal hz)
  have hInt : Integrable (fun z => w z * f z) π :=
    ((integrable_withDensity_iff_integrable_smul' hDensity hTop).mp hf).congr hWeightedEq
  have hSigned : signedIntegral Λ f = signedColumnDifference D π := by
    have hJordan : Λ.toJordanDecomposition =
        (⟨ν, 0, Measure.MutuallySingular.zero_right⟩ : JordanDecomposition (Level × Level)) := by
      apply SignedMeasure.toJordanDecomposition_eq
      simp [Λ, JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_zero]
    unfold signedIntegral
    rw [hJordan]
    change (∫ z, f z ∂ν) - (∫ z, f z ∂(0 : Measure (Level × Level))) = _
    rw [integral_zero_measure, sub_zero, integral_withDensity_eq_integral_toReal_smul hDensity hTop,
      integral_congr_ae hWeightedEq]
    rfl
  rw [← hSigned]
  exact ⟨hInt, hPrice⟩

theorem nonreservedHigherRemaindersV3_of_deps
    (remainder : TwoForkRemainderStatement) (admission : NonreservedWidthAdmissionV4Statement)
    (clock : VarianceMapTransportStatement) :
    ∀ (β : ℝ) (geometry : Constants β), 1 < β →
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
    ∀ (D : Trial) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ Cw Cg : ℝ) (hβD : D.β = β),
      let K : Constants D.β := hβD ▸ geometry
      NonreservedPricingDomainV2 D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexedV2 D E Kext)
      ∀ b : Bool,
        Integrable (fun z => responseWeight D z * orderedEvaluation b (orderedHigher D) z) π ∧
        (∫ z, |responseWeight D z * orderedEvaluation b (orderedHigher D) z| ∂π) ≤
          C * logSize D.N ^ k * (signedMesh D * (1 + Δ / signedBand D i) / signedMass D) ∧
        |signedHigherIntegral D π b| ≤
          C * logSize D.N ^ k * (signedMesh D * (1 + Δ / signedBand D i) / signedMass D) := by
  intro β geometry hβ
  obtain ⟨A, Ccmp, Cscale, a, hA, _, hscale, ha, hWidth⟩ := admission β hβ
  let B := max Cscale a
  have hB : 0 < B := hscale.trans_le (le_max_left _ _)
  obtain ⟨C, hC, hRemainder⟩ :=
    remainder β A B 2 2 hβ hA hB (by norm_num) (by norm_num)
  have hA' : 0 < A := zero_lt_one.trans_le hA
  refine ⟨C * A, C + A, mul_pos hC hA', (add_pos hC hA').le, ?_⟩
  intro D tag i E Kext Δ Cw Cg hβD
  dsimp only
  intro domain
  let π := orderedTest (extractIndexedV2 D E Kext)
  let w := responseWeight D
  obtain ⟨hSection, _, hρ, _, _, _, _, _, _, _, hPairs, _, _⟩ := domain.1.1
  obtain ⟨_, _, _, hFourth, _, hDelta, _⟩ := hWidth D _ tag i E Kext Δ Cw Cg hβD domain.1
  have hLog := nonreserved_logSize_one_le D.N
  have hLog0 := zero_lt_one.trans_le hLog
  have hFourth' : TaylorFourthCriterion D tag A B := by
    refine hFourth.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) hB.le)
    exact Real.rpow_le_rpow_of_exponent_le hLog (le_max_right _ _)
  have hSource : sourceTestDomain D _ tag := ⟨hSection.1, hSection.2.1, hSection⟩
  have hDomain := nonreservedTaylorPriceDomainV3 domain
  obtain ⟨_, _, _, _, _, _, _, hWeighted⟩ := hRemainder D _ tag hβD hSource hFourth' i π hDomain
  have hBound : ∀ᵐ z ∂π, |w z| ≤ 2 := by
    filter_upwards [hPairs] with z hz
    obtain ⟨_, _, _, _, _, _, hBound, _⟩ := hz
    exact hBound
  obtain ⟨hOrdered, hTied, hOrderedBound, hTiedBound⟩ :=
    hWeighted w (nonreservedResponseWeight_measurableV3 clock domain) hBound
  have hMesh : 0 ≤ signedMesh D := by unfold signedMesh endpointWidth; positivity
  have hMass : 0 ≤ signedMass D := by unfold signedMass clockMass fieldSpeed; positivity
  have hPrice : C * logSize D.N ^ C * TaylorScalePrice D tag .protectedPair i A ≤
      C * A * logSize D.N ^ (C + A) *
        (signedMesh D * (1 + Δ / signedBand D i) / signedMass D) := by
    calc
      _ ≤ C * logSize D.N ^ C *
          (signedMesh D * (A * logSize D.N ^ A * (1 + Δ / signedBand D i)) / signedMass D) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDelta hMesh) hMass)
          (by positivity)
      _ = _ := by rw [Real.rpow_add hLog0]; ring
  intro b
  have step (hInt : Integrable (fun z => w z * orderedEvaluation b (orderedHigher D) z) π)
      (hAbs : (∫ z, |w z * orderedEvaluation b (orderedHigher D) z| ∂π) ≤
        C * logSize D.N ^ C * TaylorScalePrice D tag .protectedPair i A) :
      Integrable (fun z => w z * orderedEvaluation b (orderedHigher D) z) π ∧
      (∫ z, |w z * orderedEvaluation b (orderedHigher D) z| ∂π) ≤
        C * A * logSize D.N ^ (C + A) *
          (signedMesh D * (1 + Δ / signedBand D i) / signedMass D) ∧
      |signedHigherIntegral D π b| ≤
        C * A * logSize D.N ^ (C + A) *
          (signedMesh D * (1 + Δ / signedBand D i) / signedMass D) := by
    refine ⟨hInt, hAbs.trans hPrice, ?_⟩
    have h := norm_integral_le_integral_norm (μ := π)
      (fun z => w z * orderedEvaluation b (orderedHigher D) z)
    exact (by simpa [signedHigherIntegral, weightedResponseIntegral, w, Real.norm_eq_abs] using h :
      |signedHigherIntegral D π b| ≤
        ∫ z, |w z * orderedEvaluation b (orderedHigher D) z| ∂π).trans (hAbs.trans hPrice)
  cases b
  · exact step hOrdered hOrderedBound
  · exact step hTied hTiedBound

end SKUpper
