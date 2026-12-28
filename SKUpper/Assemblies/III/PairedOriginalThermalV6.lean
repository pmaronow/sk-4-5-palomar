module
public import SKUpper.Assemblies.III.OriginalThermalCompensationV6
public import SKUpper.Assemblies.III.PairedOriginalThermalReadoutV6
public import SKUpper.Assemblies.III.PairedOriginalCancellationV6
import all SKUpper.Assemblies.III.SignedOriginalThermalV4
import all SKUpper.Assemblies.III.PairedSignedPartition

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SKUpper

private theorem pairedSigned_eq_sub {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (c : Fin 13) (h11 : c ≠ 11) (h12 : c ≠ 12) (z : Level × Level) :
    pairedSignedClassV2 selection c z =
      pairedComponentClassValueV2 selection false c z -
        pairedComponentClassValueV2 selection true c z := by
  classical
  by_cases hz : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1 <;>
    simp [pairedSignedClassV2, pairedComponentClassValueV2, protectedReuseOnV2,
      ProtectedReuseChoiceV2.signedClass, hz, h11, h12]

private theorem pairedSigned_measurable_of_components {D : Trial}
    (selection : ProtectedReuseSelectionV2 D) (π : Measure (Level × Level))
    (h : ∀ (strict : Bool) (c : Fin 13), c = 0 ∨ c = 4 ∨ c = 5 →
      AEStronglyMeasurable
        (fun z => responseWeight D z * pairedComponentClassValueV2 selection strict c z) π) :
    (∀ c : Fin 13, c = 0 ∨ c = 4 ∨ c = 5 →
      AEStronglyMeasurable (fun z => responseWeight D z * pairedSignedClassV2 selection c z) π) ∧
    AEStronglyMeasurable
      (fun z => responseWeight D z * pairedComponentClassValueV2 selection false 4 z) π := by
  refine ⟨?_, h false 4 (Or.inr (Or.inl rfl))⟩
  intro c hc
  have h11 : c ≠ 11 := by rcases hc with rfl | rfl | rfl <;> decide
  have h12 : c ≠ 12 := by rcases hc with rfl | rfl | rfl <;> decide
  convert (h false c hc).sub (h true c hc) using 1
  funext z
  rw [pairedSigned_eq_sub selection c h11 h12, mul_sub, Pi.sub_apply]

private theorem incidentVariance_nonneg (D : Trial) : 0 ≤ incidentVariance D := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  unfold incidentVariance
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ht) (sub_nonneg.mpr hN))
    (Nat.cast_nonneg _)

private theorem abs_sourcePrefactor_mul_curvature_le (D : Trial) (hρ : 0 < D.ρ)
    (w : Level) :
    |sourcePrefactor D true * (4 * rightCurvature D w / scalarSpeed D ^ 2)| ≤
      |rightCurvature D w| / 2 := by
  have hf : 0 < fieldSpeed D.β D.ρ := mul_pos (sq_pos_of_pos D.positiveBeta) hρ
  have hinc := incidentVariance_nonneg D
  have hspeed : 0 < scalarSpeed D := add_pos_of_pos_of_nonneg hf hinc
  have hratio : 0 ≤ incidentVariance D / scalarSpeed D := div_nonneg hinc hspeed.le
  have hratio' : incidentVariance D / scalarSpeed D ≤ 1 :=
    (div_le_one₀ hspeed).2 (le_add_of_nonneg_left hf.le)
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hN' : (0 : ℝ) < D.N := by positivity
  have hfrac : 0 ≤ ((D.N : ℝ) - 1) / D.N :=
    div_nonneg (sub_nonneg.mpr hN) hN'.le
  have hfrac' : ((D.N : ℝ) - 1) / D.N ≤ 1 :=
    (div_le_one₀ hN').2 (sub_le_self _ zero_le_one)
  have heq : sourcePrefactor D true * (4 * rightCurvature D w / scalarSpeed D ^ 2) =
      ((incidentVariance D / scalarSpeed D) ^ 2 * (((D.N : ℝ) - 1) / D.N)) *
        (rightCurvature D w / 2) := by
    simp only [sourcePrefactor, ite_true, div_pow]
    ring
  rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) hfrac), abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_of_le_one_left (by positivity)
  exact (mul_le_of_le_one_left hfrac (pow_le_one₀ hratio hratio')).trans hfrac'

private theorem tagged_protected_coefficient_bound
    (tags : TaggedCumulantSumsStatement) {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (htag : tag ≠ .ordinary) (hD : SectionFive D K tag) (hρ : 0 < D.ρ)
    {p q : Level} (hp : IsPrescribed D p) (hq : IsPrescribed D q) (hle : q ≤ p)
    (A : protectedAppendsChoice D p q) {C H v : ℝ}
    (hH : |rightCurvature D (varianceMap D p)| ≤ C * H)
    (hv : |rightCurvature D (varianceMap D p)| ≤ C * v) :
    |sourcePrefactor D true * restrictedCumulantSum D A.val 0 1 p p| ≤
      (C / 2) * min H v := by
  have htagged := (tags.2.1 D K tag htag hD p hp).2 q hq hle A p p
    (by simp) (by simp)
  simp only [and_self, ite_true] at htagged
  rw [htagged]
  have hmin : |rightCurvature D (varianceMap D p)| ≤ C * min H v := by
    rcases le_total H v with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  exact (abs_sourcePrefactor_mul_curvature_le D hρ (varianceMap D p)).trans
    ((div_le_div_of_nonneg_right hmin (by norm_num)).trans_eq (by ring))

private theorem component_original_bound_of_factor
    (tags : TaggedCumulantSumsStatement) {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (htag : tag ≠ .ordinary) (hD : SectionFive D K tag) (hρ : 0 < D.ρ)
    {p q : Level} (hp : IsPrescribed D p) (hq : IsPrescribed D q) (hle : q ≤ p)
    (A : protectedAppendsChoice D p q) (strict : Bool)
    (pay : Level → Level → ℝ) {C H v B : ℝ}
    (hH : |rightCurvature D (varianceMap D p)| ≤ C * H)
    (hv : |rightCurvature D (varianceMap D p)| ≤ C * v)
    (hpay : |pay p p| ≤ B)
    (hfactor : componentClassValueWith D q A.val strict 0 = sourcePrefactor D true *
      ∑ rs ∈ ({p,q} : Finset Level).product ({p,q} : Finset Level),
        restrictedCumulantSum D A.val 0 1 rs.1 rs.2 * pay rs.1 rs.2) :
    |componentClassValueWith D q A.val strict 0| ≤ ((C / 2) * min H v) * B := by
  classical
  rw [hfactor, Finset.sum_eq_single_of_mem (p,p) (by simp)]
  · rw [← mul_assoc, abs_mul]
    exact mul_le_mul (tagged_protected_coefficient_bound tags htag hD hρ hp hq hle A hH hv)
      hpay (abs_nonneg _) ((abs_nonneg _).trans
        (tagged_protected_coefficient_bound tags htag hD hρ hp hq hle A hH hv))
  · intro rs hmem hne
    obtain ⟨r, s⟩ := rs
    have hmem' := Finset.mem_product.mp hmem
    have hr : r ∈ ({p,q} : Set Level) := by simpa using hmem'.1
    have hs : s ∈ ({p,q} : Set Level) := by simpa using hmem'.2
    have hn : ¬(r = p ∧ s = p) := fun h => hne (Prod.ext h.1 h.2)
    rw [(tags.2.1 D K tag htag hD p hp).2 q hq hle A r s hr hs,
      ite_eq_right hn, zero_mul]

open QuantitativePaper in
private theorem pairedClass_sub {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (z : Level × Level) (c : Fin 13) (h11 : c ≠ 11) (h12 : c ≠ 12) :
    pairedSignedClassV2 selection c z =
      pairedComponentClassValueV2 selection false c z -
        pairedComponentClassValueV2 selection true c z := by
  by_cases hz : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1 <;>
    simp [pairedSignedClassV2, pairedComponentClassValueV2, protectedReuseOnV2, hz,
      ProtectedReuseChoiceV2.signedClass, h11, h12]

private theorem pairedTied_earlyClasses_zero {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (z : Level × Level) (c : Fin 13) (hc : c = 1 ∨ c = 2) :
    pairedComponentClassValueV2 selection false c z = 0 := by
  have hclass (O Q : TestedOrigin) (a b : OverlapPart) (P : ProtectedPart) :
      componentClass false O Q a b P ≠ some c := by
    rcases hc with rfl | rfl <;>
      cases O <;> cases Q <;> cases a <;> cases b <;> cases P <;>
      simp [componentClass]
  by_cases hz : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1
  · simpa [pairedComponentClassValueV2, protectedReuseOnV2, hz] using
      ProtectedReuseChoiceV2.componentClassValueWith_of_excluded D z.2 (selection z.1 z.2 hz.1 hz.2.1 hz.2.2).tied.val
        false c hclass
  · simp [pairedComponentClassValueV2, protectedReuseOnV2, hz]

private theorem responseWeight_measurable_of_actualBandV6 {D : Trial} {K : Constants D.β}
    {tag : TrialClass} {i : ℕ} {E : ExtractionInput} {Kext Δ Cw Cg : ℝ}
    (domain : NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg) :
    Measurable (responseWeight D) := by
  obtain ⟨hSection, htag, _, _⟩ := domain.1
  have hClock := Marked.trialVarianceTransportV4 D K tag hSection
  have hGeometry : VarianceClockGeometry D := by
    cases tag
    · exact htag.elim
    · exact hClock.1
    · exact hClock.1
  have hs := hGeometry.2.2.1
  have hvar := hGeometry.2.2.2.2.1
  have hImage : Continuous (fun q : Level => imageMultiplier D q) :=
    ((FRSB.continuousOn_GammaPrime (Real.sqrt (scalarSpeed D))
      (Real.sqrt_pos.mpr hs).ne' (imageProfile D)).congr (fun q _ =>
        HexagonPaper.scalarVarianceK_eq_GammaPrime (scalarSpeed D) hs (imageProfile D) q)).domRestrict
  have hgap : Measurable (multiplierGap D) :=
    measurable_const.sub (measurable_const.mul (hImage.measurable.comp hvar.monotone.measurable))
  exact measurable_const.div (hgap.comp measurable_snd)

private theorem pairedOriginalThermalHistoryV6_of_local
    (tags : TaggedCumulantSumsStatement) (factor : PairedOriginalPrefixFactorV6Statement)
    (cubic : PairedOriginalPrefixCubicV6Statement) (clipEstimates : ClipEstimatesStatement)
    (mixedEntry : PairedOriginalMixedEntranceV6Statement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ} {E : ExtractionInput}
    {Kext Δ Cw Cg β A : ℝ} (hβ : D.β = β)
    (domain : NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg)
    (source : SourceChoices D) (realized : RealizedSourceChoices D source)
    (charts : PairedOriginalThermalChartsOnV6 source realized)
    (hA0 : Cg ≤ A) (hA4 : 550128 * β ^ 4 ≤ A) (hA5 : 137532 * β ^ 4 ≤ A) :
    let selection := protectedReuseSelectionOfRealizedV6 D source realized
    let π := orderedTest (extractIndexedV2 D E Kext)
    (∀ c : Fin 13, c = 0 ∨ c = 4 ∨ c = 5 →
      AEStronglyMeasurable (fun z => responseWeight D z * pairedSignedClassV2 selection c z) π) ∧
    AEStronglyMeasurable
      (fun z => responseWeight D z * pairedComponentClassValueV2 selection false 4 z) π ∧
    ∀ᵐ z ∂π, ∀ strict : Bool,
      let r := if strict then z.1 else z.2
      |pairedComponentClassValueV2 selection strict 0 z| ≤
        (A * min (signedBottom D) (signedBand D i)) *
          (momentPower D r .overlap 3 + momentPower D z.2 .overlap 3) ∧
      |pairedComponentClassValueV2 selection strict 4 z| ≤
        (A * signedMesh D) * (thermalMoment D r + thermalMoment D z.2) ∧
      |pairedComponentClassValueV2 selection strict 5 z| ≤
        (A * signedMesh D) * (thermalMoment D r + thermalMoment D z.2) := by
  intro selection π
  have weight := responseWeight_measurable_of_actualBandV6 domain
  have hmeas (b : Bool) (c : Fin 13) (hc : c = 0 ∨ c = 4 ∨ c = 5) :
      AEStronglyMeasurable (fun z => responseWeight D z * pairedComponentClassValueV2 selection b c z) π := by
    obtain ⟨chart⟩ := charts.phase b c hc
    exact (weight.mul chart.measurable).aestronglyMeasurable
  obtain ⟨hsigned, htied⟩ := pairedSigned_measurable_of_components selection π hmeas
  refine ⟨hsigned, htied, ?_⟩
  have hd := domain.1
  dsimp only [NonreservedBandDomainV3] at hd
  obtain ⟨hSection, hTag, hρ, _, hv, _, _, _, _, _, hGeom, _⟩ := hd
  have hn : tag ≠ .ordinary := by rintro rfl; exact hTag
  let hD : sourceTestDomain D K tag := ⟨hSection.1, hSection.2.1, hSection⟩
  have hb : 0 ≤ min (signedBottom D) (signedBand D i) := le_min (signedBottom_nonneg D hρ) hv.le
  have hT : 0 ≤ signedMesh D := Real.rpow_nonneg (Nat.cast_nonneg D.N) _
  filter_upwards [hGeom] with z hz
  obtain ⟨hp, hq, hqp, _, _, _, _, hcurv⟩ := hz
  have hActive : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1 := ⟨hq.2.1, hqp, hp.2.2⟩
  let pair := selection z.1 z.2 hq.2.1 hqp hp.2.2
  intro strict r
  let packet := pair.originalAppendV6 strict
  have componentEq (c : Fin 13) : pairedComponentClassValueV2 selection strict c z =
      componentClassValueWith D z.2 packet.val strict c := by
    cases strict <;> simp [pairedComponentClassValueV2, protectedReuseOnV2, hActive,
      packet, pair, ProtectedReuseChoiceV2.originalAppendV6]
  have hr : r ∈ ({z.1,z.2} : Set Level) := by cases strict <;> simp [r]
  have hpr : IsPrescribed D r := by cases strict <;> simp [r, hp, hq]
  have hqr : z.2 ≤ r := by cases strict <;> simp [r, hqp.le]
  have h0 := component_original_bound_of_factor tags hn hSection hρ hpr hq hqr packet strict
    (originalPrefixPayoffV6 D packet) (hcurv r hr).2.2.1 (hcurv r hr).2.2.2
    (cubic D K tag hD source realized z.1 z.2 hp hq hqp strict)
    (factor D K tag hD source realized z.1 z.2 hp hq hqp strict)
  have h4 := componentClass_four_leV6 clipEstimates mixedEntry hD hρ hn source realized hp hq hqp strict
  have h5 := componentClass_five_leV6 hD hρ hn packet strict
  rw [hβ] at h4 h5
  rw [componentEq, componentEq, componentEq]
  refine ⟨h0.trans ?_, h4.trans ?_, h5.trans ?_⟩
  · have hC : 0 ≤ momentPower D r .overlap 3 + momentPower D z.2 .overlap 3 :=
      add_nonneg (overlapCube_nonneg _ _) (overlapCube_nonneg _ _)
    rw [show Cg / 2 * min (signedBottom D) (signedBand D i) *
      (2 * (momentPower D r .overlap 3 + momentPower D z.2 .overlap 3)) =
      Cg * min (signedBottom D) (signedBand D i) *
        (momentPower D r .overlap 3 + momentPower D z.2 .overlap 3) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA0 hb) hC
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA4 hT)
      (add_nonneg (thermalMoment_nonneg _ _) (thermalMoment_nonneg _ _))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA5 hT)
      (add_nonneg (thermalMoment_nonneg _ _) (thermalMoment_nonneg _ _))

def ClassifySignedTermsPairedOriginalAndThermalTermsV6Statement : Prop :=
  NonreservedWidthAdmissionV4Statement →
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      ∀ (source : SourceChoices D) (realized : RealizedSourceChoices D source),
      PairedOriginalThermalChartsOnV6 source realized →
      let selection := protectedReuseSelectionOfRealizedV6 D source realized
      let π := orderedTest (extractIndexedV2 D E Kext)
      let v := signedBand D i
      let M := signedMass D
      let T := signedMesh D
      let L := C * logSize D.N ^ C
      (∀ c : Fin 13, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 5 →
        Integrable (fun z => responseWeight D z * pairedSignedClassV2 selection c z) π) ∧
      Integrable (fun z => responseWeight D z * pairedComponentClassValueV2 selection false 4 z) π ∧
      |pairedSignedClassIntegralV2 selection 0 π| ≤ L * (min (signedBottom D) v * (1+Δ/v)/M) ∧
      pairedSignedClassIntegralV2 selection 1 π = 0 ∧
      pairedSignedClassIntegralV2 selection 2 π = 0 ∧
      max |pairedSignedClassIntegralV2 selection 4 π| |pairedTiedClassFiveV2 selection π| ≤
        L * (T/(M*v)) ∧
      |pairedSignedClassIntegralV2 selection 5 π| ≤ L * (T/(M*v))

set_option maxHeartbeats 1000000 in
theorem classifySignedTermsPairedOriginalAndThermalV6_of_history
    (tags : TaggedCumulantSumsStatement) (hard : HardTrialGeometryStatement)
    (middle : MiddleTrialConstructionStatement)
    (later : PairedOriginalLaterThermalCenterV6Statement)
    (outside : PairedOriginalOutsideReindexV6Statement)
    (factor : PairedOriginalPrefixFactorV6Statement)
    (cubic : PairedOriginalPrefixCubicV6Statement)
    (clipEstimates : ClipEstimatesStatement) (mixedEntry : PairedOriginalMixedEntranceV6Statement)
    (thermal : BandThermalTraceStatement) (cube : IntegratedCubeStatement)
    (slope : PenalizedSlopeStatement) :
    ClassifySignedTermsPairedOriginalAndThermalTermsV6Statement := by
  intro width β Cw Cg hβ hCw hCg
  have hβp : 0 < β := by linarith
  let A := 1 + Cg + 137532 * β ^ 4 + 550128 * β ^ 4
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨CΔ, Ccmp, _, _, hCΔ, hCcmp, _, _, hWidth⟩ := width β hβ
  obtain ⟨Cc, hCc, hCube⟩ := cube β Ccmp hβp hCcmp
  obtain ⟨Ct, hCt, hThermal⟩ := thermal.2 β hβp
  let C := 1 + CΔ + Cc + Ct + 10 * A * Cc * CΔ + 10 * A * Ct
  have hCΔp : 0 < CΔ := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro D K tag i E Kext Δ hD hDomain source realized charts selection
  dsimp only
  let π := orderedTest (extractIndexedV2 D E Kext)
  let v := signedBand D i
  let M := signedMass D
  let T := signedMesh D
  let L := C * logSize D.N ^ C
  let b := min (signedBottom D) v
  have hA0 : Cg ≤ A := by dsimp [A]; linarith [mul_nonneg (by norm_num : 0 ≤ (137532 : ℝ)) (pow_nonneg hβp.le 4), mul_nonneg (by norm_num : 0 ≤ (550128 : ℝ)) (pow_nonneg hβp.le 4)]
  have hA4 : 550128 * β ^ 4 ≤ A := by dsimp [A]; linarith [mul_nonneg (by norm_num : 0 ≤ (137532 : ℝ)) (pow_nonneg hβp.le 4)]
  have hA5 : 137532 * β ^ 4 ≤ A := by dsimp [A]; linarith [mul_nonneg (by norm_num : 0 ≤ (550128 : ℝ)) (pow_nonneg hβp.le 4)]
  obtain ⟨hMeas, hTiedMeas, hHistory⟩ := pairedOriginalThermalHistoryV6_of_local
    tags factor cubic clipEstimates mixedEntry hD hDomain source realized charts hA0 hA4 hA5
  have hCancel := pairedOutsideCancellationV6_of_native tags hard middle later outside hDomain source realized
  obtain ⟨hsnd, hfst⟩ := savedMarginals hDomain
  have hd := hDomain.1
  dsimp only [NonreservedBandDomainV3] at hd
  obtain ⟨hSection, _, hρ, _, hv, hΔ, _, _, _, _, hGeom, _⟩ := hd
  have hTrial := momentTrial_of_sourceDomain slope ⟨hSection.1, hSection.2.1, hSection⟩
  have hCubeInt : Integrable (overlapCube D) (bandMeasure D i) :=
    (integrable_overlapMoment D hρ 3).restrict
  have hThermalInt : Integrable (thermalMoment D)
      ((freeMeasure D).restrict {q : Level | v ≤ cdf D q}) :=
    (thermalMoment_integrable D hρ).restrict
  have hM : 0 < M := signedMass_pos D hρ
  have hT : 0 ≤ T := by unfold T signedMesh endpointWidth; positivity
  have hb : 0 ≤ b := le_min (signedBottom_nonneg D hρ) hv.le
  have hlog := one_le_logSize D.N
  have hlogpos : 0 < logSize D.N := zero_lt_one.trans_le hlog
  have hw : ∀ᵐ z ∂π, |responseWeight D z| ≤ 2 :=
    hGeom.mono (fun _ hz => hz.2.2.2.2.2.2.1)
  have hSubset : cdfBand D i ⊆ {q : Level | v ≤ cdf D q} := fun _ hq => hq.2.1
  have hThermalBand : Integrable (thermalMoment D) (bandMeasure D i) :=
    hThermalInt.mono_measure (Measure.restrict_mono hSubset le_rfl)
  have hTh : (∫ q, thermalMoment D q ∂bandMeasure D i) ≤ Ct * logSize D.N ^ Ct / (M * v) :=
    (setIntegral_mono_set hThermalInt (.of_forall (thermalMoment_nonneg D))
      (Filter.Eventually.of_forall hSubset)).trans ((hThermal D hD hTrial).2 v hv)
  let Δ' := comparisonWidth D tag CΔ CΔ
  obtain ⟨_, hWidthLower, hComparison, _, _, hCmp, _⟩ := hWidth D K tag i E Kext Δ Cw Cg hD hDomain
  have hMc : MomentComparison D Ccmp Δ' :=
    ⟨hTrial, hWidthLower, fun q => hComparison.1 q q.property⟩
  let B := CΔ * logSize D.N ^ CΔ
  have hCu : (∫ q, overlapCube D q ∂bandMeasure D i) ≤
      Cc * logSize D.N ^ Cc * (B * (1+Δ/v)) / M :=
    ((hCube D hD Δ' hMc .overlap).1 i).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCmp (by positivity)) hM.le)
  have scaled (d e : ℝ) (hd : 0 ≤ d) (hdC : d ≤ C) (heC : e ≤ C) :
      d * logSize D.N ^ e ≤ L :=
    mul_le_mul hdC (Real.rpow_le_rpow_of_exponent_le hlog heC) (by positivity) hC.le
  have hcc : 0 ≤ 10 * A * Cc * CΔ := by positivity
  have htt : 0 ≤ 10 * A * Ct := by positivity
  have hcScale : (10 * A * Cc * CΔ) * logSize D.N ^ (Cc + CΔ) ≤ L := by
    apply scaled _ _ hcc <;> dsimp [C] <;> linarith
  have htScale : (10 * A * Ct) * logSize D.N ^ Ct ≤ L := by
    apply scaled _ _ htt <;> dsimp [C] <;> linarith
  have envelope {a b : ℝ} {f : Level → ℝ} {test : Level × Level → ℝ}
      (hf : Integrable f (bandMeasure D i))
      (hMeas : AEStronglyMeasurable (fun z => responseWeight D z * test z) π)
      (hBound : ∀ᵐ z ∂π, |test z| ≤ a * f z.1 + b * f z.2) :
      Integrable (fun z => responseWeight D z * test z) π := by
    have hip := ((hf.smul_measure (c := (2 : ℝ≥0∞)) (by simp)).mono_measure hfst)
      |>.comp_measurable measurable_fst
    have hiq := (hf.mono_measure hsnd).comp_measurable measurable_snd
    apply (((hip.const_mul a).add (hiq.const_mul b)).const_mul 2).mono' hMeas
    filter_upwards [hw, hBound] with z hz h
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hz h (abs_nonneg _) (by norm_num)
  have econ (c : Fin 13) (hc : c = 0 ∨ c = 4 ∨ c = 5)
      {a : ℝ} (ha : 0 ≤ a) {f : Level → ℝ} (hf : Integrable f (bandMeasure D i))
      (hn : ∀ q, 0 ≤ f q)
      (hs : ∀ᵐ z ∂π, ∀ strict : Bool,
        let r := if strict then z.1 else z.2
        |pairedComponentClassValueV2 selection strict c z| ≤ a * (f r + f z.2)) :
      Integrable (fun z => responseWeight D z * pairedSignedClassV2 selection c z) π ∧
      |pairedSignedClassIntegralV2 selection c π| ≤ 10 * a * (∫ q, f q ∂bandMeasure D i) := by
    have hc11 : c ≠ 11 := by rcases hc with rfl | rfl | rfl <;> decide
    have hc12 : c ≠ 12 := by rcases hc with rfl | rfl | rfl <;> decide
    have hdiff : ∀ᵐ z ∂π, |pairedSignedClassV2 selection c z| ≤ a * f z.1 + (3*a) * f z.2 := by
      filter_upwards [hs] with z h
      rw [pairedClass_sub selection z c hc11 hc12]
      refine (abs_sub _ _).trans ?_
      have hstrict := h true
      have htied := h false
      dsimp at hstrict htied
      linarith only [hstrict, htied]
    refine ⟨envelope hf (hMeas c hc) hdiff, ?_⟩
    simpa only [pairedSignedClassIntegralV2, show ∀ a : ℝ, 2 * (2 * a + 3 * a) = 10 * a by intro; ring]
      using weighted_bound hsnd hfst hw hf hn ha (by positivity) (hMeas c hc) hdiff
  have hzeros (c : Fin 13) (hc : c = 1 ∨ c = 2)
      (hs : ∀ᵐ z ∂π, pairedComponentClassValueV2 selection true c z = 0) :
      Integrable (fun z => responseWeight D z * pairedSignedClassV2 selection c z) π ∧
      pairedSignedClassIntegralV2 selection c π = 0 := by
    have hzero : (fun z => responseWeight D z * pairedSignedClassV2 selection c z) =ᵐ[π]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hs] with z h
      have hc11 : c ≠ 11 := by rcases hc with rfl | rfl <;> decide
      have hc12 : c ≠ 12 := by rcases hc with rfl | rfl <;> decide
      simp [pairedClass_sub selection z c hc11 hc12, h, pairedTied_earlyClasses_zero selection z c hc]
    refine ⟨(integrable_congr hzero).mpr (integrable_zero _ _ _), ?_⟩
    exact (integral_congr_ae hzero).trans (by simp)
  have hthFin :
      10 * (A * T) * (∫ q, thermalMoment D q ∂bandMeasure D i) ≤ L * (T/(M*v)) := by
    calc
      _ ≤ 10 * (A * T) * (Ct * logSize D.N ^ Ct / (M*v)) :=
        mul_le_mul_of_nonneg_left hTh (by positivity)
      _ = ((10 * A * Ct) * logSize D.N ^ Ct) * (T/(M*v)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htScale (by positivity)
  have h0 := econ 0 (by simp) (a := A*b) (by positivity) hCubeInt
    (overlapCube_nonneg D) (hHistory.mono (fun _ h strict => (h strict).1))
  have h1 := hzeros 1 (Or.inl rfl) (hCancel.mono (fun _ h => h.1))
  have h2 := hzeros 2 (Or.inr rfl) (hCancel.mono (fun _ h => h.2))
  have h4 := econ 4 (by simp) (a := A*T) (by positivity) hThermalBand
    (thermalMoment_nonneg D) (hHistory.mono (fun _ h strict => (h strict).2.1))
  have h5 := econ 5 (by simp) (a := A*T) (by positivity) hThermalBand
    (thermalMoment_nonneg D) (hHistory.mono (fun _ h strict => (h strict).2.2))
  have htied : ∀ᵐ z ∂π, |pairedComponentClassValueV2 selection false 4 z| ≤
      0 * thermalMoment D z.1 + (2*(A*T)) * thermalMoment D z.2 := by
    filter_upwards [hHistory] with z h
    have hn := (h false).2.1
    dsimp at hn
    linarith only [hn]
  refine ⟨?_, envelope hThermalBand hTiedMeas htied, ?_, h1.2, h2.2,
    max_le (h4.2.trans hthFin) ?_, h5.2.trans hthFin⟩
  · intro c hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    exacts [h0.1, h1.1, h2.1, h4.1, h5.1]
  · calc
      _ ≤ _ := h0.2
      _ ≤ 10 * (A*b) * (Cc * logSize D.N ^ Cc * (B * (1+Δ/v)) / M) :=
        mul_le_mul_of_nonneg_left hCu (by positivity)
      _ = ((10 * A * Cc * CΔ) * logSize D.N ^ (Cc + CΔ)) * (b * (1+Δ/v)/M) := by
        rw [Real.rpow_add hlogpos]
        dsimp [B]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcScale (by positivity)
  · refine (weighted_bound hsnd hfst hw hThermalBand (thermalMoment_nonneg D)
      (by norm_num) (by positivity) hTiedMeas htied).trans ?_
    refine le_trans ?_ hthFin
    have hi : 0 ≤ ∫ q, thermalMoment D q ∂bandMeasure D i := integral_nonneg (thermalMoment_nonneg D)
    apply mul_le_mul_of_nonneg_right _ hi
    nlinarith only [mul_nonneg hA.le hT]

end SKUpper
