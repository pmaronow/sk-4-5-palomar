module
public import SKUpper.Statements.III.SingleForkNearCurvatureV2
public import SKUpper.Statements.III.SingleForkResponse
public import SKUpper.Statements.III.SingleForkRemainder
public import SKUpper.Statements.III.TaggedCumulantSumsParts
public import SKUpper.Statements.I.PenalizedSlope
public import SKUpper.Definitions.Local.II.MomentData
public import SKUpper.Statements.II.VarianceMapTransport

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SKUpper

local instance (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite _ _

private theorem sectionFiveClock {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hclock : VarianceMapTransportStatement) (hD : SectionFive D K tag)
    (htag : tag ≠ .ordinary) : VarianceClockGeometry D := by
  have h := hclock D K tag hD
  cases tag with
  | ordinary => exact (htag rfl).elim
  | hard => exact h.1
  | middle => exact h.1

private theorem ae_prescribedOriginal_on_mask {D : Trial} {j : ℕ} {J : Set Level}
    (hJ : MeasurableSet J) (hsub : J ⊆ cdfBand D j ∩ physicalInterior) :
    ∀ᵐ q ∂(freeMeasure D).restrict J, prescribedOriginal D q := by
  have hs : ∀ᵐ q ∂freeMeasure D, q ∈ freeSupport D :=
    (freeMeasure D).support_mem_ae
  filter_upwards [ae_restrict_mem hJ, ae_mono Measure.restrict_le_self hs] with q hq hqs
  exact ⟨(hsub hq).2, hqs⟩

private theorem totalVariation_toSignedMeasure {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] : μ.toSignedMeasure.totalVariation = μ := by
  let jordan : JordanDecomposition α := ⟨μ, 0, Measure.MutuallySingular.zero_right⟩
  have h : μ.toSignedMeasure = jordan.toSignedMeasure := by
    simp [jordan, JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_zero]
  rw [SignedMeasure.totalVariation, SignedMeasure.toJordanDecomposition_eq h]
  exact add_zero μ

private theorem remainder_on_mask
    {β width fourth C : ℝ} {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hrem : ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
      D.β = β → sourceTestDomain D K trial → TaylorFourthCriterion D trial width fourth →
      ∀ (j : ℕ) (Λ : SignedMeasure Level),
        (∀ᵐ p ∂Λ.totalVariation, prescribedOriginal D p) →
        Λ.totalVariation ≤ ENNReal.ofReal 1 • TaylorBandRestriction D j →
          let F := fun p => signedHigherRemainder D .oneOriginal p p
          let v := bandValue D.s j
          let M := clockMass D.N D.β D.ρ
          let Q := ∫ p, |F p| ∂Λ.totalVariation
          Integrable F Λ.totalVariation ∧
            Q ≤ C * logSize D.N ^ C * TaylorScalePrice D trial .oneOriginal j width ∧
            (v ≤ 1 → Q ≤ C * logSize D.N ^ C / (M * v)))
    (hβ : D.β = β) (hD : sourceTestDomain D K tag)
    (hfourth : TaylorFourthCriterion D tag width fourth)
    {j : ℕ} {J : Set Level} (hJ : MeasurableSet J)
    (hsub : J ⊆ cdfBand D j ∩ physicalInterior) (hv : bandValue D.s j ≤ 1) :
    Integrable (fun q => signedHigherRemainder D .oneOriginal q q) ((freeMeasure D).restrict J) ∧
    (∫ q in J, |signedHigherRemainder D .oneOriginal q q| ∂freeMeasure D) ≤
      C * logSize D.N ^ C / (clockMass D.N D.β D.ρ * bandValue D.s j) := by
  let η := (freeMeasure D).restrict J
  let Λ := η.toSignedMeasure
  have hΛ : Λ.totalVariation = η := totalVariation_toSignedMeasure η
  have hprescribed : ∀ᵐ q ∂Λ.totalVariation, prescribedOriginal D q := by
    rw [hΛ]
    exact ae_prescribedOriginal_on_mask hJ hsub
  have hdom : Λ.totalVariation ≤ ENNReal.ofReal 1 • TaylorBandRestriction D j := by
    rw [hΛ, ENNReal.ofReal_one, one_smul, TaylorBandRestriction]
    exact Measure.restrict_mono hsub le_rfl
  obtain ⟨hint, _, hbound⟩ := hrem D K tag hβ hD hfourth j Λ hprescribed hdom
  rw [hΛ] at hint hbound
  exact ⟨hint, hbound hv⟩

private theorem nearDisplacement_abs_le
    (D : Trial) (q : Level) (C : ℝ) (hspeed : scalarSpeed D ≠ 0)
    (hprimitive : scalarPrimitive D (varianceMap D q) = -oneOriginalBothFreshQuadratic D q)
    (hresponse : ∃ site : ℝ, |site| ≤ C / (D.N : ℝ) ∧
      expectedSelfOverlap D q - imageGamma D (varianceMap D q) =
        quadraticCorner D .oneOriginal q q + signedHigherRemainder D .oneOriginal q q + site)
    (hshift : (varianceMap D q : ℝ) - (q : ℝ) =
      (incidentVariance D / scalarSpeed D) * (expectedSelfOverlap D q - (q : ℝ))) :
    |singleForkNearDisplacement D q| ≤
      |fieldSpeed D.β D.ρ / scalarSpeed D| * |expectedSelfOverlap D q - (q : ℝ)| +
      |quadraticCorner D .oneOriginal q q - oneOriginalBothFreshQuadratic D q| +
      |signedHigherRemainder D .oneOriginal q q| + C / (D.N : ℝ) := by
  obtain ⟨site, hsite, hresponse⟩ := hresponse
  have hdiff : singleForkNearDisplacement D q =
      fieldSpeed D.β D.ρ / scalarSpeed D * (expectedSelfOverlap D q - (q : ℝ)) -
      (quadraticCorner D .oneOriginal q q - oneOriginalBothFreshQuadratic D q) -
      signedHigherRemainder D .oneOriginal q q - site := by
    unfold singleForkNearDisplacement scalarDisplacement
    rw [hprimitive]
    have hc : fieldSpeed D.β D.ρ / scalarSpeed D + incidentVariance D / scalarSpeed D = 1 := by
      have hs := congrArg (fun x : ℝ => x / scalarSpeed D) (show
        fieldSpeed D.β D.ρ + incidentVariance D = scalarSpeed D from rfl)
      rw [add_div] at hs
      simpa [hspeed] using hs
    have hm := congrArg (fun x : ℝ => x * (expectedSelfOverlap D q - (q : ℝ))) hc
    rw [add_mul, one_mul] at hm
    linarith
  rw [hdiff]
  calc
    _ ≤ |fieldSpeed D.β D.ρ / scalarSpeed D * (expectedSelfOverlap D q - (q : ℝ)) -
          (quadraticCorner D .oneOriginal q q - oneOriginalBothFreshQuadratic D q) -
          signedHigherRemainder D .oneOriginal q q| + |site| := abs_sub _ _
    _ ≤ _ := by
      have habs := abs_mul (fieldSpeed D.β D.ρ / scalarSpeed D)
        (expectedSelfOverlap D q - (q : ℝ))
      linarith [abs_sub (fieldSpeed D.β D.ρ / scalarSpeed D *
          (expectedSelfOverlap D q - (q : ℝ)) -
          (quadraticCorner D .oneOriginal q q - oneOriginalBothFreshQuadratic D q))
          (signedHigherRemainder D .oneOriginal q q),
        abs_sub (fieldSpeed D.β D.ρ / scalarSpeed D *
          (expectedSelfOverlap D q - (q : ℝ)))
          (quadraticCorner D .oneOriginal q q - oneOriginalBothFreshQuadratic D q)]

private theorem logSize_ge_one (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  have h : 0 ≤ Real.log (2 + (N : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  linarith

private theorem integrable_nearDisplacement {D : Trial} (hg : VarianceClockGeometry D)
    (hmeas : Measurable (scalarPrimitive D)) {B : ℝ}
    (hbound : ∀ w : Level, ENNReal.ofReal |scalarPrimitive D w| +
      eVariationOn (scalarPrimitive D) univ ≤ ENNReal.ofReal B)
    (J : Set Level) : Integrable (singleForkNearDisplacement D) ((freeMeasure D).restrict J) := by
  obtain ⟨e, he⟩ := hg.2.2.2.1
  have hmap : Continuous (varianceMap D) := by
    rw [← funext he]
    exact e.continuous
  have hsqrt : Real.sqrt (scalarSpeed D) ≠ 0 := (Real.sqrt_pos.2 hg.2.2.1).ne'
  have hΓ : Continuous (fun w : Level => imageGamma D w) := by
    exact continuousOn_iff_continuous_domRestrict.1 (FRSB.continuousOn_Gamma _ hsqrt _)
  have hdisp : Integrable (fun q => scalarDisplacement D (varianceMap D q))
      ((freeMeasure D).restrict J) := by
    have hc : Continuous (fun q => scalarDisplacement D (varianceMap D q)) :=
      (hΓ.comp hmap).sub (continuous_subtype_val.comp hmap)
    apply (integrable_const (1 : ℝ)).mono' hc.measurable.aestronglyMeasurable
    exact .of_forall fun q => by
      rw [Real.norm_eq_abs, abs_le, scalarDisplacement]
      have hglo : 0 ≤ imageGamma D (varianceMap D q) := by
        rw [imageGamma, HexagonPaper.scalarVarianceGamma, FRSB.Gamma_eq_selectedSecondMoment _ hsqrt]
        exact Paper.selectedParisiSecondMoment_nonneg _ _ _ _ _
      have hghi : imageGamma D (varianceMap D q) ≤ 1 := by
        rw [imageGamma, HexagonPaper.scalarVarianceGamma, FRSB.Gamma_eq_selectedSecondMoment _ hsqrt]
        exact Paper.selectedParisiSecondMoment_le_one _ _ _ _ _
      constructor <;> linarith [(varianceMap D q).property.1, (varianceMap D q).property.2]
  have hprim : Integrable (fun q => scalarPrimitive D (varianceMap D q))
      ((freeMeasure D).restrict J) := by
    apply (integrable_const (max 0 B)).mono' (hmeas.comp hmap.measurable).aestronglyMeasurable
    refine .of_forall fun q => ?_
    rw [Real.norm_eq_abs]
    apply (ENNReal.ofReal_le_ofReal_iff (le_max_left 0 B)).mp
    exact (le_add_of_nonneg_right (by positivity)).trans <|
      (hbound (varianceMap D q)).trans (ENNReal.ofReal_le_ofReal (le_max_right 0 B))
  exact hdisp.sub hprim

private theorem fieldSpeed_div_scalarSpeed_le {D : Trial}
    (hN : 2 ≤ D.N) (hpos : 0 < scalarSpeed D) :
    |fieldSpeed D.β D.ρ / scalarSpeed D| ≤ 2 * D.ρ := by
  have hn : (2 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN
  have hfrac : (1 : ℝ) / 2 ≤ ((D.N : ℝ) - 1) / (D.N : ℝ) :=
    (le_div_iff₀ (by positivity)).2 (by linarith)
  have ht : 0 ≤ 1 - D.ρ := sub_nonneg.mpr D.timeRange.2
  have hinc : D.β ^ 2 * (1 - D.ρ) * (1 / 2) ≤ incidentVariance D := by
    rw [incidentVariance, oldTime, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hfrac (mul_nonneg (sq_nonneg _) ht)
  have hs : D.β ^ 2 / 2 ≤ scalarSpeed D := by
    unfold scalarSpeed fieldSpeed
    nlinarith [mul_nonneg (sq_nonneg D.β) D.timeRange.1]
  have hf : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  rw [abs_of_nonneg (div_nonneg hf hpos.le)]
  apply (div_le_iff₀ hpos).2
  unfold fieldSpeed
  nlinarith [mul_le_mul_of_nonneg_left hs D.timeRange.1]

private theorem siteBound {D : Trial} {j : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : 0 < D.ρ) (hv : bandValue D.s j ≤ 1) :
    C / (D.N : ℝ) ≤ C * D.β ^ 2 / (clockMass D.N D.β D.ρ * bandValue D.s j) := by
  have hN : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hvpos : 0 < bandValue D.s j := by
    unfold bandValue
    exact mul_pos (by positivity) D.floorRange.1
  have hβ : 0 < D.β ^ 2 := pow_pos D.positiveBeta _
  have hclock : 0 < clockMass D.N D.β D.ρ * bandValue D.s j := by
    unfold clockMass fieldSpeed
    exact mul_pos (mul_pos hN (mul_pos hβ hρ)) hvpos
  have hprod : D.ρ * bandValue D.s j ≤ 1 :=
    (mul_le_of_le_one_right D.timeRange.1 hv).trans D.timeRange.2
  have hcross : clockMass D.N D.β D.ρ * bandValue D.s j ≤ (D.N : ℝ) * D.β ^ 2 := by
    unfold clockMass fieldSpeed
    calc
      _ = ((D.N : ℝ) * D.β ^ 2) * (D.ρ * bandValue D.s j) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hprod
  apply (div_le_div_iff₀ hN hclock).2
  calc
    _ ≤ C * ((D.N : ℝ) * D.β ^ 2) := mul_le_mul_of_nonneg_left hcross hC
    _ = _ := by ring

private theorem restrictedFreeMass_le_one (D : Trial) (J : Set Level) :
    ((freeMeasure D).restrict J).real univ ≤ 1 := by
  rw [Measure.real, Measure.restrict_apply_univ]
  have h := measure_mono (μ := freeMeasure D) (subset_univ J)
  change freeMeasure D J ≤ QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s univ at h
  rw [QuantitativeFollowup.parisiFreeMeasure_univ] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (by
    rw [ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
    linarith [D.floorRange.1])

private theorem integrable_abs_meanMismatch (D : Trial) (J : Set Level) :
    Integrable (fun q => |expectedSelfOverlap D q - (q : ℝ)|) ((freeMeasure D).restrict J) := by
  have hmeas : Continuous (expectedSelfOverlap D) :=
    QuantitativeFollowup.continuous_vectorMeanOverlap _ _ _ _ _
  apply (integrable_const (1 : ℝ)).mono'
    (hmeas.sub continuous_subtype_val).abs.measurable.aestronglyMeasurable
  exact .of_forall fun q => by
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    have h := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one
      (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at h
    change -1 ≤ expectedSelfOverlap D q - (q : ℝ) ∧ expectedSelfOverlap D q - (q : ℝ) ≤ 1
    constructor <;> linarith [h.1, h.2, q.property.1, q.property.2]

private theorem twiceTaggedScalar_abs_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (htags : TaggedCumulantRestrictedTransportStatement) (hD : SectionFive D K tag)
    (htag : tag ≠ .ordinary) (hg : VarianceClockGeometry D) {p : Level}
    (hp : prescribedOriginal D p) (A : singleForkAppendsChoice D p) {b : ℝ}
    (hb : |rightCurvature D (varianceMap D p)| ≤ b) :
    |sourcePrefactor D false * restrictedCumulantSum D A.val 0 1 p p| ≤ b / 2 := by
  have ht := (htags D K tag htag hD p ⟨hp.2, hp.1⟩).1 A
  have hs := hg.2.2.1
  have hfield : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  have hi : 0 ≤ incidentVariance D / scalarSpeed D := div_nonneg hg.2.1.le hs.le
  have hi' : incidentVariance D / scalarSpeed D ≤ 1 :=
    (div_le_one₀ hs).2 (le_add_of_nonneg_left hfield)
  have hcoef : sourcePrefactor D false * restrictedCumulantSum D A.val 0 1 p p =
      (incidentVariance D / scalarSpeed D)^2 * (rightCurvature D (varianceMap D p) / 2) := by
    simp [sourcePrefactor, ht, div_pow]
    ring
  rw [hcoef, abs_mul, abs_of_nonneg (sq_nonneg _), abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  calc
    _ ≤ |rightCurvature D (varianceMap D p)| / 2 :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ hi hi')
    _ ≤ _ := div_le_div_of_nonneg_right hb (by norm_num)

public theorem singleForkStationarityNearCurvaturePrice_of_maskedQuadratic
    (hprimitive : SingleForkStationaritySingleSourcePrimitiveStatement)
    (hresponse : SingleForkResponseStatement) (hrem : SingleForkRemainderStatement)
    (hclock : VarianceMapTransportStatement) (hquad : SingleForkMaskedQuadraticPriceStatement) :
    SingleForkStationarityNearCurvaturePriceStatement := by
  intro β hβ
  obtain ⟨Cp, kp, _, _, Np, hp⟩ := hprimitive β hβ
  obtain ⟨Cs, hCs, hs⟩ := hresponse β hβ
  obtain ⟨fourth, hfourth, Nt, hcriterion⟩ := hrem.1 β 1 hβ le_rfl
  obtain ⟨Cr, hCr, hr⟩ := hrem.2 β 1 fourth 1 hβ le_rfl hfourth zero_lt_one
  obtain ⟨Cq, kq, hCq, hkq, Nq, hq⟩ := hquad β hβ
  let k := max kq Cr
  let C := 2 + Cq + Cr + Cs * β ^ 2
  refine ⟨C, k, by dsimp [C]; positivity, hkq.trans (le_max_left _ _),
    max Np (max Nt Nq), ?_⟩
  intro D K tag hβD hlarge htag hD j b J hb hJ hsub hcurv
  have hg := sectionFiveClock hclock hD htag
  obtain ⟨hMeas, hIdent, _, _, hBound⟩ :=
    hp D K tag hβD ((le_max_left _ _).trans hlarge) htag hD
  have hNear := integrable_nearDisplacement hg hMeas hBound J
  refine ⟨hNear, ?_⟩
  let η := (freeMeasure D).restrict J
  let B := (clockMass D.N D.β D.ρ * bandValue D.s j)⁻¹
  let V := b * integratedVariance D η
  let E := D.ρ * ∫ q, |expectedSelfOverlap D q - (q : ℝ)| ∂η
  let L := logSize D.N ^ k
  change (∫ q, |singleForkNearDisplacement D q| ∂η) ≤ C * L * (B + V + E)
  have hlog := logSize_ge_one D.N
  have hL : 1 ≤ L := Real.one_le_rpow hlog (hkq.trans (le_max_left _ _))
  have hρ := hg.1.1
  have hB : 0 ≤ B := by
    have hfloor := D.floorRange.1
    have hβ := D.positiveBeta
    dsimp [B, clockMass, fieldSpeed, bandValue]
    positivity
  have hV : 0 ≤ V :=
    mul_nonneg hb (integral_nonneg fun q => integral_nonneg fun z => sq_nonneg _)
  have hE : 0 ≤ E := mul_nonneg hρ.le (integral_nonneg fun q => abs_nonneg _)
  by_cases hv : bandValue D.s j ≤ 1
  · have hdom : sourceTestDomain D K tag := ⟨hD.1, hD.2.1, hD⟩
    have hcrit := hcriterion D K tag hβD.symm hdom
      ((le_max_left Nt Nq).trans ((le_max_right Np _).trans hlarge)) (Or.inl htag)
    obtain ⟨hR, hRbound⟩ := remainder_on_mask hr hβD.symm hdom hcrit hJ hsub hv
    obtain ⟨hQ, hQbound⟩ := hq D K tag hβD
      ((le_max_right Nt Nq).trans ((le_max_right Np _).trans hlarge))
      htag hD j b J hb hJ hsub hcurv
    let F := fun q => |expectedSelfOverlap D q - (q : ℝ)|
    let Q := fun q => |quadraticCorner D .oneOriginal q q - oneOriginalBothFreshQuadratic D q|
    let R := fun q => |signedHigherRemainder D .oneOriginal q q|
    have hF : Integrable F η := integrable_abs_meanMismatch D J
    have hQabs : Integrable Q η := hQ.abs
    have hRabs : Integrable R η := hR.abs
    have hshift : ∀ q ∈ freeSupport D, (varianceMap D q : ℝ) - (q : ℝ) =
        (incidentVariance D / scalarSpeed D) * (expectedSelfOverlap D q - (q : ℝ)) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hsupport, _⟩ := hg
      exact fun q hqs => (hsupport q hqs).2.2
    have hspeed := hg.2.2.1
    have hpoint : ∀ᵐ q ∂η, |singleForkNearDisplacement D q| ≤
        (2 * D.ρ) * F q + Q q + R q + Cs / (D.N : ℝ) := by
      filter_upwards [ae_prescribedOriginal_on_mask hJ hsub] with q hqp
      have h := nearDisplacement_abs_le D q Cs hspeed.ne' (hIdent q hqp.1)
        (hs D K tag hβD.symm hdom q hqp).2 (hshift q hqp.2)
      have hc := mul_le_mul_of_nonneg_right (fieldSpeed_div_scalarSpeed_le hD.2.1 hspeed)
        (abs_nonneg (expectedSelfOverlap D q - (q : ℝ)))
      exact h.trans (by dsimp [F, Q, R]; linarith)
    have hsite : (∫ _ : Level, Cs / (D.N : ℝ) ∂η) ≤ Cs * D.β ^ 2 * B := by
      rw [integral_const, smul_eq_mul]
      calc
        _ ≤ Cs / (D.N : ℝ) := mul_le_of_le_one_left (by positivity) (restrictedFreeMass_le_one D J)
        _ ≤ _ := by simpa only [B, div_eq_mul_inv] using siteBound hCs.le hρ hv
    have hsum : (∫ q, |singleForkNearDisplacement D q| ∂η) ≤
        (∫ q, (2 * D.ρ) * F q + Q q + R q + Cs / (D.N : ℝ) ∂η) := integral_mono_ae hNear.abs
      ((((hF.const_mul (2 * D.ρ)).add hQabs).add hRabs).add (integrable_const _)) hpoint
    have hScaled : Integrable (fun q => (2 * D.ρ) * F q) η := hF.const_mul _
    have hCombined : Integrable (fun q => (2 * D.ρ) * F q + Q q) η := hScaled.add hQabs
    have hCombined' : Integrable (fun q => (2 * D.ρ) * F q + Q q + R q) η :=
      hCombined.add hRabs
    rw [integral_add hCombined' (integrable_const (Cs / (D.N : ℝ))),
      integral_add hCombined hRabs, integral_add hScaled hQabs, integral_const_mul] at hsum
    have hQuadIntegral : (∫ q, Q q ∂η) ≤ Cq * logSize D.N ^ kq * (B + V) := hQbound
    have hRemIntegral : (∫ q, R q ∂η) ≤ Cr * logSize D.N ^ Cr * B := by
      simpa only [B, div_eq_mul_inv] using hRbound
    have hMismatchIntegral : (2 * D.ρ) * (∫ q, F q ∂η) = 2 * E := by dsimp [E, F]; ring
    rw [hMismatchIntegral] at hsum
    have hKq : logSize D.N ^ kq ≤ L := Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
    have hKr : logSize D.N ^ Cr ≤ L := Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
    have hBV : B + V ≤ B + V + E := le_add_of_nonneg_right hE
    have hBE : B ≤ B + V + E := (le_add_of_nonneg_right hV).trans hBV
    have hEB : E ≤ B + V + E := by linarith
    calc
      _ ≤ 2 * E + Cq * logSize D.N ^ kq * (B + V) +
          Cr * logSize D.N ^ Cr * B + Cs * D.β ^ 2 * B := by
        linarith only [hsum, hQuadIntegral, hRemIntegral, hsite]
      _ ≤ 2 * L * (B + V + E) + Cq * L * (B + V + E) +
          Cr * L * (B + V + E) + Cs * D.β ^ 2 * L * (B + V + E) := by
        have h0 : 2 * E ≤ 2 * L * (B + V + E) := by
          have hm := mul_le_mul hL hEB hE (zero_le_one.trans hL)
          simpa only [one_mul, mul_assoc] using
            mul_le_mul_of_nonneg_left hm (by norm_num : 0 ≤ (2 : ℝ))
        have h1 : Cq * logSize D.N ^ kq * (B + V) ≤ Cq * L * (B + V + E) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKq hCq.le) hBV (add_nonneg hB hV)
            (mul_nonneg hCq.le (zero_le_one.trans hL))
        have h2 : Cr * logSize D.N ^ Cr * B ≤ Cr * L * (B + V + E) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKr hCr.le) hBE hB
            (mul_nonneg hCr.le (zero_le_one.trans hL))
        have h3 : Cs * D.β ^ 2 * B ≤ Cs * D.β ^ 2 * L * (B + V + E) := by
          have hm := mul_le_mul hL hBE hB (zero_le_one.trans hL)
          simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ Cs * D.β ^ 2)
        linarith only [h0, h1, h2, h3]
      _ = _ := by dsimp only [C]; rw [hβD]; ring
  · have hEmpty : J = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun q hqJ => hv (hsub hqJ).1.1)
    have h0 : (∫ q, |singleForkNearDisplacement D q| ∂η) = 0 := by simp [η, hEmpty]
    rw [h0]
    exact mul_nonneg (mul_nonneg (by dsimp [C]; positivity) (zero_le_one.trans hL))
      (add_nonneg (add_nonneg hB hV) hE)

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

public theorem singleForkMaskedQuadraticPrice_of_parts
    (hclock : VarianceMapTransportStatement) (htags : TaggedCumulantRestrictedTransportStatement)
    (hfactor : SingleForkTwiceTaggedPhysicalFactorStatement)
    (hother : SingleForkMixedThermalQuadraticPriceStatement) :
    SingleForkMaskedQuadraticPriceStatement := by
  intro β hβ
  obtain ⟨C, k, hC, hk, N₀, hprice⟩ := hother β hβ
  refine ⟨C + 1, k, by linarith, hk, N₀, ?_⟩
  intro D K tag hβD hN htag hD j b J hb hJ hsub hcurv
  let η := (freeMeasure D).restrict J
  let T := singleForkTaggedPrefixQuadratic D
  let R := singleForkNearPhysicalRemainder D
  let Q := singleForkNearQuadratic D
  let χ := singleForkPrefixVariance D
  let V := integratedVariance D η
  let B := (clockMass D.N D.β D.ρ * bandValue D.s j)⁻¹
  let L := logSize D.N ^ k
  obtain ⟨hFactor, hMeas⟩ := hfactor D K tag htag hD
  have hTMeas : AEStronglyMeasurable T η :=
    hMeas.mono_measure (Measure.restrict_mono (fun _ h => (hsub h).2) le_rfl)
  obtain ⟨hR, hRbound⟩ := hprice D K tag hβD hN htag hD j J hJ hsub
  have hχ : Integrable χ η := singleForkPrefixVariance_integrable D J
  have hχ₀ : ∀ q, 0 ≤ χ q := singleForkPrefixVariance_nonneg D
  have hV : 0 ≤ V := integral_nonneg hχ₀
  have hTV : ∀ᵐ q ∂η, |T q| ≤ (b / 2) * χ q := by
    filter_upwards [ae_prescribedOriginal_on_mask hJ hsub, hcurv] with q hq hbc
    by_cases hA : Nonempty (singleForkAppendsChoice D q)
    · have hScalar := twiceTaggedScalar_abs_le htags hD htag (sectionFiveClock hclock hD htag)
        hq (Classical.choice hA) hbc
      change |singleForkTaggedPrefixQuadratic D q| ≤ (b / 2) * χ q
      rw [singleForkTaggedPrefixQuadratic, dite_eq_left hA, hFactor q hq hA, abs_mul, abs_of_nonneg (hχ₀ q)]
      exact mul_le_mul_of_nonneg_right hScalar (hχ₀ q)
    · simp only [T, singleForkTaggedPrefixQuadratic, dite_eq_right hA, abs_zero]
      exact mul_nonneg (div_nonneg hb (by norm_num)) (hχ₀ q)
  have hScaled : Integrable (fun q => (b / 2) * χ q) η := hχ.const_mul _
  have hT : Integrable T η := hScaled.mono' hTMeas (hTV.mono fun q hq => by simpa using hq)
  have hQeq : Q = fun q => T q + R q := by
    funext q
    dsimp only [Q, T, R, singleForkNearPhysicalRemainder]
    ring
  have hQ : Integrable Q η := hQeq.symm ▸ hT.add hR
  refine ⟨hQ, ?_⟩
  have hTaggedBound : (∫ q, |T q| ∂η) ≤ (b / 2) * V := by
    change (∫ q, |T q| ∂η) ≤ (b / 2) * ∫ q, χ q ∂η
    rw [← integral_const_mul]
    exact integral_mono_ae hT.abs hScaled hTV
  have hSplit : (∫ q, |Q q| ∂η) ≤ (∫ q, |T q| ∂η) + ∫ q, |R q| ∂η := by
    rw [← integral_add hT.abs hR.abs]
    apply integral_mono_ae hQ.abs (hT.abs.add hR.abs)
    exact Eventually.of_forall fun q => by rw [hQeq]; exact abs_add_le _ _
  have hL : 1 ≤ L := Real.one_le_rpow (logSize_ge_one D.N) hk
  have hB : 0 ≤ B := by
    have hfloor := D.floorRange.1
    have hbeta := D.positiveBeta
    have hρ := D.timeRange.1
    dsimp [B, clockMass, fieldSpeed, bandValue]
    positivity
  have hbV : 0 ≤ b * V := mul_nonneg hb hV
  have hsum : 0 ≤ B + b * V := add_nonneg hB hbV
  have htaggedPrice : (b / 2) * V ≤ L * (B + b * V) := by
    calc
      _ ≤ b * V := by nlinarith only [hbV]
      _ ≤ B + b * V := le_add_of_nonneg_left hB
      _ ≤ _ := le_mul_of_one_le_left hsum hL
  have hrestPrice : C * L * B ≤ C * L * (B + b * V) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hbV) (mul_nonneg hC.le (zero_le_one.trans hL))
  change (∫ q, |Q q| ∂η) ≤ (C + 1) * L * (B + b * V)
  calc
    _ ≤ (∫ q, |T q| ∂η) + ∫ q, |R q| ∂η := hSplit
    _ ≤ (b / 2) * V + C * L * B := add_le_add hTaggedBound hRbound
    _ ≤ L * (B + b * V) + C * L * (B + b * V) := add_le_add htaggedPrice hrestPrice
    _ = _ := by ring

public theorem singleForkStationarityNearCurvaturePriceV2_of_deps
    (hprimitive : SingleForkStationaritySingleSourcePrimitiveStatement)
    (hresponse : SingleForkResponseStatement) (hrem : SingleForkRemainderStatement)
    (hclock : VarianceMapTransportStatement) (htags : TaggedCumulantRestrictedTransportStatement)
    (hfactor : SingleForkTwiceTaggedPhysicalFactorStatement)
    (hother : SingleForkMixedThermalQuadraticPriceStatement) :
    SingleForkStationarityNearCurvaturePriceStatement :=
  singleForkStationarityNearCurvaturePrice_of_maskedQuadratic hprimitive hresponse hrem hclock
    (singleForkMaskedQuadraticPrice_of_parts hclock htags hfactor hother)

public theorem singleForkMomentTrial_of_penalizedSlope (slope : PenalizedSlopeSupportSlopeStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (htag : tag ≠ .ordinary)
    (trial : SectionFive D K tag) : MomentTrial D := by
  rcases trial with ⟨hβ, hN, htrial⟩
  cases tag with
  | ordinary => exact (htag rfl).elim
  | hard =>
    obtain ⟨μ, hμ⟩ := htrial.2.2
    have hP := hμ.2.2
    exact ⟨hN, hβ, hP.1, (slope D (hardCenter (atProfile D μ)) hP).2⟩
  | middle =>
    obtain ⟨_, μ, _, hP⟩ := htrial.2.2
    exact ⟨hN, hβ, hP.1, (slope D (middleCenter (atProfile D μ)) hP).2⟩

end SKUpper
