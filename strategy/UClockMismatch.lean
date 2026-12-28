module
public import UActualNearMean

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical

namespace SKSharp
noncomputable section

def nearClockMismatch (D : Trial) (q : Level) : ℝ :=
  (fieldSpeed D.β D.ρ/scalarSpeed D)*(expectedSelfOverlap D q-(q:ℝ))

theorem nearClockMismatch_measurable (D : Trial) : Measurable (nearClockMismatch D) :=
  measurable_const.mul ((QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)).measurable.sub measurable_subtype_coe)

theorem scalarDisplacement_corrected_price (D : Trial) (clock : VarianceClockGeometry D)
    (J : Set Level) (hJ : MeasurableSet J) (hInterior : J ⊆ physicalInterior)
    {Csite : ℝ} (hCsite : 0 ≤ Csite)
    (hExpansion : ∀ q, prescribedOriginal D q →
      ∃ site : ℝ, |site| ≤ Csite / (D.N:ℝ) ∧
        expectedSelfOverlap D q - imageGamma D (varianceMap D q) =
          quadraticCorner D .oneOriginal q q + signedHigherRemainder D .oneOriginal q q + site)
    (P : Level → ℝ) (hP : Measurable P)
    (hQ : Integrable (fun q => quadraticCorner D .oneOriginal q q + P (varianceMap D q))
      ((freeMeasure D).restrict J))
    (hR : Integrable (fun q => signedHigherRemainder D .oneOriginal q q) ((freeMeasure D).restrict J)) :
    let η := (freeMeasure D).restrict J
    let f := fun q => scalarDisplacement D (varianceMap D q)-P (varianceMap D q)-nearClockMismatch D q
    Integrable f η ∧
      (∫ q, |f q| ∂η) ≤
        (∫ q, |quadraticCorner D .oneOriginal q q + P (varianceMap D q)| ∂η) +
        (∫ q, |signedHigherRemainder D .oneOriginal q q| ∂η) + Csite/(D.N:ℝ) := by
  let η := (freeMeasure D).restrict J
  let f := fun q => scalarDisplacement D (varianceMap D q)-P (varianceMap D q)-nearClockMismatch D q
  let Q := fun q => quadraticCorner D .oneOriginal q q + P (varianceMap D q)
  let R := fun q => signedHigherRemainder D .oneOriginal q q
  let S := Csite/(D.N:ℝ)
  have hD : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := by unfold η; infer_instance
  obtain ⟨_,_,hSpeed,⟨e,he⟩,_,_,_,_,_,_,hSupport,_⟩ := clock
  have hMap : Continuous (varianceMap D) := (funext he) ▸ e.continuous
  have hΓ : Continuous (fun q : Level => imageGamma D q) := by
    apply continuousOn_iff_continuous_domRestrict.1
    intro p hp
    exact (HexagonPaper.scalar_variance_Gamma_hasDerivWithinAt _ hSpeed _ _ hp).continuousWithinAt
  have hm : Measurable f := (((hΓ.comp hMap).measurable.sub
    (measurable_subtype_coe.comp hMap.measurable)).sub (hP.comp hMap.measurable)).sub
      (nearClockMismatch_measurable D)
  have hSupp : ∀ᵐ q ∂η, q ∈ freeSupport D :=
    ae_mono (show η ≤ freeMeasure D from Measure.restrict_le_self) Measure.support_mem_ae
  have hPoint : ∀ᵐ q ∂η, |f q| ≤ |Q q|+|R q|+S := by
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) hJ,hSupp] with q hq hs
    obtain ⟨site,hsite,heq⟩ := hExpansion q ⟨hInterior hq,hs⟩
    have hEqMap := (hSupport q hs).2.2
    have hRatioSum : fieldSpeed D.β D.ρ/scalarSpeed D + incidentVariance D/scalarSpeed D = 1 := by
      rw [← add_div]
      exact div_self hSpeed.ne'
    have hSplit : f q = -(Q q+R q+site) := by
      have hMul := congrArg (fun x : ℝ => x*(expectedSelfOverlap D q-(q:ℝ))) hRatioSum
      simp only [add_mul,one_mul] at hMul
      unfold f Q R scalarDisplacement nearClockMismatch
      linarith only [heq,hEqMap,hMul]
    rw [hSplit,abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hsite)
  have hg : Integrable (fun q => |Q q|+|R q|+S) η :=
    (hQ.abs.add hR.abs).add (integrable_const S)
  have hi := hg.mono' hm.aestronglyMeasurable
    (hPoint.mono fun q h => by simpa only [Real.norm_eq_abs] using h)
  have hMass : η.real univ ≤ 1 := by
    have hTot : freeMeasure D univ ≤ 1 := by
      rw [freeMeasure,QuantitativeFollowup.parisiFreeMeasure_univ,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ D.floorRange.1.le)
    rw [measureReal_def,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((Measure.restrict_le_self (s := J)
      (μ := freeMeasure D) univ).trans hTot)
  refine ⟨hi,(integral_mono_ae hi.abs hg hPoint).trans ?_⟩
  change (∫ q, |Q q|+|R q|+S ∂η) ≤ _
  have h₁ := integral_add (hQ.abs.add hR.abs) (integrable_const S)
  have h₂ := integral_add hQ.abs hR.abs
  simp only [Pi.add_apply] at h₁ h₂
  rw [h₁,h₂,integral_const,smul_eq_mul]
  exact add_le_add_right (mul_le_of_le_one_left (div_nonneg hCsite hD.le) hMass) _

theorem nearClockMismatch_abs_le {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (q : Level) : |nearClockMismatch D q| ≤ (2*D.ρ)*|expectedSelfOverlap D q-(q:ℝ)| := by
  have hD : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hN' : (2:ℝ) ≤ D.N := by exact_mod_cast hN
  have hSpeedLower : D.β^2/2 ≤ scalarSpeed D := by
    have hImp : (1/2:ℝ) ≤ ((D.N:ℝ)-1)/D.N := (le_div_iff₀ hD).2 (by linarith only [hN'])
    have hi := mul_le_mul_of_nonneg_left hImp
      (mul_nonneg (sq_nonneg D.β) (sub_nonneg.mpr D.timeRange.2))
    have hi' : D.β^2 * (1-D.ρ) * (1/2) ≤ incidentVariance D := by
      simpa only [incidentVariance,oldTime,mul_div_assoc] using hi
    unfold scalarSpeed fieldSpeed
    nlinarith only [hi',mul_nonneg (sq_nonneg D.β) D.timeRange.1]
  have hField : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) clock.1.1.le
  have hSpeed := clock.2.2.1
  have hRatio : fieldSpeed D.β D.ρ / scalarSpeed D ≤ 2*D.ρ := by
    apply (div_le_iff₀ hSpeed).2
    calc
      _ = (2*D.ρ)*(D.β^2/2) := by unfold fieldSpeed; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSpeedLower (mul_nonneg (by norm_num) clock.1.1.le)
  unfold nearClockMismatch
  rw [abs_mul,abs_of_nonneg (div_nonneg hField hSpeed.le)]
  exact mul_le_mul_of_nonneg_right hRatio (abs_nonneg _)

theorem actualNearMean_correctedPrice {D : Trial}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (B : SingleForkRestoredBindingV4 D) (hScalar : ActualTaggedScalarOn D)
    {J : Set Level} (hJ : MeasurableSet J) (hInt : J ⊆ physicalInterior)
    {b Csite : ℝ} (hb : 0 ≤ b) (hCsite : 0 ≤ Csite) (P : Level → ℝ) (hP : Measurable P)
    (hRead : ∀ q ∈ physicalInterior, P (varianceMap D q) = -B.source.bothFresh q)
    (hCurv : ∀ᵐ q ∂(freeMeasure D).restrict J, |rightCurvature D (varianceMap D q)| ≤ b)
    (hResponse : ∀ q : Level, prescribedOriginal D q → ∃ site : ℝ, |site| ≤ Csite/(D.N:ℝ) ∧
      expectedSelfOverlap D q-imageGamma D (varianceMap D q) =
        quadraticCorner D .oneOriginal q q + signedHigherRemainder D .oneOriginal q q + site)
    (hMix : Integrable B.source.mixed ((freeMeasure D).restrict J))
    (hThermal : Integrable (fun q => B.source.bothOriginal q-B.source.taggedPrefix q)
      ((freeMeasure D).restrict J))
    (hRem : Integrable (fun q => signedHigherRemainder D .oneOriginal q q)
      ((freeMeasure D).restrict J)) :
    let η := (freeMeasure D).restrict J
    let F := fun q => scalarDisplacement D (varianceMap D q)-P (varianceMap D q)-nearClockMismatch D q
    Integrable F η ∧
      (∫ q, |F q| ∂η) ≤
        (b/2)*integratedVariance D η + (∫ q, |B.source.mixed q| ∂η) +
        (∫ q, |B.source.bothOriginal q-B.source.taggedPrefix q| ∂η) +
        (∫ q, |signedHigherRemainder D .oneOriginal q q| ∂η) +
        Csite/(D.N:ℝ) := by
  let η := (freeMeasure D).restrict J
  let Q := fun q => quadraticCorner D .oneOriginal q q + P (varianceMap D q)
  let R := fun q => signedHigherRemainder D .oneOriginal q q
  let T := singleForkTaggedPrefixQuadratic D
  let A := B.source.mixed
  let H := fun q => B.source.bothOriginal q-B.source.taggedPrefix q
  obtain ⟨hT,hTPrice⟩ := actualTaggedPrefix_price clock mass hScalar hJ hInt hb hCurv
  have hSub : η ≤ (freeMeasure D).restrict physicalInterior := Measure.restrict_mono hInt le_rfl
  have heq : Q =ᵐ[η] fun q => T q+A q+H q := by
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) hJ,ae_mono hSub B.full,
      ae_mono hSub B.prefixAgreement] with q hq hFull hPrefix
    change quadraticCorner D .oneOriginal q q+P (varianceMap D q) =
      singleForkTaggedPrefixQuadratic D q+B.source.mixed q+(B.source.bothOriginal q-B.source.taggedPrefix q)
    rw [hRead q (hInt hq),show quadraticCorner D .oneOriginal q q = B.source.full q from hFull.symm,
      ← hPrefix,SingleForkRealizedSourceV4.mixed]
    ring
  have hQ : Integrable Q η := ((hT.add hMix).add hThermal).congr heq.symm
  obtain ⟨hf,hPrice⟩ := scalarDisplacement_corrected_price D clock J hJ hInt hCsite hResponse P hP hQ hRem
  refine ⟨hf,hPrice.trans ?_⟩
  have hQPrice : (∫ q, |Q q| ∂η) ≤ (∫ q, |T q| ∂η)+(∫ q, |A q| ∂η)+(∫ q, |H q| ∂η) := by
    have hg := (hT.abs.add hMix.abs).add hThermal.abs
    have hi := integral_mono_ae hQ.abs hg (heq.mono fun q hh => by
      change |Q q| ≤ |T q|+|A q|+|H q|
      rw [hh]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _))
    have he₁ := integral_add (hT.abs.add hMix.abs) hThermal.abs
    have he₂ := integral_add hT.abs hMix.abs
    simp only [Pi.add_apply] at hi he₁ he₂
    rwa [he₁,he₂] at hi
  linarith only [hQPrice,hTPrice]

end
end SKSharp
