module
public import UActualNearThermal
public import UStationarityReceiver
import all SKUpper.Assemblies.III.SingleForkFarShellV2
import all SKUpper.Assemblies.III.SingleForkNearCurvatureV2
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory Filter SKUpper
open scoped ENNReal Classical

namespace SKSharp
noncomputable section

open private integrable_abs_meanMismatch fieldSpeed_div_scalarSpeed_le
  from SKUpper.Assemblies.III.SingleForkNearCurvatureV2
open private integrable_farDisplacement from SKUpper.Assemblies.III.SingleForkFarShellV2

def ActualTaggedScalarOn (D : Trial) : Prop :=
  ∀ q : Level, prescribedOriginal D q → ∀ A : singleForkAppendsChoice D q,
    restrictedCumulantSum D A.val 0 1 q q =
      4*rightCurvature D (varianceMap D q)/scalarSpeed D^2

theorem actualTaggedPrefix_price {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (hScalar : ActualTaggedScalarOn D)
    {J : Set Level} (hJ : MeasurableSet J) (hInt : J ⊆ physicalInterior) {b : ℝ} (hb : 0 ≤ b)
    (hCurv : ∀ᵐ q ∂(freeMeasure D).restrict J, |rightCurvature D (varianceMap D q)| ≤ b) :
    let η := (freeMeasure D).restrict J
    Integrable (singleForkTaggedPrefixQuadratic D) η ∧
      (∫ q, |singleForkTaggedPrefixQuadratic D q| ∂η) ≤ (b/2)*integratedVariance D η := by
  let η := (freeMeasure D).restrict J
  have hSub : η ≤ (freeMeasure D).restrict physicalInterior := Measure.restrict_mono hInt le_rfl
  have hMeas := (actualTaggedPrefix_measurable clock mass).mono_measure hSub
  have hV : Integrable (singleForkPrefixVariance D) η :=
    (physicalTraceDecompositionV3 D clock.1.1).varianceIntegrable.restrict
  have hA : ∀ᵐ q ∂η, |singleForkTaggedPrefixQuadratic D q| ≤ (b/2)*singleForkPrefixVariance D q := by
    have hSupport := ae_mono (show η ≤ freeMeasure D from Measure.restrict_le_self) Measure.support_mem_ae
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) hJ,hSupport,hCurv] with q hq hs hc
    have hχ : 0 ≤ singleForkPrefixVariance D q := integral_nonneg fun _ => sq_nonneg _
    by_cases h : Nonempty (singleForkAppendsChoice D q)
    · let A := Classical.choice h
      have hq' : prescribedOriginal D q := ⟨hInt hq,hs⟩
      rw [singleForkTaggedPrefixQuadratic,dite_eq_left h,actualTaggedPrefix_factor clock hq' A,
        hScalar q hq' A,abs_mul,abs_of_nonneg hχ]
      apply mul_le_mul_of_nonneg_right _ hχ
      have hCoeff : sourcePrefactor D false*(4*rightCurvature D (varianceMap D q)/scalarSpeed D^2) =
          (incidentVariance D/scalarSpeed D)^2*(rightCurvature D (varianceMap D q)/2) := by
        simp [sourcePrefactor,div_pow]
        ring
      rw [hCoeff,abs_mul,abs_of_nonneg (sq_nonneg _),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hs' := clock.2.2.1
      have hField : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
      have hk : incidentVariance D/scalarSpeed D ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg clock.2.1.le hs'.le, (div_le_one₀ hs').2 (le_add_of_nonneg_left hField)⟩
      exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) (by norm_num))
        (pow_le_one₀ hk.1 hk.2)).trans (div_le_div_of_nonneg_right hc (by norm_num))
    · rw [singleForkTaggedPrefixQuadratic,dite_eq_right h,abs_zero]
      exact mul_nonneg (div_nonneg hb (by norm_num)) hχ
  have hScaled : Integrable (fun q => (b/2)*singleForkPrefixVariance D q) η := hV.const_mul _
  have hTag := hScaled.mono' hMeas (hA.mono fun q hq => by simpa only [Real.norm_eq_abs] using hq)
  refine ⟨hTag,?_⟩
  change (∫ q, |singleForkTaggedPrefixQuadratic D q| ∂η) ≤ (b/2)*(∫ q, singleForkPrefixVariance D q ∂η)
  rw [← integral_const_mul]
  exact integral_mono_ae hTag.abs hScaled hA

theorem actualNearMean_price {D : Trial} (hN : 2 ≤ D.N)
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
    let F := fun q => scalarDisplacement D (varianceMap D q)-P (varianceMap D q)
    Integrable F η ∧
      (∫ q, |F q| ∂η) ≤
        (b/2)*integratedVariance D η + (∫ q, |B.source.mixed q| ∂η) +
        (∫ q, |B.source.bothOriginal q-B.source.taggedPrefix q| ∂η) +
        (∫ q, |signedHigherRemainder D .oneOriginal q q| ∂η) +
        Csite/(D.N:ℝ) + (2*D.ρ)*(∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η) := by
  let η := (freeMeasure D).restrict J
  let F := fun q => scalarDisplacement D (varianceMap D q)-P (varianceMap D q)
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
  obtain ⟨hf,hPrice⟩ := scalarDisplacement_price D hN clock J hJ hInt hCsite hResponse P hP hQ hRem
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
