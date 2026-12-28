module
public import UActualClock
public import SKUpper.Definitions.Local.III.ActiveRow
public import SKUpper.Definitions.Local.III.Stationarity

@[expose] public section

open MeasureTheory Filter Set SKUpper
open scoped ENNReal

namespace SKSharp
noncomputable section

theorem scalarDisplacement_price (D : Trial) (hN : 2 ≤ D.N)
    (hClock : VarianceClockGeometry D)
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
    let f := fun q => scalarDisplacement D (varianceMap D q) - P (varianceMap D q)
    Integrable f η ∧
    (∫ q, |f q| ∂η) ≤
      (∫ q, |quadraticCorner D .oneOriginal q q + P (varianceMap D q)| ∂η) +
      (∫ q, |signedHigherRemainder D .oneOriginal q q| ∂η) +
      Csite / (D.N:ℝ) + (2*D.ρ) * (∫ q, |expectedSelfOverlap D q - (q:ℝ)| ∂η) := by
  let η := (freeMeasure D).restrict J
  let f (q : Level) := scalarDisplacement D (varianceMap D q) - P (varianceMap D q)
  let Q (q : Level) := quadraticCorner D .oneOriginal q q + P (varianceMap D q)
  let R (q : Level) := signedHigherRemainder D .oneOriginal q q
  let E (q : Level) := |expectedSelfOverlap D q - (q:ℝ)|
  let S := Csite / (D.N:ℝ)
  have hρ := hClock.1.1
  let : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let : IsFiniteMeasure η := by unfold η; infer_instance
  have hI : Integrable E η := by
    have hm : Measurable E :=
      ((QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D)).measurable.sub measurable_subtype_coe).abs
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun q => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _),abs_le]
    have h := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
    change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at h
    change -1 ≤ expectedSelfOverlap D q - (q:ℝ) ∧ expectedSelfOverlap D q - (q:ℝ) ≤ 1
    exact ⟨by linarith only [h.1,q.property.2],by linarith only [h.2,q.property.1]⟩
  obtain ⟨_,_,hSpeed,⟨e,he⟩,_,_,_,_,_,_,hSupport,_⟩ := hClock
  have hMap : Continuous (varianceMap D) := (funext he) ▸ e.continuous
  have hΓ : Continuous (fun q : Level => imageGamma D q) := by
    apply continuousOn_iff_continuous_domRestrict.1
    intro p hp
    exact (HexagonPaper.scalar_variance_Gamma_hasDerivWithinAt _ hSpeed _ _ hp).continuousWithinAt
  have hm : Measurable f := ((hΓ.comp hMap).measurable.sub
    (measurable_subtype_coe.comp hMap.measurable)).sub (hP.comp hMap.measurable)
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
  have hField : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) hρ.le
  have hRatio : fieldSpeed D.β D.ρ / scalarSpeed D ≤ 2 * D.ρ := by
    apply (div_le_iff₀ hSpeed).2
    calc
      _ = (2*D.ρ)*(D.β^2/2) := by unfold fieldSpeed; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSpeedLower (by positivity)
  have hSupp : ∀ᵐ q ∂η, q ∈ freeSupport D :=
    ae_mono (show η ≤ freeMeasure D from Measure.restrict_le_self) Measure.support_mem_ae
  have hPoint : ∀ᵐ q ∂η, |f q| ≤ |Q q| + |R q| + S + 2*D.ρ*E q := by
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) hJ, hSupp] with q hq hqs
    obtain ⟨site,hsite,heq⟩ := hExpansion q ⟨hInterior hq,hqs⟩
    have hEqMap := (hSupport q hqs).2.2
    have hRatioSum : fieldSpeed D.β D.ρ / scalarSpeed D + incidentVariance D / scalarSpeed D = 1 := by
      rw [← add_div]
      exact div_self hSpeed.ne'
    have hSplit : f q = fieldSpeed D.β D.ρ / scalarSpeed D * (expectedSelfOverlap D q - (q:ℝ)) -
        Q q - R q - site := by
      have hMul := congrArg (fun x : ℝ => x * (expectedSelfOverlap D q - (q:ℝ))) hRatioSum
      simp only [add_mul,one_mul] at hMul
      unfold f Q R scalarDisplacement
      linarith only [heq,hEqMap,hMul]
    let a := fieldSpeed D.β D.ρ / scalarSpeed D * (expectedSelfOverlap D q - (q:ℝ))
    have ha : |a| ≤ 2*D.ρ*E q := by
      unfold a
      rw [abs_mul,abs_of_nonneg (div_nonneg hField hSpeed.le)]
      exact mul_le_mul_of_nonneg_right hRatio (abs_nonneg _)
    rw [hSplit]
    have h₁ := abs_sub a (Q q)
    have h₂ := abs_sub (a-Q q) (R q)
    have h₃ := abs_sub (a-Q q-R q) site
    change |a-Q q-R q-site| ≤ _
    linarith only [h₁,h₂,h₃,ha,hsite]
  have hg : Integrable (fun q => |Q q| + |R q| + S + 2*D.ρ*E q) η :=
    ((hQ.abs.add hR.abs).add (integrable_const _)).add (hI.const_mul _)
  have hi := hg.mono' hm.aestronglyMeasurable
    (hPoint.mono fun q h => by simpa only [Real.norm_eq_abs] using h)
  refine ⟨hi,?_⟩
  have hμ : η.real univ ≤ 1 := by
    have hTot : freeMeasure D univ ≤ 1 := by
      rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ D.floorRange.1.le)
    rw [measureReal_def,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((Measure.restrict_le_self (s := J) (μ := freeMeasure D) univ).trans hTot)
  calc
    _ ≤ ∫ q, |Q q| + |R q| + S + 2*D.ρ*E q ∂η := integral_mono_ae hi.abs hg hPoint
    _ = (∫ q, |Q q| ∂η) + (∫ q, |R q| ∂η) + η.real univ * S + (2*D.ρ)*(∫ q, E q ∂η) := by
      have hQa : Integrable (fun q => |Q q|) η := hQ.abs
      have hRa : Integrable (fun q => |R q|) η := hR.abs
      have hEa : Integrable (fun q => (2*D.ρ)*E q) η := hI.const_mul _
      have h₁ := integral_add ((hQa.add hRa).add (integrable_const S)) hEa
      have h₂ := integral_add (hQa.add hRa) (integrable_const S)
      have h₃ := integral_add hQa hRa
      simp only [Pi.add_apply] at h₁ h₂ h₃
      rw [h₁,h₂,h₃,integral_const,smul_eq_mul,integral_const_mul]
    _ ≤ _ := by
      change _ ≤ (∫ q, |Q q| ∂η) + (∫ q, |R q| ∂η) + S + (2*D.ρ)*(∫ q, E q ∂η)
      have hS : 0 ≤ S := div_nonneg hCsite hD.le
      linarith only [mul_le_of_le_one_left hS hμ]

end
end SKSharp
