module
public import SKUpper.Assemblies.III.ReservedPrivateForkChargeV6
public import SKUpper.Assemblies.Infrastructure.PrivateForkOriginalPrefixPair

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory

namespace SKUpper.PrivateForkGeometry

structure PrivateForkScalarRowOnV6 (D : Trial) : Prop where
  admissible : AdmissibleRow (responseScalarRow D)
  monotone : Monotone (varianceMap D)
  zero : varianceMap D 0 = 0
  one : varianceMap D 1 = 1

theorem privateForkScalarRowOnV6_of_variance
    (clock : VarianceMapTransportStatement) {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : SectionFive D K tag) : PrivateForkScalarRowOnV6 D := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hs : 0 ≤ scalarSpeed D := by
    unfold scalarSpeed incidentVariance fieldSpeed oldTime
    exact add_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1)
      (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2))
        (sub_nonneg.mpr hN)) (Nat.cast_nonneg _))
  have admissible (mass : imageProfile D ∈ QuantitativePaper.scalarFloor D.s) :
      AdmissibleRow (responseScalarRow D) := by
    refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, mass, fun _ => le_rfl,
      fun _ => ?_⟩
    have hL : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
    refine ⟨by simp [responseScalarRow], fun _ _ h => mul_le_mul_of_nonneg_left h hs, ?_⟩
    exact ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp hL⟩
  have from_clock (h : VarianceClockGeometry D ∧ VarianceClockMassTransport D) :
      PrivateForkScalarRowOnV6 D :=
    ⟨admissible h.2.2.1, h.1.2.2.2.2.1.monotone, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1⟩
  cases tag with
  | ordinary =>
    have h := clock D K .ordinary dom
    have hp : imageProfile D = D.profile.val := by
      apply ProbabilityMeasure.toMeasure_injective
      change (D.profile.val : Measure Level).map (varianceMap D) = (D.profile.val : Measure Level)
      rw [h, Measure.map_id]
    exact ⟨admissible (hp.symm ▸ D.profile.property),
      by simpa only [h] using (monotone_id : Monotone (id : Level → Level)),
      by rw [h]; rfl, by rw [h]; rfl⟩
  | hard => exact from_clock (clock D K .hard dom)
  | middle => exact from_clock (clock D K .middle dom)

def LegacyPrivateForkUnsignedSectionsV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
    (π : Measure (Level × Level)) (C G : ℝ), ReservedExteriorDomainV2 D K tag i π C G →
    ∀ᵐ z ∂π, z.2 < z.1 → ∀ h : Nonempty (protectedAppendsChoice D z.1 z.2),
      PrivateForkUnsignedSectionsOnV6 (Classical.choice h).val

theorem legacyPrivateForkUnsignedChargeV6_of_sections (clock : VarianceMapTransportStatement)
    (sections : LegacyPrivateForkUnsignedSectionsV6Statement) :
    LegacyPrivateForkUnsignedChargeV6Statement := by
  intro D K tag i π C G domain
  let scalar := privateForkScalarRowOnV6_of_variance clock domain.1
  filter_upwards [sections D K tag i π C G domain] with z hz
  intro hqp h
  exact privateForkUnsignedChargeOnV6_of_sections (Classical.choice h).val
    scalar.admissible scalar.monotone scalar.zero scalar.one (hz hqp h)

theorem reservedPrivateForkNativePayoffV6_of_sections
    (clock : VarianceMapTransportStatement) (jointSpin : JointSpinVersionStatement)
    (sections : LegacyPrivateForkUnsignedSectionsV6Statement) :
    ReservedPrivateForkNativePayoffStatement :=
  reservedPrivateForkNativePayoffV6_of_parts addressRankMeasureLaw jointSpin
    privateForkOriginalPrefixPairV6 (legacyPrivateForkUnsignedChargeV6_of_sections clock sections)

theorem selectedPrivateForkPacketPriceV6_of_sections
    (clock : VarianceMapTransportStatement) (jointSpin : JointSpinVersionStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    (hρ : 0 < D.ρ) {p q : Level} (hqp : q < p) (A : protectedAppendsChoice D p q)
    {a : ℝ} (ha : signedMesh D ≤ a) (sections : PrivateForkUnsignedSectionsOnV6 A.val) :
    |componentClassValueWith D q A.val true 3| ≤ privateForkUnsignedPacketMassV6 A.val *
      (9 * a * thermalMoment D q + 2 * signedMesh D *
        Real.sqrt (thermalMoment D q) * Real.sqrt (reservedOverflowAt D a (p,q))) := by
  let scalar := privateForkScalarRowOnV6_of_variance clock dom.2.2
  exact privateForkPacketPriceV6 addressRankMeasureLaw jointSpin dom hρ A ha
    (privateForkOriginalPrefixPairV6 D K tag dom p q hqp _ A.property.1)
    (privateForkUnsignedChargeOnV6_of_sections A.val
      scalar.admissible scalar.monotone scalar.zero scalar.one sections)

end SKUpper.PrivateForkGeometry
