module
public import SKUpper.Route.MixedExteriorRows
public import SKUpper.Route.MixedRankSections

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route
open Marked.NativeSchedule (SingleForkExterior singleForkFamily selectedChoices selectedGeometry)

theorem measurable_singleForkMixedPart_interior
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (htag : tag ≠ .ordinary)
    (hD : SectionFive D K tag) (S : SingleForkRealizedSourceV4 D) (part : SingleForkMixedPartV4) :
    Measurable (fun q : SingleForkExterior => S.mixedPart part q.val) := by
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact Marked.trialVarianceTransportV4 D K .hard hD
    | middle => exact Marked.trialVarianceTransportV4 D K .middle hD
  let domain : sourceTestDomain D K tag := ⟨hD.1,hD.2.1,hD⟩
  let choices := selectedChoices K tag domain
  let g := selectedGeometry K tag domain
  let f := singleForkScheduledMixedReadout choices g part
  have he : (fun q : SingleForkExterior => S.mixedPart part q.val) =
      fun q => sourcePrefactor D false *
        ScheduledMoveRows.nativeValue (Marked.NativeSchedule.singleForkAppends choices g) f q :=
    funext fun q => (singleForkScheduledMixed_eq_realized clock mass S choices g part q).symm
  rw [he]
  exact (singleForkScheduledMixed_support g part clock mass).measurableNative.const_mul _

theorem integrable_singleForkMixedPart_on_interior
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (htag : tag ≠ .ordinary)
    (hD : SectionFive D K tag) (S : SingleForkRealizedSourceV4 D) (part : SingleForkMixedPartV4)
    (J : Set Level) (hJ : MeasurableSet J) (hInterior : J ⊆ physicalInterior) :
    Integrable (S.mixedPart part) ((freeMeasure D).restrict J) := by
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact Marked.trialVarianceTransportV4 D K .hard hD
    | middle => exact Marked.trialVarianceTransportV4 D K .middle hD
  let _ : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  let η := (freeMeasure D).restrict J
  let f (q : Level) : ℝ := if hq : q ∈ physicalInterior then
    (fun x : SingleForkExterior => S.mixedPart part x.val) ⟨q,hq⟩
    else 0
  have hI : MeasurableSet physicalInterior :=
    measurable_subtype_coe (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
  have hF : Measurable f := by
    apply measurable_of_restrict_of_restrict_compl hI
    · change Measurable (fun q : SingleForkExterior => f q.val)
      have hi (q : SingleForkExterior) : f q.val = S.mixedPart part q.val := by
        have hq : q.val ∈ physicalInterior := q.property
        simp only [f, dite_eq_left hq]
      simp_rw [hi]
      exact measurable_singleForkMixedPart_interior D K tag htag hD S part
    · change Measurable (fun q : (physicalInteriorᶜ : Set Level) => f q.val)
      have ho (q : (physicalInteriorᶜ : Set Level)) : f q.val = 0 := by
        simp only [f, dite_eq_right q.property]
      simp_rw [ho]
      exact measurable_const
  have he : f =ᵐ[η] S.mixedPart part := by
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) hJ] with q hq
    simp only [f, dite_eq_left (hInterior hq)]
  apply Integrable.of_bound (hF.aestronglyMeasurable.congr he)
    (|sourcePrefactor D false| * (21 * (73 * 48)))
  exact .of_forall fun q => (Real.norm_eq_abs _).symm ▸ abs_singleForkRealizedMixedPart_le clock mass S part q

def SingleForkMixedPartSignedBandEstimate (part : SingleForkMixedPartV4) : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (S : SingleForkRealizedSourceV4 D) (j : ℕ) (J : Set Level),
        MeasurableSet J → J ⊆ cdfBand D j ∩ physicalInterior →
        ∀ a : Level → ℝ, Measurable a → (∀ q, |a q| ≤ 1) →
          (∫ q, a q * S.mixedPart part q ∂(freeMeasure D).restrict J) ≤
            C * logSize D.N ^ k / clockMass D.N D.β D.ρ

theorem singleForkMixedPartBandPrice_of_signedEstimate (part : SingleForkMixedPartV4)
    (estimate : SingleForkMixedPartSignedBandEstimate part) : SingleForkMixedPartBandPriceV4 part := by
  intro β hβ
  obtain ⟨C,k,hC,hk,N₀,hEstimate⟩ := estimate β hβ
  refine ⟨C,k,hC,hk,N₀,?_⟩
  intro D K tag hβD hN htag hD S j J hJ hBand
  exact ⟨integrable_singleForkMixedPart_on_interior D K tag htag hD S part J hJ
    (fun q hq => (hBand hq).2), hEstimate D K tag hβD hN htag hD S j J hJ hBand⟩

theorem singleForkMixedPrice_of_signedBandEstimates
    (prefixes : SingleForkMixedPartSignedBandEstimate .bothPrefixes)
    (oneThermal : SingleForkMixedPartSignedBandEstimate .oneThermal)
    (twoThermals : SingleForkMixedPartSignedBandEstimate .bothThermal) :
    SingleForkMixedPriceV4Statement :=
  singleForkMixedPrice_fromNativeRankedSections
    (singleForkMixedPartBandPrice_of_signedEstimate _ prefixes)
    (singleForkMixedPartBandPrice_of_signedEstimate _ oneThermal)
    (singleForkMixedPartBandPrice_of_signedEstimate _ twoThermals)

end SKUpper.Route
