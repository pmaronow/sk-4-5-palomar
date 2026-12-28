module
public import SKUpper.Route.MixedExteriorIntegrability

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route
open Marked.NativeSchedule (SingleForkExterior selectedChoices selectedGeometry)

def selectedSingleForkMixedPartExterior {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (hD : SectionFive D K tag) (part : SingleForkMixedPartV4) (q : Level) : ℝ :=
  if hq : q ∈ physicalInterior then
    let domain : sourceTestDomain D K tag := ⟨hD.1,hD.2.1,hD⟩
    let choices := selectedChoices K tag domain
    let g := selectedGeometry K tag domain
    sourcePrefactor D false * ScheduledMoveRows.nativeValue (Marked.NativeSchedule.singleForkAppends choices g)
      (singleForkScheduledMixedReadout choices g part) (⟨q,hq⟩ : SingleForkExterior)
  else 0

theorem selectedSingleForkMixedPartExterior_eq_realized {D : Trial}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (K : Constants D.β) (tag : TrialClass) (hD : SectionFive D K tag)
    (S : SingleForkRealizedSourceV4 D) (part : SingleForkMixedPartV4)
    {q : Level} (hq : q ∈ physicalInterior) :
    selectedSingleForkMixedPartExterior K tag hD part q = S.mixedPart part q := by
  unfold selectedSingleForkMixedPartExterior
  rw [dite_eq_left hq]
  exact singleForkScheduledMixed_eq_realized clock mass S _ _ part ⟨q,hq⟩

theorem integral_selectedSingleForkMixedPartExterior_eq_realized {D : Trial}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (K : Constants D.β) (tag : TrialClass) (hD : SectionFive D K tag)
    (S : SingleForkRealizedSourceV4 D) (part : SingleForkMixedPartV4)
    (J : Set Level) (hJ : MeasurableSet J) (hInterior : J ⊆ physicalInterior) (a : Level → ℝ) :
    (∫ q, a q * selectedSingleForkMixedPartExterior K tag hD part q ∂(freeMeasure D).restrict J) =
      ∫ q, a q * S.mixedPart part q ∂(freeMeasure D).restrict J := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := freeMeasure D) hJ] with q hq
  rw [selectedSingleForkMixedPartExterior_eq_realized clock mass K tag hD S part (hInterior hq)]

def SingleForkMixedPartScheduledPriceV1 (part : SingleForkMixedPartV4) : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → ∀ hD : SectionFive D K tag,
      ∀ (j : ℕ) (J : Set Level), MeasurableSet J → J ⊆ cdfBand D j ∩ physicalInterior →
        ∀ a : Level → ℝ, Measurable a → (∀ q, |a q| ≤ 1) →
          (∫ q, a q * selectedSingleForkMixedPartExterior K tag hD part q ∂(freeMeasure D).restrict J) ≤
            C * logSize D.N ^ k / clockMass D.N D.β D.ρ

def SingleForkMixedPrefixesScheduledPriceV1Statement : Prop :=
  SingleForkMixedPartScheduledPriceV1 .bothPrefixes

def SingleForkMixedOneThermalScheduledPriceV1Statement : Prop :=
  SingleForkMixedPartScheduledPriceV1 .oneThermal

def SingleForkMixedTwoThermalsScheduledPriceV1Statement : Prop :=
  SingleForkMixedPartScheduledPriceV1 .bothThermal

theorem singleForkMixedPartSignedEstimate_of_scheduled (part : SingleForkMixedPartV4)
    (scheduled : SingleForkMixedPartScheduledPriceV1 part) : SingleForkMixedPartSignedBandEstimate part := by
  intro β hβ
  obtain ⟨C,k,hC,hk,N₀,hEstimate⟩ := scheduled β hβ
  refine ⟨C,k,hC,hk,N₀,?_⟩
  intro D K tag hβD hN htag hD S j J hJ hBand a ha hb
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact Marked.trialVarianceTransportV4 D K .hard hD
    | middle => exact Marked.trialVarianceTransportV4 D K .middle hD
  rw [← integral_selectedSingleForkMixedPartExterior_eq_realized clock mass K tag hD S part J hJ
    (fun _ hq => (hBand hq).2) a]
  exact hEstimate D K tag hβD hN htag hD j J hJ hBand a ha hb

theorem singleForkMixedPartBandPrice_of_scheduled (part : SingleForkMixedPartV4)
    (scheduled : SingleForkMixedPartScheduledPriceV1 part) : SingleForkMixedPartBandPriceV4 part :=
  singleForkMixedPartBandPrice_of_signedEstimate part
    (singleForkMixedPartSignedEstimate_of_scheduled part scheduled)

set_option maxHeartbeats 650000 in

theorem singleForkMixedPrice_of_scheduledBandEstimates
    (prefixes : SingleForkMixedPrefixesScheduledPriceV1Statement)
    (oneThermal : SingleForkMixedOneThermalScheduledPriceV1Statement)
    (twoThermals : SingleForkMixedTwoThermalsScheduledPriceV1Statement) :
    SingleForkMixedPriceV4Statement :=
  singleForkMixedPriceV4_of_parts singleForkMixedRankedSections_fromNativeRows
    (singleForkMixedPartBandPrice_of_scheduled .bothPrefixes prefixes)
    (singleForkMixedPartBandPrice_of_scheduled .oneThermal oneThermal)
    (singleForkMixedPartBandPrice_of_scheduled .bothThermal twoThermals)

end SKUpper.Route
