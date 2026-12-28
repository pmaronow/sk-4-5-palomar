module
public import SKUpper.Assemblies.III.RouteSingleForkNativePhysicalPrice
public import SKUpper.Assemblies.III.RouteSingleForkNativeScalarVariation
public import SKUpper.Assemblies.III.RouteSingleForkNativeStrictReceiver
public import SKUpper.Assemblies.III.PhysicalSourceEndpointClosedV3
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace SKUpper.Route
open Marked.NativeSchedule
open private sourcePrefactor_bound from SKUpper.Assemblies.III.SingleForkRawParityV4

private theorem nativeRankPrice_mono {D : Trial} {choices : SourceChoices D} (g : AllGeometry choices)
    (J : Marked.NativeSchedule.RowIndex choices singleForkFamily) {A B : ℝ} (hAB : A ≤ B)
    (price : SingleForkNativeRankPriceOn g J A) : SingleForkNativeRankPriceOn g J B := by
  rcases price with zero | ⟨first,second,origins,h⟩
  · exact Or.inl zero
  refine Or.inr ⟨first,second,origins,h.mono fun t hv => ?_⟩
  have b := mul_le_mul_of_nonneg_right hAB (singleForkNamedRankPrice_nonneg D first second t)
  exact ⟨fun q => (hv.1 q).trans b,hv.2.trans (ENNReal.ofReal_le_ofReal b)⟩

theorem singleForkSelectedNativeRowMajorants : SingleForkSelectedNativeRowMajorantsStatement := by
  intro β hβ
  have bpos : 0 < β := zero_lt_one.trans hβ
  refine ⟨225504 * β^4,0,by positivity,le_rfl,0,?_⟩
  intro D K tag hβD _ hTag trial dom choices geo J occupied
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    have h := Marked.trialVarianceTransportV4 D K tag trial
    cases tag with
    | ordinary => exact (hTag rfl).elim
    | hard => exact h
    | middle => exact h
  have hρ : 0 < D.ρ := clock.1.1
  have price := singleForkNativePrice_of_payingStrictFactors physicalSourceEndpointClosedV3 dom hρ clock mass
    geo J occupied fun i j origins x y a pay strict => by
      obtain ⟨amp,hPhysical⟩ := singleForkNativeStrictPhysicalFactors geo J physicalSourceEndpointClosedV3
        dom hρ i j origins x y a pay strict
      obtain ⟨stable,hScalar⟩ := singleForkStrictNativeScalarVariation clock mass geo J x y a pay strict
      exact ⟨amp,hPhysical,stable,by simpa using hScalar⟩
  apply nativeRankPrice_mono geo J _ price
  rw [Real.rpow_zero,mul_one,hβD]
  have hp := sourcePrefactor_bound D
  nlinarith only [hp]

theorem singleForkSelectedCorrectorPrice (binding : SingleForkRestoredBindingV4Statement)
    (pruning : CompensatedSourcePrunedRecordLawStatement) : SingleForkSelectedCorrectorPriceStatement :=
  selectedCorrectorPrice_of_nativeRankPrices Marked.trialVarianceTransportV4 binding pruning
    singleForkSelectedNativeRowMajorants

end SKUpper.Route
