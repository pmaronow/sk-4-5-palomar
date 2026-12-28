module
public import SKUpper.Route.Marked.TiedFirstRankPrice
public import SKUpper.Route.Marked.TaggedTiedFourFirstJetSections

@[expose] public section
noncomputable section
open FourPapersCommon

namespace SKUpper.Route

open TaggedLaterV3

theorem tiedFourFirstRankJetPrice_native
    (flow : PhysicalColumnScalarFlowProductStatement)
    (source : CompensatedSourceMarkedLimitWithAtomsStatement) :
    TiedFourFirstRankJetPriceStatement := by
  apply tiedFourFirstRankJetPrice_of_pointwise
  intro D K tag htag hD p hp A x
  have clock := Marked.trialVarianceTransportV4 D K tag hD
  have geometry : VarianceClockGeometry D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact clock.1
    | middle => exact clock.1
  have hatom := (source.2.2.2 D K tag ⟨hD.1,hD.2.1,hD⟩ htag).1 p
  exact tiedFour_firstSignedChildJets_eq_fourChildTrace flow hD.2.1 geometry hp.2 A hatom x

theorem tiedProtectedGrouping_of_currentChildJets_native
    (flow : PhysicalColumnScalarFlowProductStatement)
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (second : TiedFourCurrentChildJetStatement) :
    TiedProtectedGroupingV3Statement :=
  tiedProtectedGrouping_of_rankChildJets source (tiedFourFirstRankJetPrice_native flow source) second

end SKUpper.Route
