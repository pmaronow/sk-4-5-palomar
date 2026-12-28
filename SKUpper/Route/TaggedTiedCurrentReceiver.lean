module
public import SKUpper.Route.TaggedTiedFourFirstJetPriceV2
public import SKUpper.Route.Marked.TaggedFirstRankClosed

public section
namespace SKUpper.Route

theorem tiedProtectedGrouping_of_currentSupported
    (current : TiedFourCurrentChildJetV2Statement) :
    TaggedLaterV3.TiedProtectedGroupingV3Statement :=
  tiedProtectedGrouping_of_supportedRankChildJets compensatedSourceMarkedLimitWithAtoms_of_deps
    tiedFourFirstRankJetPrice_closed current

end SKUpper.Route
