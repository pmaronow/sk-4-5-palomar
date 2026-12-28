module
public import SKUpper.Route.Marked.TiedFirstRankReceiver
public import SKUpper.Assemblies.III.PhysicalColumnScalarFlow
public import SKUpper.W.K_III_5_6a_713bb0d07b44.Main
public import SKUpper.W.K_III_5_6b_57e178f1ca88.Main
public import SKUpper.W.K_III_5_6c_40284eac4ef8.Main
public import SKUpper.W.K_III_1_9_12556cecc4cc.Main

@[expose] public section
namespace SKUpper.Route

theorem taggedChildScalarFlow : PhysicalColumnScalarFlowProductStatement :=
  let f := W.K_III_5_6a_713bb0d07b44.main
  physicalColumnScalarFlowProduct_of_deps f
    (W.K_III_5_6b_57e178f1ca88.main f) (W.K_III_5_6c_40284eac4ef8.main f)

theorem tiedFourFirstRankJetPrice_closed : TiedFourFirstRankJetPriceStatement :=
  tiedFourFirstRankJetPrice_native taggedChildScalarFlow compensatedSourceMarkedLimitWithAtoms_of_deps

end SKUpper.Route
