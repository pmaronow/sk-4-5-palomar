module
public import SKUpper.Assemblies.III.PhysicalSourceEndpointAtomicV3
public import SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
public import SKUpper.Assemblies.III.PhysicalSourceSpectatorV3
public import SKUpper.MarkedAdapters.RowLawsV3

public section
namespace SKUpper

theorem physicalSourceEndpointV3_of_nativeRestart
    (transport : VarianceMapTransportStatement)
    (tail : PhysicalSourceNativeTailV3Statement)
    (action : PhysicalSourceNativeActionV3Statement) :
    PhysicalSourceEndpointStatement :=
  let limit := (Marked.physicalNormalizationV3 transport).1
  let row := Marked.normalizedRowLawsV3.1
  physicalSourceEndpointV3_of_deps
    (physicalSourceSpectatorTreeV3_of_deps limit row
      (physicalSourceSpectatorRootV3_of_rowLimit limit)
      (physicalSourceSpectatorKernelsV3_of_rowLaws limit row))
    (physicalSourceTreePairV3_of_rowSemigroup row Marked.rowSemigroupV3)
    (physicalSourceNativeForkV3_of_edge (physicalSourceNativeEdgeV3_of_deps tail action))

end SKUpper
