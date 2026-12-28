module
public import SKUpper.Assemblies.III.PhysicalSourceEndpointV3
public import SKUpper.Assemblies.III.PhysicalSourceTreePairV3
public import SKUpper.Assemblies.III.PhysicalSourceNativeForkV3
public import SKUpper.Assemblies.III.PhysicalSourceNativeEdgeV3

public section

namespace SKUpper

theorem physicalSourceEndpointV3_of_atomicDeps
    (hlimit : RowLimitStatement) (hrow : RowKernelStatement)
    (hroot : PhysicalSourceSpectatorRootV3Statement)
    (hKernels : PhysicalSourceSpectatorKernelsV3Statement)
    (hchain : PhysicalSourcePrunedChainV3Statement)
    (hTail : PhysicalSourceNativeTailV3Statement)
    (hAction : PhysicalSourceNativeActionV3Statement) : PhysicalSourceEndpointStatement :=
  physicalSourceEndpointV3_of_deps
    (physicalSourceSpectatorTreeV3_of_deps hlimit hrow hroot hKernels)
    (physicalSourceTreePairV3_of_deps hrow hchain)
    (physicalSourceNativeForkV3_of_edge (physicalSourceNativeEdgeV3_of_deps hTail hAction))

end SKUpper
