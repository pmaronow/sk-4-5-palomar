module
public import SKUpper.Native.RowDictionary
public import SKUpper.Assemblies.Native

@[expose] public section

namespace SKUpper

theorem hessianFieldTime_of_native : HessianContNativeStatement → HessianFieldTimeStatement :=
  fun h D => h.1 (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)

theorem dyadicFieldTime_of_native : VectorPotentialNativeStatement → DyadicFieldTimeStatement :=
  fun h D q => h.2.1 (n := D.N) D.profile.val D.β (oldTime D) q (oldTimeBound D) q.property

theorem earlierDirection_of_native : DirectionNativeStatement → EarlierDirectionStatement :=
  fun h D ht => h D.positiveSize D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht
    D.floorRange.1 D.profile.property

theorem transportResponse_of_native : ResponseNativeStatement → TransportResponseStatement :=
  fun h D hd => h.1 (scalarSpeed D) hd D.profile.val D.s
    (nativeFloorRange D) D.profile.property

theorem responseForm_of_native : ResponseDomNativeStatement → ResponseFormStatement :=
  fun h D hd => h D.β D.positiveBeta (scalarSpeed D) hd D.profile.val D.s
    (nativeFloorRange D) D.profile.property

theorem identityRowComparison_of_native : PositiveNativeStatement → IdentityRowComparisonStatement :=
  fun h D hn ht hf => h (n := D.N - 1) hn D.β D.ρ D.positiveBeta ht D.profile.val D.s
    (nativeFloorRange D) hf

theorem identityRowTrace_of_native : StableTraceNativeStatement → IdentityRowTraceStatement :=
  fun h D hn ht he => h.1 (D.N - 1) hn D.β D.ρ D.positiveBeta ht D.profile.val D.s
    (nativeFloorRange D) D.profile.property he

theorem identityRowCovariance_of_native.{u} :
    StableCovNativeStatement.{u, 0} → IdentityRowCovarianceStatement.{u} :=
  fun h D _ ht he => h.1 (D.N - 1) D.β D.ρ D.positiveBeta ht D.profile.val D.s
    (nativeFloorRange D) D.profile.property he

theorem identityRowSigned_of_native : StableSignNativeStatement → IdentityRowSignedStatement :=
  fun h D hn ht => h (n := D.N - 1) hn D.profile.val D.β D.ρ D.s D.positiveBeta ht
    (nativeFloorRange D) D.profile.property

theorem identityRowTaylor_of_native : StableTaylorNativeStatement → IdentityRowTaylorStatement :=
  fun h D hn ht hf => h.1 (n := D.N - 1) hn D.β D.ρ D.positiveBeta ht D.profile.val D.s
    (nativeFloorRange D) hf

theorem identityRowRest_of_native : StableRestNativeStatement → IdentityRowRestStatement :=
  fun h D hn ht hs => h (n := D.N - 1) hn D.profile.val D.β D.ρ D.s D.positiveBeta ht hs
    D.profile.property

end SKUpper
