module
public import SKUpper.Assemblies.IV.ActualCurvatureNative
public import SKUpper.Assemblies.IV.ActualCurvatureV2
public import SKUpper.W.K_IV_3_1a_d70ce8fd2df9.Main
public import SKUpper.W.K_IV_3_1b_3a9ec1d61be7.Main
public import SKUpper.W.K_IV_3_1c_8ec42afa1803.Main
public import SKUpper.W.K_IV_3_3_5f5b64f6ef10.Main
public import SKUpper.W.K_IV_3_5_45286de63512.Main

@[expose] public section

namespace SKSharp

theorem actualCurvature : SKUpper.ActualCurvatureV2Statement := by
  have p431 : SKUpper.ActualCurvatureCurvatureIntervalStatement :=
    SKUpper.actualCurvatureCurvatureInterval
  have p432 : SKUpper.ActualCurvatureRightCurvatureTraceStatement :=
    (show SKUpper.ActualCurvatureCurvatureIntervalStatement → SKUpper.ActualCurvatureRightCurvatureTraceStatement from SKUpper.actualCurvatureRightCurvatureTrace_of_deps) p431
  have p433 : SKUpper.ActualCurvatureActualSpeedJetsStatement :=
    SKUpper.actualCurvatureActualSpeedJets
  have p434 : SKUpper.ActualCurvatureMomentBoundsStatement :=
    (show SKUpper.ActualCurvatureActualSpeedJetsStatement → SKUpper.ActualCurvatureCurvatureIntervalStatement → SKUpper.ActualCurvatureMomentBoundsStatement from SKUpper.W.K_IV_3_1a_d70ce8fd2df9.main) p433 p431
  have p435 : SKUpper.ActualCurvatureThirdSquareLipschitzStatement :=
    (show SKUpper.ActualCurvatureActualSpeedJetsStatement → SKUpper.ActualCurvatureThirdSquareLipschitzStatement from SKUpper.W.K_IV_3_1b_3a9ec1d61be7.main) p433
  have p436 : SKUpper.ActualCurvatureHessianCubeLipschitzStatement :=
    (show SKUpper.ActualCurvatureActualSpeedJetsStatement → SKUpper.ActualCurvatureHessianCubeLipschitzStatement from SKUpper.W.K_IV_3_1c_8ec42afa1803.main) p433
  have p437 : SKUpper.ActualCurvatureNearCurvatureVariationStatement :=
    (show SKUpper.ActualCurvatureRightCurvatureTraceStatement → SKUpper.ActualCurvatureMomentBoundsStatement → SKUpper.ActualCurvatureThirdSquareLipschitzStatement → SKUpper.ActualCurvatureHessianCubeLipschitzStatement → SKUpper.ActualCurvatureNearCurvatureVariationStatement from SKUpper.actualCurvatureNearCurvatureVariation_of_deps) p432 p434 p435 p436
  have p439 : SKUpper.ActualCurvatureV2Statement :=
    (show SKUpper.ActualCurvatureRightCurvatureTraceStatement → SKUpper.ActualCurvatureMomentBoundsStatement → SKUpper.ActualCurvatureNearCurvatureVariationStatement → SKUpper.ActualCurvatureV2Statement from SKUpper.actualCurvatureV2_of_deps) p432 p434 p437
  exact p439

end SKSharp
