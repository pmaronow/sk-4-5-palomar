module
public import SKUpper.Statements.II.MarkedLimit
public import SKUpper.Statements.II.RestartInnovation

import SKUpper.Assemblies.II.FinitePinnedPosterior
import SKUpper.Assemblies.II.MarkedLimit
import SKUpper.Assemblies.II.MarkedLimitObservableStabilityV2
import SKUpper.Assemblies.II.RestartInnovation
import SKUpper.Assemblies.II.RestartInnovationConstantV3
import SKUpper.Assemblies.II.SpinCovarianceProcess
import SKUpper.W.K_II_8_1_a7afa4c3e4aa.Main
import SKUpper.W.K_II_8_2_bfa8dbbce1f9.Main
import SKUpper.W.K_II_9_2_3de0447be90e.Main
import SKUpper.W.K_II_9_3_e992a2c930c9.Main
import SKUpper.W.K_II_13_1_candidateV3_e9042eb18616.Main
import SKUpper.W.K_II_13_1_independenceV2_137a769cbda1.Main
import SKUpper.W.K_II_13_1_squareV3_6a75522bc934.Main
import SKUpper.W.K_II_13_1_terminalMixedV3_7e324b0a0b07.Main
import SKUpper.W.K_II_13_2_d72994452be0.Main
import SKUpper.W.K_II_13_3_c8be18be5914.Main
import SKUpper.W.K_II_13_4_rawPairingsV4_2ec0931abccc.Main
import SKUpper.W.K_S_SpinCovarianceProcessStatement_1_fe0c2b5bdc95.Main

public section

namespace SKUpper

theorem markedLimitNative : MarkedLimitStatement := by
  let grid := markedLimitMovingMarkedGridV2
  let lifted := finitePinnedPosteriorLiftedFinitePosterior_of_deps
  let pinned := finitePinnedPosterior_of_deps lifted
    (finitePinnedPosteriorBlockHessianCutoff_of_deps lifted)
  let jointSpin := jointSpinVersion_of_shiftedRestart shiftedRestartSpinContinuity_of_deps
  let shifted := markedLimitShiftedStartingState_of_deps pinned jointSpin grid
  exact markedLimit_of_deps grid shifted (markedLimitPinnedPosteriorLimit_of_deps grid shifted)

theorem restartInnovationNative : RestartInnovationStatement := by
  let marked := markedLimitNative
  let finite := restartInnovationFiniteEventScore_of_constantV3 marked.2.1
    W.K_II_13_1_independenceV2_137a769cbda1.main
    W.K_II_13_1_candidateV3_e9042eb18616.main
    W.K_II_13_1_squareV3_6a75522bc934.main
    W.K_II_13_1_terminalMixedV3_7e324b0a0b07.main
  let restart := restartInnovationRestartLimit_of_deps marked finite
  let predictable := restartInnovationPredictableInnovation_of_deps marked restart
  let pairing := restartStrictFuturePhysicalPairingsV3_of_rawPhysicalPairingsV4 marked.2.1
    W.K_II_13_4_rawPairingsV4_2ec0931abccc.main finite restart
  exact restartInnovation_of_deps finite restart predictable
    (restartInnovationStrictFutureTailV2_of_deps predictable
      (restartStrictFutureCoefficientV2_of_physicalPairings pairing))

end SKUpper
