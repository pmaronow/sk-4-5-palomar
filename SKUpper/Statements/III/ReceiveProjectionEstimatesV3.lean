module
public import SKUpper.Statements.III.ReceiveProjectionEstimates
public import SKUpper.Statements.III.ReceiveProjectionFamiliesV3

@[expose] public section

namespace SKUpper

def ReceiveProjectionEstimatesV3Statement : Prop :=
  ReceiveProjectionEstimatesActualUnaryReceiverStatement ∧
  ReceiveProjectionEstimatesRetainedThermalReceiverStatement ∧
  ReceiveProjectionRawTransfersV3Statement ∧
  ReceiveProjectionEstimatesJointSelectorPriceStatement ∧
  RetainedStemContinuationStatement

end SKUpper
