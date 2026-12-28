module
public import SKUpper.Statements.III.ReceiveProjectionKernels
public import SKUpper.Statements.III.ReceiveProjectionFamilies
public import SKUpper.Statements.III.ReceiveProjectionSelector
public import SKUpper.Statements.III.RetainedStemLaw

@[expose] public section
namespace SKUpper

def ReceiveProjectionEstimatesStatement : Prop :=
  ReceiveProjectionEstimatesActualUnaryReceiverStatement ∧
  ReceiveProjectionEstimatesRetainedThermalReceiverStatement ∧
  ReceiveProjectionEstimatesForwardFamilyReceiverStatement ∧
  ReceiveProjectionEstimatesReverseFamilyReceiverStatement ∧
  ReceiveProjectionEstimatesJointSelectorPriceStatement ∧
  RetainedStemContinuationStatement

end SKUpper
