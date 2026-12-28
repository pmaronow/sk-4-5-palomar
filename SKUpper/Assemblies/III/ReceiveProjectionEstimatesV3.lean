module
public import SKUpper.Statements.III.ReceiveProjectionEstimatesV3
public import SKUpper.Assemblies.III.ReceiveProjectionFamiliesV3

public section

namespace SKUpper

theorem receiveProjectionEstimatesV3_of_deps
    (unary : ReceiveProjectionEstimatesActualUnaryReceiverStatement)
    (thermal : ReceiveProjectionEstimatesRetainedThermalReceiverStatement)
    (raw : ReceiveProjectionRawTransfersV3Statement)
    (selectorPrice : ReceiveProjectionEstimatesJointSelectorPriceStatement)
    (stem : RetainedStemContinuationStatement) : ReceiveProjectionEstimatesV3Statement :=
  ⟨unary, thermal, raw, selectorPrice, stem⟩

theorem receiveProjectionEstimatesV3_of_rule
    (unary : ReceiveProjectionEstimatesActualUnaryReceiverStatement)
    (thermal : ReceiveProjectionEstimatesRetainedThermalReceiverStatement)
    (receiving : ReceivingRuleStatement)
    (selectorPrice : ReceiveProjectionEstimatesJointSelectorPriceStatement)
    (stem : RetainedStemContinuationStatement) : ReceiveProjectionEstimatesV3Statement :=
  receiveProjectionEstimatesV3_of_deps unary thermal
    (receiveProjectionRawTransfersV3_of_rule receiving) selectorPrice stem

end SKUpper
