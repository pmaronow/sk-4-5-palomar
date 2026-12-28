module
public import SKUpper.Statements.I.ObservedPastIdentificationParts

@[expose] public section

namespace SKUpper

def ObservedPastIdentificationStatement : Prop :=
  ObservedPastIdentificationObservationInversionStatement ∧
  ObservedPastIdentificationUsualPastTransferStatement ∧
  ObservedPastIdentificationConditionalVersionStatement

end SKUpper
