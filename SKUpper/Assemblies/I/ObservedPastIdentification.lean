module
public import SKUpper.Statements.I.ObservedPastIdentification

@[expose] public section

namespace SKUpper

theorem observedPastIdentification_of_deps :
    ObservedPastIdentificationObservationInversionStatement →
    ObservedPastIdentificationUsualPastTransferStatement →
    ObservedPastIdentificationConditionalVersionStatement →
    ObservedPastIdentificationStatement :=
  fun hinv htransfer hversion => ⟨hinv, htransfer, hversion⟩

end SKUpper
