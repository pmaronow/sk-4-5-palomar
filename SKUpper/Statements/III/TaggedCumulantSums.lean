module
public import SKUpper.Statements.III.TaggedCumulantSumsParts

@[expose] public section
namespace SKUpper

def TaggedCumulantSumsStatement : Prop :=
  TaggedRestrictedMassStatement ∧ TaggedCumulantRestrictedTransportStatement ∧
    TaggedCumulantSumsOutsidePartnerCancellationStatement

end SKUpper
