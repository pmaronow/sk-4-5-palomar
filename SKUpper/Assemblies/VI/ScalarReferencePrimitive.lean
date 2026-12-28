module
public import SKUpper.Statements.I.ScalarReferenceComparison
public import SKUpper.Statements.VI.PositiveMultiplierExcessParts

@[expose] public section

namespace SKUpper

theorem positiveMultiplierExcessReferencePrimitive_of_deps :
    ScalarReferenceComparisonPrimitiveCoercivityStatement →
    PositiveMultiplierExcessReferencePrimitiveStatement := id

end SKUpper
