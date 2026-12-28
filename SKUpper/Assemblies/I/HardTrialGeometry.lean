module
public import SKUpper.Statements.I.HardTrialGeometry

@[expose] public section
namespace SKUpper

theorem hardTrialGeometry_of_deps :
    HardTrialFreeLawDensityStatement →
    HardIncreasingLawDominationStatement →
    HardTrialConstantBandCountStatement →
    HardTrialGeometryStatement :=
  fun free increasing count => ⟨free, increasing, count⟩

end SKUpper
